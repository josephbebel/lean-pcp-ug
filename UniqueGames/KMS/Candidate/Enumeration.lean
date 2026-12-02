import UniqueGames.KMS.Encoding.RowReduction

/-!
# Raw candidate enumeration for the KMS block game

This file enumerates the vertices (candidates) of the block game of Khot, Minzer and Safra, *On
Independent Sets, 2-to-2 Games and Grassmann Graphs*, directly from a raw source table.
Equation headers are decoded from ordered `k`-tuple codes in `Fin (m ^ k)` and local
characteristic tables from binary codes; legitimacy and local span validity are checked by
Boolean folds and the executable row reducer, without reference to the semantic `Finset.univ`
candidate set.

The main results identify each Boolean test with the corresponding condition of the paper
(`rawLocalBlockSpanValidDirect?_iff_paperSpan`, `rawOneToOneRankTestOfCard_iff_blockOneToOne`,
`rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo`) and show that the deduplicated catalogue of
canonical codes has exactly one entry per global block vertex
(`rawCandidateCanonicalCodeCatalogue_length_eq`).
-/

namespace UniqueGames.KMS
namespace ExecutableCandidateEnumeration

open ComputationalEncoding
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open ExecutableRowReduction
open ExecutableSourceEncoding
open OuterPoints
open UniqueGames.KMS.SourceEncoding Boolean

/-! ## Boolean codes for complete finite tables -/

/-- Decode a `Fin (2^q)` code as a Boolean table on `Fin q`. -/
def boolVectorDecode (q : ℕ) (i : Fin (2 ^ q)) : Fin q → Bool :=
  fun j => boolF2Equiv.symm (vectorDecode q i j)

/-- Encode a Boolean table as its mixed-radix `Fin (2^q)` code. -/
def boolVectorEncode (q : ℕ) (v : Fin q → Bool) : Fin (2 ^ q) :=
  vectorEncode q (fun j => boolF2Equiv (v j))

@[simp] theorem boolVectorDecode_encode (q : ℕ) (v : Fin q → Bool) :
    boolVectorDecode q (boolVectorEncode q v) = v := by
  funext j
  simp [boolVectorDecode, boolVectorEncode]

@[simp] theorem boolVectorEncode_decode (q : ℕ) (i : Fin (2 ^ q)) :
    boolVectorEncode q (boolVectorDecode q i) = i := by
  simp [boolVectorDecode, boolVectorEncode]

/-! ## Raw legitimacy checks -/

/-- The selected equation coordinates represented by a raw header. -/
def rawSelectedEquationList {m : ℕ} (sourceBits : Fin m → Bool) : List (Fin m) :=
  ExecutableSourceEncoding.Raw.finList m |>.filter sourceBits

theorem rawSelectedEquationList_toFinset {m : ℕ} (sourceBits : Fin m → Bool) :
    (rawSelectedEquationList sourceBits).toFinset = bitsFinset sourceBits := by
  unfold rawSelectedEquationList
  rw [ExecutableSourceEncoding.Raw.finList_filter_toFinset]
  rfl

/-- Check that two raw source rows have disjoint variable supports. -/
def rawRowsDisjoint? {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) (e e' : Fin m) : Bool :=
  (ExecutableSourceEncoding.Raw.finList n).all
    (fun i => Bool.not (T.vars e i && T.vars e' i))

/-- The first legitimacy condition for a raw equation header. -/
def rawHeaderPairwiseDisjoint? {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) : Bool :=
  (rawSelectedEquationList sourceBits).all (fun e =>
    (rawSelectedEquationList sourceBits).all (fun e' =>
      if e == e' then true else rawRowsDisjoint? T e e'))

theorem rawHeaderPairwiseDisjoint?_iff {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) :
    rawHeaderPairwiseDisjoint? T sourceBits = true ↔
      ∀ e ∈ bitsFinset sourceBits, ∀ e' ∈ bitsFinset sourceBits, e ≠ e' →
        Disjoint (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)
          (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e') := by
  classical
  constructor
  · intro h e he e' he' hne
    have heList : e ∈ rawSelectedEquationList sourceBits := by
      rw [← List.mem_toFinset, rawSelectedEquationList_toFinset]
      exact he
    have he'List : e' ∈ rawSelectedEquationList sourceBits := by
      rw [← List.mem_toFinset, rawSelectedEquationList_toFinset]
      exact he'
    have houter := List.all_eq_true.mp h e heList
    have hinner := List.all_eq_true.mp houter e' he'List
    have hneq : ¬e == e' := by
      simp [hne]
    simp [hneq, rawRowsDisjoint?] at hinner
    rw [Finset.disjoint_left]
    intro i hie hieRight
    have hi := hinner i (ExecutableSourceEncoding.Raw.finList_mem n i)
    have hieBit : T.vars e i = true := by
      exact (Finset.mem_filter.mp hie).2
    have hieRightBit : T.vars e' i = true := by
      exact (Finset.mem_filter.mp hieRight).2
    simp [hieBit, hieRightBit] at hi
  · intro h
    apply List.all_eq_true.mpr
    intro e heList
    apply List.all_eq_true.mpr
    intro e' he'List
    by_cases heq : e = e'
    · simp [heq]
    · have he : e ∈ bitsFinset sourceBits := by
        rw [← rawSelectedEquationList_toFinset, List.mem_toFinset]
        exact heList
      have he' : e' ∈ bitsFinset sourceBits := by
        rw [← rawSelectedEquationList_toFinset, List.mem_toFinset]
        exact he'List
      have hdisjoint := h e he e' he' heq
      have hne : ¬e == e' := by
        simp [heq]
      simp only [hne]
      apply List.all_eq_true.mpr
      intro i hiList
      by_cases hie : T.vars e i = true
      · by_cases hie' : T.vars e' i = true
        · exfalso
          apply Finset.disjoint_left.mp hdisjoint
          · rw [ExecutableSourceEncoding.Raw.sourceTableVarsFinset,
              Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hie⟩
          · rw [ExecutableSourceEncoding.Raw.sourceTableVarsFinset,
              Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hie'⟩
        · simp [hie, hie']
      · simp [hie]

/-- Check the paper's `LegitB` condition for one ordered pair of selected rows. -/
def rawRowsLegitB? {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) (e e' : Fin m) : Bool :=
  (ExecutableSourceEncoding.Raw.finList n).all (fun x =>
    (ExecutableSourceEncoding.Raw.finList n).all (fun y =>
      if T.vars e x && T.vars e' y then
        (ExecutableSourceEncoding.Raw.finList m).all (fun f =>
          Bool.not (T.vars f x && T.vars f y))
      else true))

theorem rawRowsLegitB?_iff {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) (e e' : Fin m) :
    rawRowsLegitB? T e e' = true ↔
      ∀ x ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e,
        ∀ y ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e',
          ∀ f : Fin m,
            x ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T f →
              y ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T f → False := by
  classical
  constructor
  · intro h x hx y hy f hxf hyf
    have hxb : T.vars e x = true := (Finset.mem_filter.mp hx).2
    have hyb : T.vars e' y = true := (Finset.mem_filter.mp hy).2
    change (ExecutableSourceEncoding.Raw.finList n).all (fun x =>
      (ExecutableSourceEncoding.Raw.finList n).all (fun y =>
        if T.vars e x && T.vars e' y then
          (ExecutableSourceEncoding.Raw.finList m).all (fun f =>
            Bool.not (T.vars f x && T.vars f y))
        else true)) = true at h
    have hxy := List.all_eq_true.mp h x
      (ExecutableSourceEncoding.Raw.finList_mem n x)
    have hxy' := List.all_eq_true.mp hxy y
      (ExecutableSourceEncoding.Raw.finList_mem n y)
    have hsource :
        (ExecutableSourceEncoding.Raw.finList m).all (fun f =>
          Bool.not (T.vars f x && T.vars f y)) = true := by
      simpa [hxb, hyb] using hxy'
    have hf := List.all_eq_true.mp hsource f
      (ExecutableSourceEncoding.Raw.finList_mem m f)
    have hxfb : T.vars f x = true := (Finset.mem_filter.mp hxf).2
    have hyfb : T.vars f y = true := (Finset.mem_filter.mp hyf).2
    simp [hxfb, hyfb] at hf
  · intro h
    change (ExecutableSourceEncoding.Raw.finList n).all (fun x =>
      (ExecutableSourceEncoding.Raw.finList n).all (fun y =>
        if T.vars e x && T.vars e' y then
          (ExecutableSourceEncoding.Raw.finList m).all (fun f =>
            Bool.not (T.vars f x && T.vars f y))
        else true)) = true
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    by_cases hxb : T.vars e x = true
    · by_cases hyb : T.vars e' y = true
      · have hsource :
            (ExecutableSourceEncoding.Raw.finList m).all (fun f =>
              Bool.not (T.vars f x && T.vars f y)) = true := by
          apply List.all_eq_true.mpr
          intro f hf
          by_cases hxfb : T.vars f x = true
          · by_cases hyfb : T.vars f y = true
            · exfalso
              have hxe : x ∈
                  ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e := by
                rw [ExecutableSourceEncoding.Raw.sourceTableVarsFinset,
                  Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hxb⟩
              have hye : y ∈
                  ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e' := by
                rw [ExecutableSourceEncoding.Raw.sourceTableVarsFinset,
                  Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hyb⟩
              have hxf : x ∈
                  ExecutableSourceEncoding.Raw.sourceTableVarsFinset T f := by
                rw [ExecutableSourceEncoding.Raw.sourceTableVarsFinset,
                  Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hxfb⟩
              have hyf : y ∈
                  ExecutableSourceEncoding.Raw.sourceTableVarsFinset T f := by
                rw [ExecutableSourceEncoding.Raw.sourceTableVarsFinset,
                  Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hyfb⟩
              exact h x hxe y hye f hxf hyf
            · simp [hxfb, hyfb]
          · simp [hxfb]
        simpa [hxb, hyb] using hsource
      · simp [hxb, hyb]
    · simp [hxb]

/-- The second legitimacy condition for a raw equation header. -/
def rawHeaderLegitB? {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) : Bool :=
  (rawSelectedEquationList sourceBits).all (fun e =>
    (rawSelectedEquationList sourceBits).all (fun e' =>
      if e == e' then true else rawRowsLegitB? T e e'))

theorem rawHeaderLegitB?_iff {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) :
    rawHeaderLegitB? T sourceBits = true ↔
      ∀ e ∈ bitsFinset sourceBits, ∀ e' ∈ bitsFinset sourceBits, e ≠ e' →
        ∀ x ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e,
          ∀ y ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e',
            ∀ f : Fin m,
              x ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T f →
                y ∈ ExecutableSourceEncoding.Raw.sourceTableVarsFinset T f → False := by
  classical
  constructor
  · intro h e he e' he' hne x hx y hy f hxf hyf
    have heList : e ∈ rawSelectedEquationList sourceBits := by
      rw [← List.mem_toFinset, rawSelectedEquationList_toFinset]
      exact he
    have he'List : e' ∈ rawSelectedEquationList sourceBits := by
      rw [← List.mem_toFinset, rawSelectedEquationList_toFinset]
      exact he'
    have houter := List.all_eq_true.mp h e heList
    have hinner := List.all_eq_true.mp houter e' he'List
    have hneq : ¬e == e' := by
      simp [hne]
    simp [hneq] at hinner
    exact (rawRowsLegitB?_iff T e e').1 hinner x hx y hy f hxf hyf
  · intro h
    apply List.all_eq_true.mpr
    intro e heList
    apply List.all_eq_true.mpr
    intro e' he'List
    by_cases heq : e = e'
    · simp [heq]
    · have he : e ∈ bitsFinset sourceBits := by
        rw [← rawSelectedEquationList_toFinset, List.mem_toFinset]
        exact heList
      have he' : e' ∈ bitsFinset sourceBits := by
        rw [← rawSelectedEquationList_toFinset, List.mem_toFinset]
        exact he'List
      have hrows := (rawRowsLegitB?_iff T e e').2
        (h e he e' he' heq)
      have hneq : ¬e == e' := by
        simp [heq]
      simp only [hneq]
      exact hrows

/-- Decide whether a raw header is a legitimate `k`-tuple. -/
def rawHeaderCardValid? {m : ℕ} (k : ℕ)
    (sourceBits : Fin m → Bool) : Bool :=
  Nat.beq (rawSelectedEquationList sourceBits).length k

theorem rawHeaderCardValid?_iff {m k : ℕ} (sourceBits : Fin m → Bool) :
    rawHeaderCardValid? k sourceBits = true ↔
      (bitsFinset sourceBits).card = k := by
  have hnodup : (rawSelectedEquationList sourceBits).Nodup := by
    exact (ExecutableSourceEncoding.Raw.finList_nodup m).filter _
  have hlength : (rawSelectedEquationList sourceBits).length =
      (bitsFinset sourceBits).card := by
    rw [← List.toFinset_card_of_nodup hnodup,
      rawSelectedEquationList_toFinset]
  simp [rawHeaderCardValid?, hlength]

/-- A raw header is legitimate: it selects exactly `k` equations, their supports are pairwise
disjoint, and it satisfies the paper's `LegitB` condition. -/
def rawLegitimateHeader? {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) (k : ℕ)
    (sourceBits : Fin m → Bool) : Bool :=
  rawHeaderCardValid? k sourceBits &&
    rawHeaderPairwiseDisjoint? T sourceBits &&
    rawHeaderLegitB? T sourceBits

theorem rawLegitimateHeader?_iff {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool) :
    rawLegitimateHeader? T k sourceBits = true ↔
      bitsFinset sourceBits ∈ legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k := by
  constructor
  · intro h
    have hparts :
        (rawHeaderCardValid? k sourceBits = true ∧
          rawHeaderPairwiseDisjoint? T sourceBits = true) ∧
            rawHeaderLegitB? T sourceBits = true := by
      simpa [rawLegitimateHeader?, Bool.and_eq_true] using h
    apply mem_legitTuples.mpr
    refine ⟨(rawHeaderCardValid?_iff sourceBits).1 hparts.1.1, ?_, ?_⟩
    · intro e he e' he' hne
      exact (rawHeaderPairwiseDisjoint?_iff T sourceBits).1 hparts.1.2 e he e' he' hne
    · intro e he e' he' hne x hx y hy f hxf hyf
      exact (rawHeaderLegitB?_iff T sourceBits).1 hparts.2
        e he e' he' hne x hx y hy f hxf hyf
  · intro h
    have hparts := mem_legitTuples.mp h
    have hcard' : rawHeaderCardValid? k sourceBits = true :=
      (rawHeaderCardValid?_iff sourceBits).2 hparts.1
    have hlegit' : rawHeaderPairwiseDisjoint? T sourceBits = true :=
      (rawHeaderPairwiseDisjoint?_iff T sourceBits).2 hparts.2.1
    have hlegitB' : rawHeaderLegitB? T sourceBits = true :=
      (rawHeaderLegitB?_iff T sourceBits).2 hparts.2.2
    simp [rawLegitimateHeader?, hcard', hlegit', hlegitB']

theorem rawLocalSupport_card_of_rawLegitimateHeader {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hvalid : rawLegitimateHeader? T k sourceBits = true) :
    (rawLocalSupport T sourceBits).card = 3 * k := by
  have hU := (rawLegitimateHeader?_iff T hcard sourceBits).1 hvalid
  unfold rawLocalSupport
  change
    ((bitsFinset sourceBits).biUnion
      (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).vars).card = 3 * k
  rw [card_biUnion_vars (legit_of_mem_legitTuples hU),
    card_of_mem_legitTuples hU]

/-! ## Direct local-span rows -/

/-- The Boolean incidence test for one ambient coordinate of a selected raw tuple. -/
def rawLocalSupportMember? {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) (i : Fin n) : Bool :=
  (ExecutableSourceEncoding.Raw.finList m).any
    (fun e => sourceBits e && T.vars e i)

/-- Enumerate the raw local support in the same increasing order as `Finset.orderIsoOfFin`. -/
def rawLocalSupportList {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) : List (Fin n) :=
  (List.finRange n).filter (rawLocalSupportMember? T sourceBits)

theorem rawLocalSupportMember?_iff {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) (i : Fin n) :
    rawLocalSupportMember? T sourceBits i = true ↔
      ∃ e : Fin m, sourceBits e = true ∧ T.vars e i = true := by
  unfold rawLocalSupportMember?
  rw [List.any_eq_true]
  constructor
  · intro h
    rcases h with ⟨e, he⟩
    simp only [Bool.and_eq_true] at he
    exact ⟨e, he.2.1, he.2.2⟩
  · rintro ⟨e, he, hi⟩
    refine ⟨e, ExecutableSourceEncoding.Raw.finList_mem m e, ?_⟩
    simp [he, hi]

theorem rawLocalSupportList_toFinset {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) :
    (rawLocalSupportList T sourceBits).toFinset = rawLocalSupport T sourceBits := by
  unfold rawLocalSupportList
  rw [List.toFinset_filter, List.toFinset_finRange]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    rawLocalSupport, Finset.mem_biUnion, SourceEncoding.mem_bitsFinset_iff,
    ExecutableSourceEncoding.Raw.sourceTableVarsFinset, Finset.mem_filter]
  rw [rawLocalSupportMember?_iff]

theorem rawLocalSupportList_nodup {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) :
    (rawLocalSupportList T sourceBits).Nodup := by
  unfold rawLocalSupportList
  exact (List.nodup_finRange n).filter _

theorem rawLocalSupportList_sortedLT {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) :
    (rawLocalSupportList T sourceBits).SortedLT := by
  unfold rawLocalSupportList
  exact List.sortedLT_iff_pairwise.mpr ((List.sortedLT_finRange n).pairwise.filter _)

theorem rawLocalSupportList_length_of_card {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k) :
    (rawLocalSupportList T sourceBits).length = 3 * k := by
  rw [← List.toFinset_card_of_nodup (rawLocalSupportList_nodup T sourceBits),
    rawLocalSupportList_toFinset, hsupport]

/-- Section 4's legitimate tuple has exactly `3*k` distinct support variables;
the increasing executable support list therefore has the same length. -/
theorem rawLocalSupportList_length_of_rawLegitimateHeader {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hheader : rawLegitimateHeader? T k sourceBits = true) :
    (rawLocalSupportList T sourceBits).length = 3 * k := by
  have hsupport : (rawLocalSupport T sourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard sourceBits hheader
  exact rawLocalSupportList_length_of_card T sourceBits hsupport

theorem rawLocalSupportList_eq_sort {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool) :
    rawLocalSupportList T sourceBits = (rawLocalSupport T sourceBits).sort := by
  apply List.SortedLT.eq_of_mem_iff
    (rawLocalSupportList_sortedLT T sourceBits)
    (Finset.sortedLT_sort (rawLocalSupport T sourceBits))
  intro i
  rw [← List.mem_toFinset, rawLocalSupportList_toFinset]
  exact (Finset.mem_sort (s := rawLocalSupport T sourceBits)
    (r := fun a b => a ≤ b)).symm

/-- The increasing enumeration `Fin (3 * k) ≃ rawLocalSupport T sourceBits` of the local
support, given only that the support has `3 * k` elements. -/
def rawLocalSupportEquivOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k) :
    Fin (3 * k) ≃ rawLocalSupport T sourceBits := by
  let xs := rawLocalSupportList T sourceBits
  have hlen : xs.length = 3 * k :=
    rawLocalSupportList_length_of_card T sourceBits hsupport
  have hnodup : xs.Nodup := rawLocalSupportList_nodup T sourceBits
  have hto : xs.toFinset = rawLocalSupport T sourceBits :=
    rawLocalSupportList_toFinset T sourceBits
  refine
    { toFun := fun i => ⟨xs[i.1], ?_⟩
      invFun := fun x => ⟨List.idxOf x.1 xs, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hi : xs[i.1] ∈ xs.toFinset := by
      have hi' : i.1 < xs.length := by simp [hlen]
      exact List.mem_toFinset.mpr (List.getElem_mem hi')
    rw [hto] at hi
    exact hi
  · have hx : x.1 ∈ xs.toFinset := by
      rw [hto]
      exact x.property
    have hidx : List.idxOf x.1 xs < xs.length :=
      (List.idxOf_lt_length_iff).2 (by simpa using hx)
    simpa [hlen] using hidx
  · intro i
    apply Fin.ext
    have hi : i.1 < xs.length := by simp [hlen]
    have hidxlt : List.idxOf (xs[i.1]'hi) xs < xs.length :=
      (List.idxOf_lt_length_iff).2 (List.getElem_mem hi)
    have hget : xs[List.idxOf (xs[i.1]'hi) xs]'hidxlt = xs[i.1]'hi :=
      List.getElem_idxOf hidxlt
    have hidx : List.idxOf (xs[i.1]'hi) xs = i.1 :=
      (List.Nodup.getElem_inj hnodup).1 hget
    simpa using hidx
  · intro x
    apply Subtype.ext
    have hx : x.1 ∈ xs := by
      apply List.mem_toFinset.mp
      rw [hto]
      exact x.property
    exact List.getElem_idxOf ((List.idxOf_lt_length_iff).2 hx)

theorem rawLocalSupportEquivOfCard_symm_val_eq_semantic {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (x : rawLocalSupport T sourceBits) :
    ((rawLocalSupportEquivOfCard T sourceBits hsupport).symm x).val =
      ((rawLocalSupportEquiv T hcard sourceBits hU).symm x).val := by
  have hsort : rawLocalSupportList T sourceBits =
      (rawLocalSupport T sourceBits).sort :=
    rawLocalSupportList_eq_sort T sourceBits
  unfold rawLocalSupportEquivOfCard rawLocalSupportEquiv
  dsimp
  rw [Finset.orderIsoOfFin_symm_apply]
  simp [hsort]

/-- Extend a local vector on the `3 * k` support coordinates to an ambient vector on `Fin n`:
coordinate `j` goes to the `j`-th support variable in increasing order, and every other
coordinate is `false`. It uses only the support list, with no cardinality hypothesis. -/
def rawLocalVectorToAmbientDirect {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (v : Fin (3 * k) → Bool) : BoolVector n :=
  fun i =>
    if _hi : rawLocalSupportMember? T sourceBits i = true then
      if hidx : (rawLocalSupportList T sourceBits).idxOf i < 3 * k then
        v ⟨(rawLocalSupportList T sourceBits).idxOf i, hidx⟩
      else false
    else false

/-- The ambient row map on `F₂` vectors; it takes a support-cardinality hypothesis. -/
def rawLocalVectorToAmbientOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (_hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (v : Fin (3 * k) → F2) : BoolVector n :=
  fun i => boolF2Equiv.symm
    (if _hi : i ∈ rawLocalSupportList T sourceBits then
      if hidx : (rawLocalSupportList T sourceBits).idxOf i < 3 * k then
        v ⟨(rawLocalSupportList T sourceBits).idxOf i, hidx⟩
      else 0
    else 0)

theorem rawLocalVectorToAmbientOfCard_eq_semantic {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (v : Fin (3 * k) → F2) :
    rawLocalVectorToAmbientOfCard T sourceBits hsupport v =
      rawLocalVectorToAmbient T hcard sourceBits hU v := by
  funext i
  have hilist : i ∈ rawLocalSupportList T sourceBits ↔
      i ∈ rawLocalSupport T sourceBits := by
    rw [← List.mem_toFinset, rawLocalSupportList_toFinset]
  by_cases hi : i ∈ rawLocalSupport T sourceBits
  · have hiList : i ∈ rawLocalSupportList T sourceBits := hilist.mpr hi
    have hidxlt : (rawLocalSupportList T sourceBits).idxOf i <
        (rawLocalSupportList T sourceBits).length :=
      (List.idxOf_lt_length_iff).2 hiList
    have hlen : (rawLocalSupportList T sourceBits).length = 3 * k :=
      rawLocalSupportList_length_of_card T sourceBits hsupport
    have hidx : (rawLocalSupportList T sourceBits).idxOf i < 3 * k := by
      simpa [hlen] using hidxlt
    have hindex :
        (⟨(rawLocalSupportList T sourceBits).idxOf i, hidx⟩ : Fin (3 * k)) =
          (rawLocalSupportEquiv T hcard sourceBits hU).symm ⟨i, hi⟩ := by
      apply Fin.ext
      unfold rawLocalSupportEquiv
      dsimp
      rw [Finset.orderIsoOfFin_symm_apply]
      simp [rawLocalSupportList_eq_sort]
    simp only [rawLocalVectorToAmbientOfCard, rawLocalVectorToAmbient,
      dite_eq_left hiList, dite_eq_left hidx, dite_eq_left hi]
    rw [hindex]
  · have hiList : i ∉ rawLocalSupportList T sourceBits := by
      intro hiList
      exact hi (hilist.mp hiList)
    simp [rawLocalVectorToAmbientOfCard, rawLocalVectorToAmbient, hiList, hi,
      boolF2Equiv, finTwoEquiv]

theorem rawLocalVectorToAmbientDirect_eq_semantic {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (v : Fin (3 * k) → Bool) :
    rawLocalVectorToAmbientDirect T sourceBits v =
      rawLocalVectorToAmbient T hcard sourceBits hU (fun j => boolF2Equiv (v j)) := by
  funext i
  have hilist : i ∈ rawLocalSupportList T sourceBits ↔
      i ∈ rawLocalSupport T sourceBits := by
    rw [← List.mem_toFinset, rawLocalSupportList_toFinset]
  by_cases hi : i ∈ rawLocalSupport T sourceBits
  · have hiList : i ∈ rawLocalSupportList T sourceBits := hilist.mpr hi
    have hiMember : rawLocalSupportMember? T sourceBits i = true := by
      rw [rawLocalSupportMember?_iff]
      simpa only [rawLocalSupport, Finset.mem_biUnion,
        SourceEncoding.mem_bitsFinset_iff,
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset,
        Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hidxlt : (rawLocalSupportList T sourceBits).idxOf i <
        (rawLocalSupportList T sourceBits).length :=
      (List.idxOf_lt_length_iff).2 hiList
    have hlen : (rawLocalSupportList T sourceBits).length = 3 * k :=
      rawLocalSupportList_length_of_card T sourceBits hsupport
    have hidx : (rawLocalSupportList T sourceBits).idxOf i < 3 * k := by
      simpa [hlen] using hidxlt
    have hindex :
        (⟨(rawLocalSupportList T sourceBits).idxOf i, hidx⟩ : Fin (3 * k)) =
          (rawLocalSupportEquiv T hcard sourceBits hU).symm ⟨i, hi⟩ := by
      apply Fin.ext
      unfold rawLocalSupportEquiv
      dsimp
      rw [Finset.orderIsoOfFin_symm_apply]
      simp [rawLocalSupportList_eq_sort]
    simp only [rawLocalVectorToAmbientDirect, rawLocalVectorToAmbient,
      dite_eq_left hiMember, dite_eq_left hidx, dite_eq_left hi]
    rw [hindex]
    simp
  · have hiList : i ∉ rawLocalSupportList T sourceBits := by
      intro hiList
      exact hi (hilist.mp hiList)
    have hiMember : rawLocalSupportMember? T sourceBits i ≠ true := by
      intro hiMember
      exact hiList (by
        unfold rawLocalSupportList
        exact List.mem_filter.mpr ⟨by simp, hiMember⟩)
    simp [rawLocalVectorToAmbientDirect, rawLocalVectorToAmbient, hiMember, hi,
      boolF2Equiv, finTwoEquiv]

theorem rawLocalFinTwo_decodeFun_eq_testBit (q : ℕ) (i : Fin (2 ^ q)) (j : Fin q) :
    finTwoEquiv (Fin.decodeFun i j) = i.val.testBit j.val := by
  induction q with
  | zero => exact Fin.elim0 j
  | succ q ih =>
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      change finTwoEquiv ⟨i % 2, by omega⟩ = i.testBit 0
      simp [finTwoEquiv, Nat.testBit]
    | succ j =>
      have hpow : i / 2 < 2 ^ q := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
        omega
      have hj' : j < q := by omega
      change finTwoEquiv (Fin.decodeFun ⟨i / 2, hpow⟩ ⟨j, hj'⟩) =
        i.testBit (j + 1)
      rw [ih (i := ⟨i / 2, hpow⟩) ⟨j, hj'⟩]
      simp [Nat.testBit_add_one]

/-- Decode a `Fin (2^q)` code as a Boolean table on `Fin q` by reading its binary digits. It
agrees with `boolVectorDecode` (`rawLocalBoolVectorDecode_eq_boolVectorDecode`). -/
def rawLocalBoolVectorDecode (q : ℕ) (i : Fin (2 ^ q)) : Fin q → Bool :=
  fun j => i.val.testBit j.val

theorem rawLocalBoolVectorDecode_eq_boolVectorDecode (q : ℕ) (i : Fin (2 ^ q)) :
    rawLocalBoolVectorDecode q i = boolVectorDecode q i := by
  funext j
  simpa [rawLocalBoolVectorDecode, boolVectorDecode, vectorDecode, f2FinEquiv,
    boolF2Equiv] using (rawLocalFinTwo_decodeFun_eq_testBit q i j).symm

/-! ## A direct characteristic-table closure

The input local table need not itself be closed under addition.  The canonical code records the
characteristic table of its decoded span, which is computed by enumerating the selected local
vectors and applying the executable row reducer. -/

/-- The local vectors selected by a local characteristic table, as Boolean rows of length
`3 * k`. -/
def rawLocalSubspaceGeneratorRowsDirect (k : ℕ)
    (bits : LocalSubspaceBitString k) : List (BoolVector (3 * k)) :=
  ((ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).filter bits).map
    (rawLocalBoolVectorDecode (3 * k))

theorem rowFinset_rawLocalSubspaceGeneratorRowsDirect_eq
    (k : ℕ) (bits : LocalSubspaceBitString k) :
    rowFinset (rawLocalSubspaceGeneratorRowsDirect k bits) =
      localSubspaceDecodedVectors k bits := by
  unfold rowFinset rawLocalSubspaceGeneratorRowsDirect localSubspaceDecodedVectors
  simp only [List.map_map]
  change
    (((ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).filter bits).map
      (fun i => toF2 (rawLocalBoolVectorDecode (3 * k) i))).toFinset =
      ((Finset.univ : Finset (Fin (3 * k) → F2)).filter
        (fun x => bits (vectorEncode (3 * k) x) = true))
  have hmap :
      (fun i => toF2 (rawLocalBoolVectorDecode (3 * k) i)) =
        (fun i => vectorDecode (3 * k) i) := by
    funext i
    funext j
    rw [rawLocalBoolVectorDecode_eq_boolVectorDecode]
    change boolF2Equiv (boolVectorDecode (3 * k) i j) = vectorDecode (3 * k) i j
    simp [boolVectorDecode]
  rw [hmap]
  rw [finList_filter_map_toFinset_eq_image]
  rw [finset_filter_image_vectorDecode_eq bits (fun x => x)]
  simp

theorem rawLocalSubspaceGeneratorRowsDirect_rowSpan_eq
    (k : ℕ) (bits : LocalSubspaceBitString k) :
    rowSpan (rawLocalSubspaceGeneratorRowsDirect k bits) =
      subspaceDecode bits := by
  unfold rowSpan
  rw [rowSet_eq_rowFinset,
    rowFinset_rawLocalSubspaceGeneratorRowsDirect_eq k bits]
  rw [subspaceDecode_eq_span_localSubspaceDecodedVectors]

theorem rawLocalSubspaceGeneratorRowsDirectClosure_eq
    (k : ℕ) (bits : LocalSubspaceBitString k) :
    rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k bits) =
      subspaceEncode (subspaceDecode bits) := by
  rw [rowSpanCharacteristicBits_eq_subspaceEncode,
    rawLocalSubspaceGeneratorRowsDirect_rowSpan_eq]

theorem localSubspaceOfBlockSpan_decode_eq
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k)
    (bits : LocalSubspaceBitString k) :
    localSubspaceOfBlockSpan I hU
        (localSubspaceDecodeToAmbient I hU bits) =
      subspaceDecode bits := by
  let E := localCoordSpaceEquiv I hU
  let L := localSubspaceToAmbientLinearMap I hU
  have hLinj : Function.Injective L := by
    intro a b hab
    apply E.symm.injective
    apply Subtype.ext
    exact hab
  ext z
  constructor
  · intro hz
    rcases (Submodule.mem_map).1 hz with ⟨c, hc, hcz⟩
    rcases (Submodule.mem_comap).1 hc with hcW
    rcases (Submodule.mem_map).1 hcW with ⟨s, hs, hLs⟩
    have hLE : L (E c) = (coordSpace (U.biUnion I.inst.vars)).subtype c := by
      simp [L, E, localSubspaceToAmbientLinearMap]
    have hse : s = E c := hLinj (hLs.trans hLE.symm)
    rw [← hcz]
    simpa [hse] using hs
  · intro hz
    apply (Submodule.mem_map).2
    let c := E.symm z
    have hcW :
        c ∈ (Submodule.comap (coordSpace (U.biUnion I.inst.vars)).subtype
          (localSubspaceDecodeToAmbient I hU bits)) := by
      apply (Submodule.mem_comap).2
      apply (Submodule.mem_map).2
      refine ⟨z, hz, ?_⟩
      simp [c, E, localSubspaceToAmbientLinearMap]
    refine ⟨c, hcW, ?_⟩
    simp [c, E]

theorem localCharacteristicGlobalBlockVertexEncode_eq_rowSpanClosure
    (I : BundledThreeLin) {ell k : ℕ}
    (x : GlobalBlockVertex I.inst ell k)
    (bits : LocalSubspaceBitString k)
    (hW : x.2.1 = localSubspaceDecodeToAmbient I x.1.2 bits) :
    (finsetBits x.1.1, rowSpanCharacteristicBits
      (rawLocalSubspaceGeneratorRowsDirect k bits)) =
      localCharacteristicGlobalBlockVertexEncode I x := by
  apply Prod.ext
  · rfl
  · unfold localCharacteristicGlobalBlockVertexEncode
    rw [rawLocalSubspaceGeneratorRowsDirectClosure_eq]
    unfold localSubspaceEncodeOfBlockSpan
    rw [hW]
    rw [localSubspaceOfBlockSpan_decode_eq]

/-- Enumerate local characteristic vectors as raw ambient Boolean rows. -/
def rawLocalAmbientGeneratorRowsDirect {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k) : List (BoolVector n) :=
  ((ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).filter localBits).map
    (fun i => rawLocalVectorToAmbientDirect T sourceBits
      (rawLocalBoolVectorDecode (3 * k) i))

/-- `rawLocalAmbientGeneratorRowsDirect`, taking a support-cardinality hypothesis. -/
def rawLocalAmbientGeneratorRowsOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (_hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) : List (BoolVector n) :=
  rawLocalAmbientGeneratorRowsDirect T sourceBits localBits

/-- The generator rows of a block span: the ambient local generator rows of `localBits`,
followed by the equation rows of the header `equationSourceBits`. -/
def rawBlockSpanGeneratorRowsDirect {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) : List (BoolVector n) :=
  rawLocalAmbientGeneratorRowsDirect T sourceBits localBits ++
    rawEquationGeneratorRows T equationSourceBits

/-- The span-validity test computed from the support list only: the local generator rows have
rank `ell + k`, and appending the equation rows of the header does not increase the rank. It
agrees with `rawLocalBlockSpanValid?` (`rawLocalBlockSpanValidDirect?_eq_raw`). -/
def rawLocalBlockSpanValidDirect? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k) : Bool :=
  if _ : (rawLocalSupportList T sourceBits).length = 3 * k then
    let localRows := rawLocalAmbientGeneratorRowsDirect T sourceBits localBits
    decide (pivotRank localRows = ell + k ∧
      pivotRank localRows =
        pivotRank (localRows ++ rawEquationGeneratorRows T sourceBits))
  else false

theorem rawLocalAmbientGeneratorRowsOfCard_length_le {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    (rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits).length ≤
      2 ^ (3 * k) := by
  unfold rawLocalAmbientGeneratorRowsOfCard rawLocalAmbientGeneratorRowsDirect
  simp only [List.length_map]
  calc
    ((ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).filter localBits).length ≤
        (ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).length :=
      List.length_filter_le _ _
    _ = 2 ^ (3 * k) := by
      rw [← List.toFinset_card_of_nodup
        (ExecutableSourceEncoding.Raw.finList_nodup (2 ^ (3 * k))),
        ExecutableSourceEncoding.Raw.finList_toFinset]
      simp

theorem rawLocalAmbientGeneratorRowsOfCard_eq_semantic {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits =
      rawLocalAmbientGeneratorRows T hcard sourceBits hU localBits := by
  unfold rawLocalAmbientGeneratorRowsOfCard rawLocalAmbientGeneratorRows
  unfold rawLocalAmbientGeneratorRowsDirect
  apply List.map_congr_left
  intro i hi
  have hdirect := rawLocalVectorToAmbientDirect_eq_semantic T hcard sourceBits hU hsupport
    (rawLocalBoolVectorDecode (3 * k) i)
  rw [rawLocalBoolVectorDecode_eq_boolVectorDecode] at hdirect
  have hbool :
      (fun j => boolF2Equiv (boolVectorDecode (3 * k) i j)) = vectorDecode (3 * k) i := by
    funext j
    simp [boolVectorDecode]
  rw [hbool] at hdirect
  simpa only [rawLocalBoolVectorDecode_eq_boolVectorDecode] using hdirect

/-- The raw Boolean rows for one block span, with no semantic tuple argument. -/
def rawBlockSpanGeneratorRowsOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) : List (BoolVector n) :=
  rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits ++
    rawEquationGeneratorRows T equationSourceBits

theorem rawBlockSpanGeneratorRowsOfCard_length_le {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) :
    (rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits
      equationSourceBits).length ≤ 2 ^ (3 * k) + m := by
  unfold rawBlockSpanGeneratorRowsOfCard
  rw [List.length_append]
  exact Nat.add_le_add
    (rawLocalAmbientGeneratorRowsOfCard_length_le T sourceBits hsupport localBits)
    (rawEquationGeneratorRows_length_le T equationSourceBits)

/-- The raw Boolean rows for a pair of local spans, with no semantic tuple argument. -/
def rawLocalSpanPairGeneratorRowsOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool)
    (hleft : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) : List (BoolVector n) :=
  rawLocalAmbientGeneratorRowsOfCard T leftSourceBits hleft leftBits ++
    rawLocalAmbientGeneratorRowsOfCard T rightSourceBits hright rightBits

theorem rawLocalSpanPairGeneratorRowsOfCard_length_le {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool)
    (hleft : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) :
    (rawLocalSpanPairGeneratorRowsOfCard T leftSourceBits hleft leftBits
      rightSourceBits hright rightBits).length ≤ 2 * 2 ^ (3 * k) := by
  unfold rawLocalSpanPairGeneratorRowsOfCard
  rw [List.length_append]
  calc
    (rawLocalAmbientGeneratorRowsOfCard T leftSourceBits hleft leftBits).length +
        (rawLocalAmbientGeneratorRowsOfCard T rightSourceBits hright rightBits).length ≤
        2 ^ (3 * k) + 2 ^ (3 * k) := Nat.add_le_add
      (rawLocalAmbientGeneratorRowsOfCard_length_le T leftSourceBits hleft leftBits)
      (rawLocalAmbientGeneratorRowsOfCard_length_le T rightSourceBits hright rightBits)
    _ = 2 * 2 ^ (3 * k) := by ring

theorem rawBlockSpanGeneratorRowsOfCard_eq_semantic {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k)
    (equationSourceBits : Fin m → Bool) :
    rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits equationSourceBits =
      rawBlockSpanGeneratorRows T hcard sourceBits hU localBits equationSourceBits := by
  simp [rawBlockSpanGeneratorRowsOfCard, rawBlockSpanGeneratorRows,
    rawLocalAmbientGeneratorRowsOfCard_eq_semantic T hcard sourceBits hU hsupport localBits]

theorem rawLocalSpanPairGeneratorRowsOfCard_eq_semantic {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (leftSourceBits : Fin m → Bool)
    (hleft : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) :
    rawLocalSpanPairGeneratorRowsOfCard T leftSourceBits hleftSupport leftBits
        rightSourceBits hrightSupport rightBits =
      rawLocalSpanPairGeneratorRows T hcard leftSourceBits hleft leftBits
        rightSourceBits hright rightBits := by
  simp [rawLocalSpanPairGeneratorRowsOfCard, rawLocalSpanPairGeneratorRows,
    rawLocalAmbientGeneratorRowsOfCard_eq_semantic T hcard leftSourceBits hleft
      hleftSupport leftBits,
    rawLocalAmbientGeneratorRowsOfCard_eq_semantic T hcard rightSourceBits hright
      hrightSupport rightBits]

/-- Check that a local table defines a valid block span of dimension `ell + k`. -/
def rawLocalBlockSpanValid? {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (localBits : LocalSubspaceBitString k) : Bool :=
  if hsupport : (rawLocalSupport T sourceBits).card = 3 * k then
    let localRows := rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits
    decide (pivotRank localRows = ell + k ∧
      pivotRank localRows =
        pivotRank (localRows ++ rawEquationGeneratorRows T sourceBits))
  else false

theorem rawLocalBlockSpanValidDirect?_eq_raw {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (sourceBits : Fin m → Bool)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits localBits =
      rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits := by
  have hlen : (rawLocalSupportList T sourceBits).length = 3 * k :=
    rawLocalSupportList_length_of_card T sourceBits hsupport
  unfold rawLocalBlockSpanValidDirect? rawLocalBlockSpanValid?
  rw [dite_eq_left hlen, dite_eq_left hsupport]
  rfl

/-- The ambient span decoded from a local table is supported on the selected variables. -/
theorem localSubspaceDecodeToAmbient_le_coordSpace
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k) :
    localSubspaceDecodeToAmbient I hU bits ≤
      coordSpace (U.biUnion I.inst.vars) := by
  intro y hy
  rcases (Submodule.mem_map).1 hy with ⟨x, hx, hxy⟩
  rw [← hxy]
  change (coordSpace (U.biUnion I.inst.vars)).subtype
      ((localCoordSpaceEquiv I hU).symm x) ∈ coordSpace (U.biUnion I.inst.vars)
  exact (localCoordSpaceEquiv I hU).symm x |>.property

/-- The pivot rank of the raw local generator rows is the dimension of the decoded ambient
span. -/
theorem rawLocalPivotRankOfCard_eq_finrank {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    pivotRank (rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits) =
      Module.finrank F2
        (localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset sourceBits ∈
              legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hU)
          localBits) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hU' : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  have hrows : rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits =
      localSubspaceAmbientGeneratorRows I hU' localBits := by
    rw [rawLocalAmbientGeneratorRowsOfCard_eq_semantic T hcard sourceBits hU
      hsupport localBits]
    exact rawLocalAmbientGeneratorRows_eq_semantic T hcard hthin hdegree
      sourceBits hU localBits
  calc
    pivotRank (rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits) =
        pivotRank (localSubspaceAmbientGeneratorRows I hU' localBits) := by
      exact congrArg pivotRank hrows
    _ = generatorSpanRank (rowFinset
        (localSubspaceAmbientGeneratorRows I hU' localBits)) :=
      pivotRank_eq_generatorSpanRank _
    _ = generatorSpanRank (localSubspaceAmbientGenerators I hU' localBits) := by
      exact congrArg generatorSpanRank
        (rowFinset_localSubspaceAmbientGeneratorRows_eq I hU' localBits)
    _ = Module.finrank F2
        (Submodule.span F2
          (localSubspaceAmbientGenerators I hU' localBits : Set (Fin I.n → F2))) :=
      generatorSpanRank_eq_finrank_span _
    _ = Module.finrank F2
        (localSubspaceDecodeToAmbient I hU' localBits) := by
      exact congrArg (fun W : Submodule F2 (Fin I.n → F2) => Module.finrank F2 W)
        (localSubspaceDecodeToAmbient_eq_span_generators I hU' localBits).symm

/-- `W` and `W ⊔ H` have the same dimension iff `H ≤ W`. -/
theorem finrank_eq_finrank_sup_iff_le {n : ℕ}
    (W H : Submodule F2 (Fin n → F2)) :
    Module.finrank F2 W = Module.finrank F2
        (W ⊔ H : Submodule F2 (Fin n → F2)) ↔ H ≤ W := by
  constructor
  · intro hdim
    have hEq : W = W ⊔ H :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left hdim
    rw [hEq]
    exact le_sup_right
  · intro hle
    rw [sup_eq_left.mpr hle]

/-- The pivot rank of the local generator rows followed by the raw equation rows is the
dimension of the decoded span joined with the equation space. -/
theorem rawBlockSpanPivotRankOfCard_eq_finrank_sup_eqSpace {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    pivotRank (rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits sourceBits) =
      Module.finrank F2
        ((localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset sourceBits ∈
              legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hU)
          localBits : Submodule F2 (Fin n → F2)) ⊔
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
            (bitsFinset sourceBits) : Submodule F2 (Fin n → F2)) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hU' : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  have hrows : rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits sourceBits =
      blockSpanGeneratorRows I hU' localBits sourceBits := by
    rw [rawBlockSpanGeneratorRowsOfCard_eq_semantic T hcard sourceBits hU
      hsupport localBits sourceBits]
    simpa [I] using
      (rawBlockSpanGeneratorRows_eq_semantic T hcard hthin hdegree sourceBits hU
        localBits sourceBits)
  calc
    pivotRank (rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits sourceBits) =
        pivotRank (blockSpanGeneratorRows I hU' localBits sourceBits) := by
      exact congrArg pivotRank hrows
    _ = generatorSpanRank (blockSpanGenerators I hU' localBits
        (bitsFinset sourceBits)) :=
      pivotRank_blockSpanGeneratorRows_eq_generatorSpanRank I hU' localBits sourceBits
    _ = Module.finrank F2
        ((localSubspaceDecodeToAmbient I hU' localBits :
          Submodule F2 (Fin I.n → F2)) ⊔
          (I.inst.eqSpace (bitsFinset sourceBits) :
            Submodule F2 (Fin I.n → F2)) : Submodule F2 (Fin I.n → F2)) :=
      blockSpanGeneratorRank_eq_finrank_sup_eqSpace I hU' localBits
        (bitsFinset sourceBits)

/-- The raw span-validity bit holds iff the decoded span satisfies the block-span
conditions (dimension `ell + k`, containing the equation space). -/
theorem rawLocalBlockSpanValid?_iff_blockConditions {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (hsupport : (rawLocalSupport T sourceBits).card = 3 * k)
    (localBits : LocalSubspaceBitString k) :
    rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true ↔
      Module.finrank F2
          (localSubspaceDecodeToAmbient
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (by
              change bitsFinset sourceBits ∈
                legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
              exact hU)
            localBits) = ell + k ∧
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
            (bitsFinset sourceBits) ≤
            localSubspaceDecodeToAmbient
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (by
              change bitsFinset sourceBits ∈
                legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
              exact hU)
            localBits := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hU' : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  let W : Submodule F2 (Fin I.n → F2) :=
    localSubspaceDecodeToAmbient I hU' localBits
  let H : Submodule F2 (Fin I.n → F2) := I.inst.eqSpace (bitsFinset sourceBits)
  let localRows := rawLocalAmbientGeneratorRowsOfCard T sourceBits hsupport localBits
  let blockRows := rawBlockSpanGeneratorRowsOfCard T sourceBits hsupport localBits sourceBits
  change rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true ↔
    Module.finrank F2 W = ell + k ∧ H ≤ W
  have hlocal : pivotRank localRows = Module.finrank F2 W := by
    simpa [localRows, W, I] using
      (rawLocalPivotRankOfCard_eq_finrank T hcard hthin hdegree sourceBits hU
        hsupport localBits)
  have hblock : pivotRank blockRows =
      Module.finrank F2 (W ⊔ H : Submodule F2 (Fin I.n → F2)) := by
    have hblock0 :=
      rawBlockSpanPivotRankOfCard_eq_finrank_sup_eqSpace T hcard hthin hdegree
        sourceBits hU hsupport localBits
    change pivotRank blockRows =
      Module.finrank F2 (W ⊔ H : Submodule F2 (Fin I.n → F2)) at hblock0
    exact hblock0
  constructor
  · intro hvalid
    simp only [rawLocalBlockSpanValid?, dite_eq_left hsupport] at hvalid
    have hraw : pivotRank localRows = ell + k ∧
        pivotRank localRows =
          pivotRank (localRows ++ rawEquationGeneratorRows T sourceBits) := by
      simpa only [localRows, decide_eq_true_eq] using hvalid
    have hdim : Module.finrank F2 W =
        Module.finrank F2 (W ⊔ H : Submodule F2 (Fin I.n → F2)) := by
      calc
        Module.finrank F2 W = pivotRank localRows := hlocal.symm
        _ = pivotRank blockRows := hraw.2
        _ = Module.finrank F2 (W ⊔ H : Submodule F2 (Fin I.n → F2)) := hblock
    refine ⟨?_, (finrank_eq_finrank_sup_iff_le W H).1 hdim⟩
    exact hlocal.symm.trans hraw.1
  · rintro ⟨hWrank, hH⟩
    have hlocalrank : pivotRank localRows = ell + k := hlocal.trans hWrank
    have hdim : Module.finrank F2 W =
        Module.finrank F2 (W ⊔ H : Submodule F2 (Fin I.n → F2)) :=
      (finrank_eq_finrank_sup_iff_le W H).2 hH
    have hraw : pivotRank localRows = pivotRank blockRows := by
      calc
        pivotRank localRows = Module.finrank F2 W := hlocal
        _ = Module.finrank F2 (W ⊔ H : Submodule F2 (Fin I.n → F2)) := hdim
        _ = pivotRank blockRows := hblock.symm
    simp only [rawLocalBlockSpanValid?, dite_eq_left hsupport]
    exact decide_eq_true_eq.mpr ⟨hlocalrank, hraw⟩

/-- A valid local generator table gives exactly a Section 4 block span: its decoded span is
`L + H_U` for some `ell`-dimensional `L` disjoint from the equation space. The generator table
is not required to be the unique presentation of that span. -/
theorem rawLocalBlockSpanValidDirect?_iff_paperSpan
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (localBits : LocalSubspaceBitString k) :
    rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits localBits = true ↔
      ∃ L : Submodule F2 (Fin n → F2),
        Module.finrank F2 L = ell ∧
        L ⊓ (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset sourceBits) = ⊥ ∧
        localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (by
            change bitsFinset sourceBits ∈
              legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
            exact hU)
          localBits =
          L ⊔ (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
            (bitsFinset sourceBits) := by
  classical
  have hheader : rawLegitimateHeader? T k sourceBits = true :=
    (rawLegitimateHeader?_iff T hcard sourceBits).2 hU
  have hsupport : (rawLocalSupport T sourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard sourceBits hheader
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hU' : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  let W : Submodule F2 (Fin n → F2) :=
    localSubspaceDecodeToAmbient I hU' localBits
  let H : Submodule F2 (Fin n → F2) := I.inst.eqSpace (bitsFinset sourceBits)
  have hHdim : Module.finrank F2 H = k := by
    change Module.finrank F2
      ((ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard).eqSpace
        (bitsFinset sourceBits)) = k
    rw [finrank_eqSpace (legit_of_mem_legitTuples hU),
      card_of_mem_legitTuples hU]
  have hcore :
      rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits localBits = true ↔
        Module.finrank F2 W = ell + k ∧ H ≤ W := by
    rw [rawLocalBlockSpanValidDirect?_eq_raw T sourceBits hsupport localBits]
    exact rawLocalBlockSpanValid?_iff_blockConditions T hcard hthin hdegree sourceBits
      hU hsupport localBits
  have hpaper :
      (Module.finrank F2 W = ell + k ∧ H ≤ W) ↔
        ∃ L : Submodule F2 (Fin n → F2),
          Module.finrank F2 L = ell ∧ L ⊓ H = ⊥ ∧ W = L ⊔ H := by
    constructor
    · rintro ⟨hWdim, hHW⟩
      obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl H
      let L : Submodule F2 (Fin n → F2) := C ⊓ W
      have hSum : L ⊔ H = W := by
        apply le_antisymm
        · exact sup_le inf_le_right hHW
        · intro x hxW
          have hxHC : x ∈ H ⊔ C := by
            rw [hcompl.sup_eq_top]
            exact Submodule.mem_top
          rcases Submodule.mem_sup.mp hxHC with ⟨h, hh, c, hc, hEq⟩
          have hcW : c ∈ W := by
            have hxsub : x - h ∈ W := W.sub_mem hxW (hHW hh)
            rw [← hEq] at hxsub
            simpa using hxsub
          have hcL : c ∈ L := ⟨hc, hcW⟩
          rw [← hEq, add_comm]
          exact Submodule.add_mem_sup hcL hh
      have hInf : L ⊓ H = ⊥ := by
        have hbot : C ⊓ H = ⊥ := by
          rw [inf_comm, hcompl.disjoint.eq_bot]
        apply le_antisymm
        · intro x hx
          have hx' : x ∈ C ⊓ H := ⟨hx.1.1, hx.2⟩
          rw [hbot] at hx'
          exact hx'
        · exact bot_le
      have hLdim : Module.finrank F2 L = ell := by
        have hformula := Submodule.finrank_sup_add_finrank_inf_eq L H
        rw [hSum, hInf, hWdim, hHdim] at hformula
        simp at hformula
        omega
      exact ⟨L, hLdim, hInf, hSum.symm⟩
    · rintro ⟨L, hLdim, hLdisjoint, hWsum⟩
      have hWdim : Module.finrank F2 W = ell + k := by
        have hformula := Submodule.finrank_sup_add_finrank_inf_eq L H
        rw [← hWsum, hLdisjoint, hLdim, hHdim] at hformula
        simp at hformula
        omega
      have hHW : H ≤ W := by
        rw [hWsum]
        exact le_sup_right
      exact ⟨hWdim, hHW⟩
  change rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits localBits = true ↔
    ∃ L : Submodule F2 (Fin n → F2),
      Module.finrank F2 L = ell ∧
      L ⊓ H = ⊥ ∧ W = L ⊔ H
  exact hcore.trans hpaper

/-- For a legitimate raw header, the span-validity test accepts a local table iff the vertex
decoder `localCharacteristicGlobalBlockVertexDecode?` returns a vertex. -/
theorem rawLocalBlockSpanValid?_iff_localCharacteristicDecode_ne_none
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (localBits : LocalSubspaceBitString k) :
    rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true ↔
      localCharacteristicGlobalBlockVertexDecode?
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          ell k (sourceBits, localBits) ≠ none := by
  classical
  have hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
  have hU' : bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  have hU0 : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hU
  have hsupport : (rawLocalSupport T sourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard sourceBits hheader
  have hcardU : (bitsFinset sourceBits).card = k :=
    card_of_mem_legitTuples hU
  let W : Submodule F2 (Fin n → F2) :=
    localSubspaceDecodeToAmbient
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      hU' localBits
  have hWle : W ≤
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.varSpace
        (bitsFinset sourceBits) := by
    rw [(ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.varSpace_eq_coordSpace]
    have hcoord := localSubspaceDecodeToAmbient_le_coordSpace
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) hU' localBits
    change localSubspaceDecodeToAmbient
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) hU' localBits ≤
      coordSpace ((bitsFinset sourceBits).biUnion
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.vars) at hcoord
    exact hcoord
  constructor
  · intro hvalid
    have hcore :=
      (rawLocalBlockSpanValid?_iff_blockConditions T hcard hthin hdegree sourceBits hU
        hsupport localBits).1 hvalid
    change Module.finrank F2 W = ell + k ∧
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset sourceBits) ≤ W at hcore
    have hWrank : Module.finrank F2 W = ell + (bitsFinset sourceBits).card := by
      rw [hcardU]
      exact hcore.1
    have hHW0 :
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
            (bitsFinset sourceBits) ≤
          localSubspaceDecodeToAmbient
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hU0 localBits := by
      rw [localSubspaceDecodeToAmbient_eq_of_finset_eq
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hU' hU0 rfl localBits]
      exact hcore.2
    have hWle0 :
        localSubspaceDecodeToAmbient
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hU0 localBits ≤
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.varSpace
            (bitsFinset sourceBits) := by
      rw [localSubspaceDecodeToAmbient_eq_of_finset_eq
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hU' hU0 rfl localBits]
      exact hWle
    have hWrank0 :
        Module.finrank F2
            (localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hU0 localBits) = ell + (bitsFinset sourceBits).card := by
      rw [localSubspaceDecodeToAmbient_eq_of_finset_eq
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hU' hU0 rfl localBits]
      exact hWrank
    have hsome :
        globalBlockVertexDecodeCore
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            ell k (bitsFinset sourceBits)
            (localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hU0 localBits) ≠ none := by
      unfold globalBlockVertexDecodeCore
      split
      · next h =>
        have hEq := localSubspaceDecodeToAmbient_eq_of_finset_eq
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hU0 h rfl localBits
        have hHW_h :
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
                (bitsFinset sourceBits) ≤
              localSubspaceDecodeToAmbient
                (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                h localBits := by
          rw [hEq]
          exact hHW0
        have hWle_h :
            localSubspaceDecodeToAmbient
                (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                h localBits ≤
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.varSpace
                (bitsFinset sourceBits) := by
          rw [hEq]
          exact hWle0
        have hWrank_h :
            Module.finrank F2
                (localSubspaceDecodeToAmbient
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                  h localBits) = ell + (bitsFinset sourceBits).card := by
          rw [hEq]
          exact hWrank0
        simp [hWrank0] ; rfl
      · next h => exact (h hU0).elim
    have hdecode :
        localCharacteristicGlobalBlockVertexDecode?
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            ell k (sourceBits, localBits) ≠ none := by
      unfold localCharacteristicGlobalBlockVertexDecode?
      split
      · next h =>
        rw [localSubspaceDecodeToAmbient_eq_of_finset_eq
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hU0 h rfl localBits]
        exact hsome
      · next h => exact (h hU0).elim
    exact hdecode
  · intro hdecode
    have hdecodeCore :
        globalBlockVertexDecodeCore
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            ell k (bitsFinset sourceBits) W ≠ none := by
      unfold localCharacteristicGlobalBlockVertexDecode? at hdecode
      split at hdecode
      · next h =>
        have hcore0 :
            globalBlockVertexDecodeCore
                (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                ell k (bitsFinset sourceBits)
                (localSubspaceDecodeToAmbient
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                  hU0 localBits) ≠ none := by
          rw [localSubspaceDecodeToAmbient_eq_of_finset_eq
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hU0 h rfl localBits] at hdecode
          exact hdecode
        rw [localSubspaceDecodeToAmbient_eq_of_finset_eq
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hU' hU0 rfl localBits] at hcore0
        exact hcore0
      · next h => exact (hdecode rfl).elim
    have hHW :
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
            (bitsFinset sourceBits) ≤ W := by
      by_contra hHW
      apply hdecodeCore
      unfold globalBlockVertexDecodeCore
      split
      · next hU1 => rfl
      · next hU1 => rfl
    have hWrank : Module.finrank F2 W = ell + (bitsFinset sourceBits).card := by
      by_contra hWrank
      apply hdecodeCore
      unfold globalBlockVertexDecodeCore
      split
      · next hU1 =>
        split
        · next hWle1 =>
          split
          · next hWrank1 => exact (hWrank hWrank1).elim
          · next hWrank1 => rfl
        · next hWle1 => rfl
      · next hU1 => rfl
    apply (rawLocalBlockSpanValid?_iff_blockConditions T hcard hthin hdegree sourceBits hU
      hsupport localBits).2
    change Module.finrank F2 W = ell + k ∧
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
          (bitsFinset sourceBits) ≤ W
    refine ⟨?_, hHW⟩
    rw [hcardU] at hWrank
    exact hWrank

/-- A vertex returned by `localCharacteristicGlobalBlockVertexDecode?` has the decoded header
as its equation tuple and the decoded local span as its subspace. -/
theorem localCharacteristicGlobalBlockVertexDecode?_some_fields
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k)
    (hU' : bitsFinset sourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k)
    {x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k}
    (hdecode :
      localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        ell k (sourceBits, localBits) = some x) :
      x.1.1 = bitsFinset sourceBits ∧
      x.2.1 = localSubspaceDecodeToAmbient
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hU'
        localBits := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  change localCharacteristicGlobalBlockVertexDecode? I ell k
      (sourceBits, localBits) = some x at hdecode
  unfold localCharacteristicGlobalBlockVertexDecode? at hdecode
  split at hdecode
  · next hU0 =>
    unfold globalBlockVertexDecodeCore at hdecode
    split at hdecode
    · next hHW =>
      split at hdecode
      · next hWle =>
        split at hdecode
        · next hWrank =>
          split at hdecode
          · next hWrank =>
            rcases x with ⟨⟨Ux, hUx⟩, ⟨Wx, hWx⟩⟩
            cases hdecode
            refine ⟨rfl, ?_⟩
            exact (localSubspaceDecodeToAmbient_eq_of_finset_eq I hU' hU0 rfl localBits)
          · next hWrank => simp_all
        · next hWrank => simp_all
      · next hWle => simp_all
    · next hHW => simp_all
  · next hU0 => simp_all

/-- The raw 1-to-1 rank test on a candidate pair: `oneToOneRankTestFromRows` on the block-span
and local-span generator rows when both local supports have `3 * k` elements, `false`
otherwise. -/
def rawOneToOneRankTestOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k) : Bool :=
  if hleft : (rawLocalSupport T leftSourceBits).card = 3 * k then
    if hright : (rawLocalSupport T rightSourceBits).card = 3 * k then
      oneToOneRankTestFromRows
        (rawBlockSpanGeneratorRowsOfCard T leftSourceBits hleft leftBits rightSourceBits)
        (rawBlockSpanGeneratorRowsOfCard T rightSourceBits hright rightBits leftSourceBits)
        (rawLocalSpanPairGeneratorRowsOfCard T leftSourceBits hleft leftBits
          rightSourceBits hright rightBits)
    else false
  else false

/-- The raw 2-to-2 rank test on a candidate pair: `twoToTwoRankTestFromRows` on the block-span
and local-span generator rows when both local supports have `3 * k` elements, `false`
otherwise. -/
def rawTwoToTwoRankTestOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k) : Bool :=
  if hleft : (rawLocalSupport T leftSourceBits).card = 3 * k then
    if hright : (rawLocalSupport T rightSourceBits).card = 3 * k then
      twoToTwoRankTestFromRows
        (rawBlockSpanGeneratorRowsOfCard T leftSourceBits hleft leftBits rightSourceBits)
        (rawBlockSpanGeneratorRowsOfCard T rightSourceBits hright rightBits leftSourceBits)
        (rawLocalSpanPairGeneratorRowsOfCard T leftSourceBits hleft leftBits
          rightSourceBits hright rightBits)
    else false
    else false

/-- The raw Boolean generator rows of the two local spans of a candidate pair, computed from
the support lists only. -/
def rawLocalSpanPairGeneratorRowsDirect {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (rightBits : LocalSubspaceBitString k) : List (BoolVector n) :=
  rawLocalAmbientGeneratorRowsDirect T leftSourceBits leftBits ++
    rawLocalAmbientGeneratorRowsDirect T rightSourceBits rightBits

/-- The 1-to-1 rank test computed from the support lists and row lists only. -/
def rawOneToOneRankTestDirect? {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k) : Bool :=
  if _ : (rawLocalSupportList T leftSourceBits).length = 3 * k then
    if _ : (rawLocalSupportList T rightSourceBits).length = 3 * k then
      oneToOneRankTestFromRows
        (rawBlockSpanGeneratorRowsDirect T leftSourceBits leftBits rightSourceBits)
        (rawBlockSpanGeneratorRowsDirect T rightSourceBits rightBits leftSourceBits)
        (rawLocalSpanPairGeneratorRowsDirect T leftSourceBits leftBits rightSourceBits rightBits)
    else false
  else false

/-- The 2-to-2 rank test computed from the support lists and row lists only. -/
def rawTwoToTwoRankTestDirect? {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k) : Bool :=
  if _ : (rawLocalSupportList T leftSourceBits).length = 3 * k then
    if _ : (rawLocalSupportList T rightSourceBits).length = 3 * k then
      twoToTwoRankTestFromRows
        (rawBlockSpanGeneratorRowsDirect T leftSourceBits leftBits rightSourceBits)
        (rawBlockSpanGeneratorRowsDirect T rightSourceBits rightBits leftSourceBits)
        (rawLocalSpanPairGeneratorRowsDirect T leftSourceBits leftBits rightSourceBits rightBits)
    else false
  else false

theorem rawOneToOneRankTestDirect?_eq_of_card {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool)
    (hleft : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) :
    rawOneToOneRankTestDirect? T leftSourceBits leftBits rightSourceBits rightBits =
      rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits := by
  have hleftLength : (rawLocalSupportList T leftSourceBits).length = 3 * k :=
    rawLocalSupportList_length_of_card T leftSourceBits hleft
  have hrightLength : (rawLocalSupportList T rightSourceBits).length = 3 * k :=
    rawLocalSupportList_length_of_card T rightSourceBits hright
  unfold rawOneToOneRankTestDirect? rawOneToOneRankTestOfCard
  rw [dite_eq_left hleftLength, dite_eq_left hrightLength, dite_eq_left hleft, dite_eq_left hright]
  rfl

theorem rawTwoToTwoRankTestDirect?_eq_of_card {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool)
    (hleft : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) :
    rawTwoToTwoRankTestDirect? T leftSourceBits leftBits rightSourceBits rightBits =
      rawTwoToTwoRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits := by
  have hleftLength : (rawLocalSupportList T leftSourceBits).length = 3 * k :=
    rawLocalSupportList_length_of_card T leftSourceBits hleft
  have hrightLength : (rawLocalSupportList T rightSourceBits).length = 3 * k :=
    rawLocalSupportList_length_of_card T rightSourceBits hright
  unfold rawTwoToTwoRankTestDirect? rawTwoToTwoRankTestOfCard
  rw [dite_eq_left hleftLength, dite_eq_left hrightLength, dite_eq_left hleft, dite_eq_left hright]
  rfl

/-- A bound, depending only on the dimensions, on the work of the three rank tests for either
constraint type. -/

def rawRankTestWorkAt (n m k : ℕ) : ℕ :=
  2 * ((2 ^ (3 * k) + m) * (2 * (2 ^ (3 * k) + m) + 1) * (n + 1)) +
    (2 * 2 ^ (3 * k)) * (2 * (2 * 2 ^ (3 * k)) + 1) * (n + 1)

/-- The work of the three rank tests on a candidate pair, computed from its generator rows by
`rankTestWorkFromRows`. -/
def rawRankTestWorkOfCard {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool)
    (hleft : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) : ℕ :=
  rankTestWorkFromRows
    (rawBlockSpanGeneratorRowsOfCard T leftSourceBits hleft leftBits rightSourceBits)
    (rawBlockSpanGeneratorRowsOfCard T rightSourceBits hright rightBits leftSourceBits)
    (rawLocalSpanPairGeneratorRowsOfCard T leftSourceBits hleft leftBits
      rightSourceBits hright rightBits)

theorem rawRankTestWorkOfCard_le_at {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftSourceBits : Fin m → Bool)
    (hleft : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hright : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) :
    rawRankTestWorkOfCard T leftSourceBits hleft leftBits rightSourceBits hright rightBits ≤
      rawRankTestWorkAt n m k := by
  let leftRows :=
    rawBlockSpanGeneratorRowsOfCard T leftSourceBits hleft leftBits rightSourceBits
  let rightRows :=
    rawBlockSpanGeneratorRowsOfCard T rightSourceBits hright rightBits leftSourceBits
  let pairRows :=
    rawLocalSpanPairGeneratorRowsOfCard T leftSourceBits hleft leftBits
      rightSourceBits hright rightBits
  let A : ℕ := 2 ^ (3 * k) + m
  let pairBound : ℕ := 2 * 2 ^ (3 * k)
  have hleftLength : leftRows.length ≤ A := by
    exact rawBlockSpanGeneratorRowsOfCard_length_le T leftSourceBits hleft leftBits
      rightSourceBits
  have hrightLength : rightRows.length ≤ A := by
    exact rawBlockSpanGeneratorRowsOfCard_length_le T rightSourceBits hright rightBits
      leftSourceBits
  have hpairLength : pairRows.length ≤ pairBound := by
    exact rawLocalSpanPairGeneratorRowsOfCard_length_le T leftSourceBits hleft leftBits
      rightSourceBits hright rightBits
  have hleftCoeff : 2 * leftRows.length + 1 ≤ 2 * A + 1 := by
    omega
  have hrightCoeff : 2 * rightRows.length + 1 ≤ 2 * A + 1 := by
    omega
  have hpairCoeff : 2 * pairRows.length + 1 ≤ 2 * pairBound + 1 := by
    omega
  have hleftWork :
      leftRows.length * (2 * leftRows.length + 1) * (n + 1) ≤
        A * (2 * A + 1) * (n + 1) := by
    calc
      leftRows.length * (2 * leftRows.length + 1) * (n + 1) ≤
          A * (2 * leftRows.length + 1) * (n + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hleftLength)
      _ ≤ A * (2 * A + 1) * (n + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hleftCoeff)
  have hrightWork :
      rightRows.length * (2 * rightRows.length + 1) * (n + 1) ≤
        A * (2 * A + 1) * (n + 1) := by
    calc
      rightRows.length * (2 * rightRows.length + 1) * (n + 1) ≤
          A * (2 * rightRows.length + 1) * (n + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrightLength)
      _ ≤ A * (2 * A + 1) * (n + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrightCoeff)
  have hpairWork :
      pairRows.length * (2 * pairRows.length + 1) * (n + 1) ≤
        pairBound * (2 * pairBound + 1) * (n + 1) := by
    calc
      pairRows.length * (2 * pairRows.length + 1) * (n + 1) ≤
          pairBound * (2 * pairRows.length + 1) * (n + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpairLength)
      _ ≤ pairBound * (2 * pairBound + 1) * (n + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpairCoeff)
  have hrows := rankTestWorkFromRows_le_at leftRows rightRows pairRows
  change rankTestWorkFromRows leftRows rightRows pairRows ≤ _
  calc
    rankTestWorkFromRows leftRows rightRows pairRows ≤
        leftRows.length * (2 * leftRows.length + 1) * (n + 1) +
          rightRows.length * (2 * rightRows.length + 1) * (n + 1) +
          pairRows.length * (2 * pairRows.length + 1) * (n + 1) := hrows
    _ ≤ A * (2 * A + 1) * (n + 1) +
          A * (2 * A + 1) * (n + 1) +
          pairBound * (2 * pairBound + 1) * (n + 1) := by
      exact Nat.add_le_add (Nat.add_le_add hleftWork hrightWork) hpairWork
    _ = rawRankTestWorkAt n m k := by
      simp [rawRankTestWorkAt, A, pairBound]
      ring

/-- The rank-test work bound `rawRankTestWorkAt`, at source size `n := m`, is a
fixed-parameter cubic `PolyInN` function of `m`. -/
theorem rawRankTestWorkAt_polyInN (k : ℕ) :
    PCP.SlidingScale.PolyInN (fun m => (rawRankTestWorkAt m m k : ℝ)) := by
  let A : ℕ := 2 ^ (3 * k)
  let R : ℕ := 4 * (A + 1) * (2 * A + 3) + 4 * A * (4 * A + 1)
  let degree : ℕ := 3
  refine ⟨(1 + R : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + R by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro m hm
    have hm1 : 1 ≤ m := by omega
    have hmplus : m + 1 ≤ 2 * m := by omega
    have hA : A ≤ A * m := by
      calc
        A = A * 1 := by simp
        _ ≤ A * m := Nat.mul_le_mul_left A hm1
    have hAm : A + m ≤ (A + 1) * m := by
      calc
        A + m ≤ A * m + m := Nat.add_le_add_right hA m
        _ = (A + 1) * m := by ring
    have h2A : 2 * A ≤ 2 * A * m := by
      calc
        2 * A = (2 * A) * 1 := by simp
        _ ≤ (2 * A) * m := Nat.mul_le_mul_left (2 * A) hm1
    have h2m : 2 * m + 1 ≤ 3 * m := by omega
    have h2Am : 2 * (A + m) + 1 ≤ (2 * A + 3) * m := by
      calc
        2 * (A + m) + 1 = 2 * A + (2 * m + 1) := by ring
        _ ≤ 2 * A * m + 3 * m := Nat.add_le_add h2A h2m
        _ = (2 * A + 3) * m := by ring
    have hmPow : m ≤ m ^ 3 := by
      have hpow : 1 ≤ m ^ 2 := one_le_pow_of_one_le' hm1 2
      calc
        m = m * 1 := by simp
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m hpow
        _ = m ^ 3 := by ring
    have hleft :
        (A + m) * (2 * (A + m) + 1) * (m + 1) ≤
          2 * (A + 1) * (2 * A + 3) * m ^ 3 := by
      calc
        (A + m) * (2 * (A + m) + 1) * (m + 1) ≤
            ((A + 1) * m) * ((2 * A + 3) * m) * (2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul hAm h2Am) hmplus
        _ = 2 * (A + 1) * (2 * A + 3) * m ^ 3 := by ring
    have hpair :
        (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤
          4 * A * (4 * A + 1) * m ^ 3 := by
      calc
        (2 * A) * (2 * (2 * A) + 1) * (m + 1) =
            (2 * A) * (4 * A + 1) * (m + 1) := by ring
        _ ≤ (2 * A) * (4 * A + 1) * (2 * m) :=
          Nat.mul_le_mul_left ((2 * A) * (4 * A + 1)) hmplus
        _ = 4 * A * (4 * A + 1) * m := by ring
        _ ≤ 4 * A * (4 * A + 1) * m ^ 3 :=
          Nat.mul_le_mul_left (4 * A * (4 * A + 1)) hmPow
    have hrank : rawRankTestWorkAt m m k ≤ R * m ^ 3 := by
      change
        2 * ((A + m) * (2 * (A + m) + 1) * (m + 1)) +
            (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤ R * m ^ 3
      calc
        2 * ((A + m) * (2 * (A + m) + 1) * (m + 1)) +
              (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤
            2 * (2 * (A + 1) * (2 * A + 3) * m ^ 3) +
              4 * A * (4 * A + 1) * m ^ 3 :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hleft) hpair
        _ = R * m ^ 3 := by
          dsimp [R]
          ring
    have hnat : rawRankTestWorkAt m m k ≤ (1 + R) * m ^ degree := by
      dsimp [degree]
      calc
        rawRankTestWorkAt m m k ≤ R * m ^ 3 := hrank
        _ ≤ (1 + R) * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawRankTestWorkAt m m k : ℝ) ≤ ((1 + R : ℕ) : ℝ) * (m : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawRankTestWorkAt, A, R, degree, Real.rpow_natCast] using hcast

theorem rawOneToOneRankTestOfCard_eq_raw {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (leftSourceBits : Fin m → Bool) (hleft : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (hright : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) :
    rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits =
      rawOneToOneRankTest T hcard leftSourceBits hleft leftBits
        rightSourceBits hright rightBits := by
  unfold rawOneToOneRankTestOfCard rawOneToOneRankTest
  rw [dite_eq_left leftSupport, dite_eq_left rightSupport]
  rw [rawBlockSpanGeneratorRowsOfCard_eq_semantic T hcard leftSourceBits hleft
      leftSupport leftBits rightSourceBits,
    rawBlockSpanGeneratorRowsOfCard_eq_semantic T hcard rightSourceBits hright
      rightSupport rightBits leftSourceBits,
    rawLocalSpanPairGeneratorRowsOfCard_eq_semantic T hcard leftSourceBits hleft
      leftSupport leftBits rightSourceBits hright rightSupport rightBits]

theorem rawTwoToTwoRankTestOfCard_eq_raw {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (leftSourceBits : Fin m → Bool) (hleft : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (leftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (hright : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k)
    (rightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (rightBits : LocalSubspaceBitString k) :
    rawTwoToTwoRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits =
      rawTwoToTwoRankTest T hcard leftSourceBits hleft leftBits
        rightSourceBits hright rightBits := by
  unfold rawTwoToTwoRankTestOfCard rawTwoToTwoRankTest
  rw [dite_eq_left leftSupport, dite_eq_left rightSupport]
  rw [rawBlockSpanGeneratorRowsOfCard_eq_semantic T hcard leftSourceBits hleft
      leftSupport leftBits rightSourceBits,
    rawBlockSpanGeneratorRowsOfCard_eq_semantic T hcard rightSourceBits hright
      rightSupport rightBits leftSourceBits,
    rawLocalSpanPairGeneratorRowsOfCard_eq_semantic T hcard leftSourceBits hleft
      leftSupport leftBits rightSourceBits hright rightSupport rightBits]

/-- For decoded vertices `x` and `y`, the raw 1-to-1 test holds iff the block spans satisfy the
paper's 1-to-1 condition `blockOneToOne` (the three-span dimension test). -/
theorem rawOneToOneRankTestOfCard_iff_blockOneToOne
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits : Fin m → Bool)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (rightBits : LocalSubspaceBitString k)
    {x y : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k}
    (hleftDecode :
      localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        ell k (leftSourceBits, leftBits) = some x)
    (hrightDecode :
      localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        ell k (rightSourceBits, rightBits) = some y) :
    rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true ↔
      blockOneToOne x.2 y.2 := by
  have hleft : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
  have hright : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
  have hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard leftSourceBits hleftHeader
  have hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard rightSourceBits hrightHeader
  have hrank := rawOneToOneRankTestOfCard_eq_raw T hcard leftSourceBits hleft
    hleftSupport leftBits rightSourceBits hright hrightSupport rightBits
  rw [hrank]
  rw [rawOneToOneRankTest_iff T hcard hthin hdegree leftSourceBits hleft leftBits
    rightSourceBits hright rightBits]
  dsimp only [ExecutableSourceEncoding.Raw.sourceTableToBundled] at *
  let leftU : Finset
      (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m) :=
    bitsFinset leftSourceBits
  let rightU : Finset
      (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m) :=
    bitsFinset rightSourceBits
  have hleft' : leftU ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleft
  have hright' : rightU ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hright
  have hleftFields := localCharacteristicGlobalBlockVertexDecode?_some_fields
    T hcard hthin hdegree leftSourceBits leftBits hleft' hleftDecode
  have hrightFields := localCharacteristicGlobalBlockVertexDecode?_some_fields
    T hcard hthin hdegree rightSourceBits rightBits hright' hrightDecode
  have hleftFieldsU : x.1.1 = leftU := by
    change x.1.1 = bitsFinset leftSourceBits
    exact hleftFields.1
  have hrightFieldsU : y.1.1 = rightU := by
    change y.1.1 = bitsFinset rightSourceBits
    exact hrightFields.1
  have hleftRank :
      generatorSpanRank (blockSpanGenerators
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hleft' leftBits
        rightU) =
        Module.finrank F2
          (x.2.1 ⊔
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              rightU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
    rw [blockSpanGeneratorRank_eq_finrank_sup_eqSpace]
    have hsup :
        x.2.1 ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              rightU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hleft' leftBits ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              rightU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        hleftFields.2 rfl
    exact congrArg (fun S : Submodule F2
        (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
      Module.finrank F2 S) hsup.symm
  have hrightRank :
      generatorSpanRank (blockSpanGenerators
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hright' rightBits
        leftU) =
        Module.finrank F2
          (y.2.1 ⊔
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              leftU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
    rw [blockSpanGeneratorRank_eq_finrank_sup_eqSpace]
    have hsup :
        y.2.1 ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              leftU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              leftU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        hrightFields.2 rfl
    exact congrArg (fun S : Submodule F2
        (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
      Module.finrank F2 S) hsup.symm
  have hpairRank :
      generatorSpanRank (localSpanPairGenerators
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hleft' leftBits hright' rightBits) =
        Module.finrank F2
          (x.2.1 ⊔ y.2.1 : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
    rw [localSpanPairGeneratorRank_eq_finrank_sup]
    have hsupLeft :
        x.2.1 ⊔
            localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hleft' leftBits ⊔
            localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        hleftFields.2 rfl
    have hsupRight :
        x.2.1 ⊔ y.2.1 =
          x.2.1 ⊔
            localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        rfl hrightFields.2
    exact (congrArg (fun S : Submodule F2
        (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
      Module.finrank F2 S) hsupLeft.symm).trans
      ((congrArg (fun S : Submodule F2
          (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
        Module.finrank F2 S) hsupRight).symm)
  have hsemantic :
      (generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hleft' leftBits rightU) =
          generatorSpanRank (blockSpanGenerators
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hright' rightBits leftU) ∧
        generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hleft' leftBits rightU) =
          generatorSpanRank (localSpanPairGenerators
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hleft' leftBits hright' rightBits)) ↔
        blockOneToOne x.2 y.2 := by
    rw [hleftRank, hrightRank, hpairRank]
    rw [← hrightFieldsU, ← hleftFieldsU]
    simp [blockOneToOne]
  convert hsemantic using 1
  · constructor
    · intro h
      exact h
    · intro h
      exact h
  · exact Iff.rfl

/-- For decoded vertices `x` and `y`, the raw 2-to-2 test holds iff the block spans satisfy the
paper's 2-to-2 condition `blockTwoToTwo` (the rank-plus-one span test). -/
theorem rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (leftSourceBits : Fin m → Bool)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (rightBits : LocalSubspaceBitString k)
    {x y : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k}
    (hleftDecode :
      localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        ell k (leftSourceBits, leftBits) = some x)
    (hrightDecode :
      localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        ell k (rightSourceBits, rightBits) = some y) :
    rawTwoToTwoRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true ↔
      blockTwoToTwo x.2 y.2 := by
  have hleft : bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
  have hright : bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
  have hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard leftSourceBits hleftHeader
  have hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard rightSourceBits hrightHeader
  have hrank := rawTwoToTwoRankTestOfCard_eq_raw T hcard leftSourceBits hleft
    hleftSupport leftBits rightSourceBits hright hrightSupport rightBits
  rw [hrank]
  rw [rawTwoToTwoRankTest_iff T hcard hthin hdegree leftSourceBits hleft leftBits
    rightSourceBits hright rightBits]
  dsimp only [ExecutableSourceEncoding.Raw.sourceTableToBundled] at *
  let leftU : Finset
      (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m) :=
    bitsFinset leftSourceBits
  let rightU : Finset
      (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m) :=
    bitsFinset rightSourceBits
  have hleft' : leftU ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset leftSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k
    change bitsFinset leftSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hleft
  have hright' : rightU ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset rightSourceBits ∈
      legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k
    change bitsFinset rightSourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hright
  have hleftFields := localCharacteristicGlobalBlockVertexDecode?_some_fields
    T hcard hthin hdegree leftSourceBits leftBits hleft' hleftDecode
  have hrightFields := localCharacteristicGlobalBlockVertexDecode?_some_fields
    T hcard hthin hdegree rightSourceBits rightBits hright' hrightDecode
  have hleftFieldsU : x.1.1 = leftU := by
    change x.1.1 = bitsFinset leftSourceBits
    exact hleftFields.1
  have hrightFieldsU : y.1.1 = rightU := by
    change y.1.1 = bitsFinset rightSourceBits
    exact hrightFields.1
  have hleftRank :
      generatorSpanRank (blockSpanGenerators
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hleft' leftBits rightU) =
        Module.finrank F2
          (x.2.1 ⊔
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              rightU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
    rw [blockSpanGeneratorRank_eq_finrank_sup_eqSpace]
    have hsup :
        x.2.1 ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              rightU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hleft' leftBits ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              rightU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        hleftFields.2 rfl
    exact congrArg (fun S : Submodule F2
        (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
      Module.finrank F2 S) hsup.symm
  have hrightRank :
      generatorSpanRank (blockSpanGenerators
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hright' rightBits leftU) =
        Module.finrank F2
          (y.2.1 ⊔
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              leftU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
    rw [blockSpanGeneratorRank_eq_finrank_sup_eqSpace]
    have hsup :
        y.2.1 ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              leftU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits ⊔
            ((ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst.eqSpace
              leftU : Submodule F2
                (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        hrightFields.2 rfl
    exact congrArg (fun S : Submodule F2
        (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
      Module.finrank F2 S) hsup.symm
  have hpairRank :
      generatorSpanRank (localSpanPairGenerators
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        hleft' leftBits hright' rightBits) =
        Module.finrank F2
          (x.2.1 ⊔ y.2.1 : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2)) := by
    rw [localSpanPairGeneratorRank_eq_finrank_sup]
    have hsupLeft :
        x.2.1 ⊔
            localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits =
          localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hleft' leftBits ⊔
            localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        hleftFields.2 rfl
    have hsupRight :
        x.2.1 ⊔ y.2.1 =
          x.2.1 ⊔
            localSubspaceDecodeToAmbient
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              hright' rightBits := by
      exact congrArg₂
        (fun A B : Submodule F2
            (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) => A ⊔ B)
        rfl hrightFields.2
    exact (congrArg (fun S : Submodule F2
        (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
      Module.finrank F2 S) hsupLeft.symm).trans
      ((congrArg (fun S : Submodule F2
          (Fin (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).n → F2) =>
        Module.finrank F2 S) hsupRight).symm)
  have hsemantic :
      (generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hleft' leftBits rightU) =
          generatorSpanRank (blockSpanGenerators
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hright' rightBits leftU) ∧
        generatorSpanRank (blockSpanGenerators
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hleft' leftBits rightU) + 1 =
          generatorSpanRank (localSpanPairGenerators
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            hleft' leftBits hright' rightBits)) ↔
        blockTwoToTwo x.2 y.2 := by
    rw [hleftRank, hrightRank, hpairRank]
    rw [← hrightFieldsU, ← hleftFieldsU]
    simp [blockTwoToTwo]
  convert hsemantic using 1
  · constructor
    · intro h
      exact h
    · intro h
      exact h
  · exact Iff.rfl

/-! ## Ordered raw candidate streams -/

/-- Decode an ordered tuple code in `Fin (n ^ m)` into its base-`n` digits, using only
natural-number arithmetic.  The standard `Fin.decodeFun` proves the positivity of the radix with
`grind`; this version handles the impossible zero-radix cases explicitly, so the decoder has no
choice dependency. -/
def rawTupleDecodeDirect {n m : ℕ} (x : Fin (n ^ m)) : Fin m → Fin n :=
  fun j => by
    by_cases hn : n = 0
    · subst n
      cases m with
      | zero => exact Fin.elim0 j
      | succ m => exact Fin.elim0 x
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      exact ⟨(x.val / n ^ j.val) % n, Nat.mod_lt _ hnpos⟩

theorem rawTupleDecodeDirect_encodeFun {n m : ℕ} (x : Fin m → Fin n) :
    rawTupleDecodeDirect (Fin.encodeFun x) = x := by
  funext j
  by_cases hn : n = 0
  · subst n
    cases m with
    | zero => exact Fin.elim0 j
    | succ m => exact Fin.elim0 (x 0)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    induction m with
    | zero => exact Fin.elim0 j
    | succ m ih =>
      rcases j with ⟨j, hj⟩
      cases j with
      | zero =>
        apply Fin.ext
        simp [rawTupleDecodeDirect, Fin.encodeFun, hn, Nat.mod_eq_of_lt]
      | succ j =>
        have hj' : j < m := by omega
        have htail : ∀ i : Fin m,
            rawTupleDecodeDirect (Fin.encodeFun (fun i : Fin m => x i.succ)) i = x i.succ :=
          ih (fun i : Fin m => x i.succ)
        apply Fin.ext
        simp only [rawTupleDecodeDirect, dite_eq_right hn]
        change ((Fin.encodeFun x).val / n ^ (j + 1)) % n = (x ⟨j + 1, hj⟩).val
        simp only [Fin.encodeFun]
        rw [Nat.pow_succ, Nat.mul_comm (n ^ j) n, ← Nat.div_div_eq_div_mul]
        have hdiv :
            (n * (Fin.encodeFun (fun i : Fin m => x i.succ)).val + (x 0).val) / n =
              (Fin.encodeFun (fun i : Fin m => x i.succ)).val := by
          rw [Nat.mul_add_div hnpos]
          simp [Nat.div_eq_of_lt (x 0).isLt]
        rw [hdiv]
        simpa [rawTupleDecodeDirect, hn] using
          congrArg Fin.val (htail ⟨j, hj'⟩)

/-- The characteristic header of an ordered tuple, computed by a finite Boolean scan. -/
def rawHeaderBitsOfTupleDirect {m k : ℕ} (equations : Fin k → Fin m) : Fin m → Bool :=
  fun e => (ExecutableSourceEncoding.Raw.finList k).any (fun i => equations i == e)

theorem rawHeaderBitsOfTupleDirect_eq_finsetBits {m k : ℕ}
    (equations : Fin k → Fin m) :
    rawHeaderBitsOfTupleDirect equations =
      finsetBits (Finset.univ.image equations) := by
  funext e
  simp only [rawHeaderBitsOfTupleDirect, SourceEncoding.finsetBits,
    Finset.mem_image, Finset.mem_univ, true_and]
  by_cases h : ∃ a, equations a = e
  · rw [show decide (∃ a, equations a = e) = true by simp [h]]
    apply List.any_eq_true.mpr
    rcases h with ⟨a, ha⟩
    refine ⟨a, ExecutableSourceEncoding.Raw.finList_mem k a, ?_⟩
    simp [ha]
  · rw [show decide (∃ a, equations a = e) = false by simp [h]]
    apply List.any_eq_false.mpr
    intro i hi
    have hne : equations i ≠ e := by
      intro heq
      exact h ⟨i, heq⟩
    simp [hne]

/-- The characteristic header of an ordered tuple: the indicator of its image. The statements
below use this form; `rawHeaderBitsOfTupleDirect` computes the same function. -/
def rawHeaderBitsOfTuple {m k : ℕ} (equations : Fin k → Fin m) : Fin m → Bool :=
  finsetBits (Finset.univ.image equations)

/-- All legitimate equation headers, enumerated by ordered `k`-tuple codes.

The tuple code has range `Fin (m ^ k)`, matching the paper's enumeration of ordered equation
tuples.  The image may contain the same header once for each ordering of its selected equations;
the relation-table correctness theorems use its `toFinset`, while the list itself gives the
paper's polynomial bound on the work of the candidate scan. -/
def rawLegitimateHeaderCodes {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) (k : ℕ) :
    List (Fin m → Bool) :=
  ((ExecutableSourceEncoding.Raw.finList (m ^ k)).filter
    (fun i => rawLegitimateHeader? T k
      (rawHeaderBitsOfTuple (Fin.decodeFun i)))).map
      (fun i => rawHeaderBitsOfTuple (Fin.decodeFun i))

theorem rawLegitimateHeaderCodes_length_le {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    (rawLegitimateHeaderCodes T k).length ≤ m ^ k := by
  unfold rawLegitimateHeaderCodes
  simp only [List.length_map]
  calc
    ((ExecutableSourceEncoding.Raw.finList (m ^ k)).filter
        (fun i => rawLegitimateHeader? T k
          (rawHeaderBitsOfTuple (Fin.decodeFun i)))).length ≤
        (ExecutableSourceEncoding.Raw.finList (m ^ k)).length :=
      List.length_filter_le _ _
    _ = m ^ k := by
      rw [← List.toFinset_card_of_nodup
        (ExecutableSourceEncoding.Raw.finList_nodup (m ^ k)),
        ExecutableSourceEncoding.Raw.finList_toFinset]
      simp

theorem rawLegitimateHeaderCodes_toFinset {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3) :
    (rawLegitimateHeaderCodes T k).toFinset =
      (legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k).image finsetBits := by
  unfold rawLegitimateHeaderCodes
  rw [finList_filter_map_toFinset_eq_image]
  ext sourceBits
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hdecode⟩
    refine ⟨bitsFinset sourceBits, ?_, ?_⟩
    · apply (rawLegitimateHeader?_iff T hcard sourceBits).1
      rw [← hdecode]
      exact hi
    · funext e
      simp [finsetBits]
  · rintro ⟨U, hU, hcode⟩
    let hUcard : U.card = k := card_of_mem_legitTuples hU
    let e : Fin k → Fin m := fun i =>
      ((Finset.equivFinOfCardEq hUcard).symm i : Fin m)
    have he_image : Finset.univ.image e = U := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
        have hmem : ((Finset.equivFinOfCardEq hUcard).symm i : Fin m) ∈ U :=
          (Finset.equivFinOfCardEq hUcard).symm i |>.property
        simpa [e, hix] using hmem
      · intro hx
        let ux : U := ⟨x, hx⟩
        obtain ⟨i, hi⟩ := (Finset.equivFinOfCardEq hUcard).symm.surjective ux
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val hi
    refine ⟨Fin.encodeFun e, ?_, ?_⟩
    · have hheader : rawLegitimateHeader? T k (finsetBits U) = true :=
        (rawLegitimateHeader?_iff T hcard (finsetBits U)).2 (by simpa using hU)
      simpa [rawHeaderBitsOfTuple, e, Fin.decodeFun_encodeFun, he_image] using hheader
    · simpa [rawHeaderBitsOfTuple, e, he_image] using hcode

/-- All legitimate equation headers, enumerated through the choice-free tuple decoder
`rawTupleDecodeDirect`. -/
def rawLegitimateHeaderCodesDirect {n m : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) (k : ℕ) :
    List (Fin m → Bool) :=
  ((ExecutableSourceEncoding.Raw.finList (m ^ k)).filter
    (fun i => rawLegitimateHeader? T k
      (rawHeaderBitsOfTupleDirect (rawTupleDecodeDirect i)))).map
      (fun i => rawHeaderBitsOfTupleDirect (rawTupleDecodeDirect i))

theorem rawLegitimateHeaderCodesDirect_length_le {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    (rawLegitimateHeaderCodesDirect T k).length ≤ m ^ k := by
  unfold rawLegitimateHeaderCodesDirect
  simp only [List.length_map]
  calc
    ((ExecutableSourceEncoding.Raw.finList (m ^ k)).filter
        (fun i => rawLegitimateHeader? T k
          (rawHeaderBitsOfTupleDirect (rawTupleDecodeDirect i)))).length ≤
        (ExecutableSourceEncoding.Raw.finList (m ^ k)).length :=
      List.length_filter_le _ _
    _ = m ^ k := by
      rw [← List.toFinset_card_of_nodup
        (ExecutableSourceEncoding.Raw.finList_nodup (m ^ k)),
        ExecutableSourceEncoding.Raw.finList_toFinset]
      simp

theorem rawLegitimateHeaderCodesDirect_toFinset {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3) :
    (rawLegitimateHeaderCodesDirect T k).toFinset =
      (legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k).image finsetBits := by
  unfold rawLegitimateHeaderCodesDirect
  rw [finList_filter_map_toFinset_eq_image]
  ext sourceBits
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hdecode⟩
    refine ⟨bitsFinset sourceBits, ?_, ?_⟩
    · apply (rawLegitimateHeader?_iff T hcard sourceBits).1
      rw [← hdecode]
      exact hi
    · funext e
      by_cases he : sourceBits e = true <;>
        simp [SourceEncoding.finsetBits, bitsFinset, he]
  · rintro ⟨U, hU, hcode⟩
    let hUcard : U.card = k := card_of_mem_legitTuples hU
    let e : Fin k → Fin m := fun i =>
      ((Finset.equivFinOfCardEq hUcard).symm i : Fin m)
    have he_image : Finset.univ.image e = U := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
        have hmem : ((Finset.equivFinOfCardEq hUcard).symm i : Fin m) ∈ U :=
          (Finset.equivFinOfCardEq hUcard).symm i |>.property
        simpa [e, hix] using hmem
      · intro hx
        let ux : U := ⟨x, hx⟩
        obtain ⟨i, hi⟩ := (Finset.equivFinOfCardEq hUcard).symm.surjective ux
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val hi
    let code : Fin (m ^ k) := Fin.encodeFun e
    have hdecode : rawHeaderBitsOfTupleDirect (rawTupleDecodeDirect code) =
        finsetBits U := by
      rw [rawTupleDecodeDirect_encodeFun]
      rw [rawHeaderBitsOfTupleDirect_eq_finsetBits]
      simp [he_image]
    refine ⟨code, ?_, hdecode.trans hcode⟩
    apply (rawLegitimateHeader?_iff T hcard _).2
    rw [hdecode, bitsFinset_finsetBits]
    exact hU

/-- All local characteristic tables, enumerated by their explicit binary code. -/
def rawLocalCharacteristicTableCodes (k : ℕ) :
    List (LocalSubspaceBitString k) :=
  (ExecutableSourceEncoding.Raw.finList (2 ^ (2 ^ (3 * k)))).map
    (boolVectorDecode (2 ^ (3 * k)))

theorem rawLocalCharacteristicTableCodes_toFinset (k : ℕ) :
    (rawLocalCharacteristicTableCodes k).toFinset =
      (Finset.univ : Finset (LocalSubspaceBitString k)) := by
  ext localBits
  simp only [rawLocalCharacteristicTableCodes, List.mem_toFinset, List.mem_map,
    Finset.mem_univ, iff_true]
  exact ⟨boolVectorEncode (2 ^ (3 * k)) localBits,
    ExecutableSourceEncoding.Raw.finList_mem _ _, boolVectorDecode_encode _ _⟩

/-- All local characteristic tables, enumerated with the choice-free Boolean decoder
`rawLocalBoolVectorDecode`. -/
def rawLocalCharacteristicTableCodesDirect (k : ℕ) :
    List (LocalSubspaceBitString k) :=
  (ExecutableSourceEncoding.Raw.finList (2 ^ (2 ^ (3 * k)))).map
    (rawLocalBoolVectorDecode (2 ^ (3 * k)))

theorem rawLocalCharacteristicTableCodesDirect_eq_raw (k : ℕ) :
    rawLocalCharacteristicTableCodesDirect k = rawLocalCharacteristicTableCodes k := by
  unfold rawLocalCharacteristicTableCodesDirect rawLocalCharacteristicTableCodes
  have hmap :
      rawLocalBoolVectorDecode (2 ^ (3 * k)) =
        boolVectorDecode (2 ^ (3 * k)) := by
    funext i
    exact rawLocalBoolVectorDecode_eq_boolVectorDecode _ _
  rw [hmap]

theorem rawLocalCharacteristicTableCodesDirect_length_eq (k : ℕ) :
    (rawLocalCharacteristicTableCodesDirect k).length = 2 ^ (2 ^ (3 * k)) := by
  unfold rawLocalCharacteristicTableCodesDirect
  rw [List.length_map,
    ← List.toFinset_card_of_nodup
      (ExecutableSourceEncoding.Raw.finList_nodup (2 ^ (2 ^ (3 * k)))),
    ExecutableSourceEncoding.Raw.finList_toFinset]
  simp

/-- A raw candidate code: an equation header (the indicator of the selected equations) paired
with a local characteristic table. -/
abbrev RawCandidateCode (m k : ℕ) :=
  (Fin m → Bool) × LocalSubspaceBitString k

/-- The canonical code of a raw candidate: the header after the finite-set round trip
`finsetBits ∘ bitsFinset`, and the characteristic table of the row span of the local table,
computed by the executable row reducer. It is stated at the bundled source-table type used by
the semantic encoder. -/

def rawCandidateCanonicalCode
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k) :
    LocalCharacteristicGlobalBlockVertexCode
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) k :=
  (finsetBits (bitsFinset sourceBits),
    rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k localBits))

/-- The raw candidate stream: each legitimate header paired with each local table that passes
`rawLocalBlockSpanValidDirect?`. The ordered-pair evaluator scans this list. -/
def rawCandidateCodes {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    List (RawCandidateCode m k) :=
    (rawLegitimateHeaderCodesDirect T k).flatMap (fun sourceBits =>
    ((rawLocalCharacteristicTableCodesDirect k).filter
      (rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits)).map
      (fun localBits => (sourceBits, localBits)))

theorem rawCandidateCodes_length_le {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    (rawCandidateCodes (ell := ell) (k := k) T).length ≤
      m ^ k * 2 ^ (2 ^ (3 * k)) := by
  classical
  let localCandidates : (Fin m → Bool) → List (RawCandidateCode m k) :=
    fun sourceBits =>
      ((rawLocalCharacteristicTableCodesDirect k).filter
        (rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits)).map
        (fun localBits => (sourceBits, localBits))
  have hlocal : ∀ sourceBits : Fin m → Bool,
      (localCandidates sourceBits).length ≤ 2 ^ (2 ^ (3 * k)) := by
    intro sourceBits
    dsimp [localCandidates]
    simp only [List.length_map]
    calc
      ((rawLocalCharacteristicTableCodesDirect k).filter
          (rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits)).length ≤
          (rawLocalCharacteristicTableCodesDirect k).length :=
        List.length_filter_le _ _
    _ = 2 ^ (2 ^ (3 * k)) := by
        exact rawLocalCharacteristicTableCodesDirect_length_eq k
  have hflat : ∀ headers : List (Fin m → Bool),
      (headers.flatMap localCandidates).length ≤
        headers.length * 2 ^ (2 ^ (3 * k)) := by
    intro headers
    induction headers with
    | nil => simp
    | cons sourceBits headers ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        calc
          (localCandidates sourceBits).length +
              (headers.flatMap localCandidates).length ≤
              2 ^ (2 ^ (3 * k)) + headers.length * 2 ^ (2 ^ (3 * k)) :=
            Nat.add_le_add (hlocal sourceBits) ih
          _ = (headers.length + 1) * 2 ^ (2 ^ (3 * k)) := by ring
  change ((rawLegitimateHeaderCodesDirect T k).flatMap localCandidates).length ≤ _
  calc
    ((rawLegitimateHeaderCodesDirect T k).flatMap localCandidates).length ≤
        (rawLegitimateHeaderCodesDirect T k).length * 2 ^ (2 ^ (3 * k)) :=
      hflat (rawLegitimateHeaderCodesDirect T k)
    _ ≤ m ^ k * 2 ^ (2 ^ (3 * k)) :=
      Nat.mul_le_mul_right _ (rawLegitimateHeaderCodesDirect_length_le T)

theorem mem_rawCandidateCodes_iff {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (candidate : RawCandidateCode m k) :
    candidate ∈ rawCandidateCodes (ell := ell) (k := k) T ↔
      rawLegitimateHeader? T k candidate.1 = true ∧
        rawLocalBlockSpanValid? (ell := ell) T candidate.1 candidate.2 = true := by
  classical
  rcases candidate with ⟨sourceBits, localBits⟩
  constructor
  · intro hmem
    simp only [rawCandidateCodes, List.mem_flatMap] at hmem
    rcases hmem with ⟨sourceBits', hsource, hlocal⟩
    simp only [List.mem_map] at hlocal
    rcases hlocal with ⟨a, ha, hpair⟩
    have hsource' : sourceBits' = sourceBits := by
      exact congrArg Prod.fst hpair
    subst sourceBits'
    have hheader : rawLegitimateHeader? T k sourceBits = true := by
      have hsourceFinset : sourceBits ∈
          (rawLegitimateHeaderCodesDirect T k).toFinset :=
        List.mem_toFinset.mpr hsource
      rw [rawLegitimateHeaderCodesDirect_toFinset T hcard] at hsourceFinset
      rcases Finset.mem_image.mp hsourceFinset with ⟨U, hU, hbits⟩
      apply (rawLegitimateHeader?_iff T hcard sourceBits).2
      rw [← hbits]
      simpa using hU
    have hlocal' : localBits ∈
        (rawLocalCharacteristicTableCodesDirect k).filter
          (rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits) := by
      have hlocalEq : a = localBits := congrArg Prod.snd hpair
      simpa [hlocalEq] using ha
    have hvalidDirect := (List.mem_filter.mp hlocal').2
    have hsupport := rawLocalSupport_card_of_rawLegitimateHeader T hcard sourceBits hheader
    rw [rawLocalBlockSpanValidDirect?_eq_raw T sourceBits hsupport localBits] at hvalidDirect
    exact ⟨hheader, hvalidDirect⟩
  · rintro ⟨hheader, hvalid⟩
    apply List.mem_flatMap.mpr
    refine ⟨sourceBits, ?_, ?_⟩
    · rw [← List.mem_toFinset, rawLegitimateHeaderCodesDirect_toFinset T hcard]
      refine Finset.mem_image.mpr ⟨bitsFinset sourceBits, ?_, ?_⟩
      · exact (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
      · funext e
        simp [finsetBits, bitsFinset]
    · apply List.mem_map.mpr
      refine ⟨localBits, ?_, rfl⟩
      apply List.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · rw [rawLocalCharacteristicTableCodesDirect_eq_raw]
        rw [← List.mem_toFinset, rawLocalCharacteristicTableCodes_toFinset]
        exact Finset.mem_univ _
      · have hsupport := rawLocalSupport_card_of_rawLegitimateHeader T hcard sourceBits hheader
        rw [rawLocalBlockSpanValidDirect?_eq_raw T sourceBits hsupport localBits]
        exact hvalid

theorem mem_rawCandidateCodes_of_vertex {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) :
    (finsetBits x.1.1, localSubspaceEncodeOfBlockSpan
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      x.1.2 x.2.1) ∈ rawCandidateCodes (ell := ell) (k := k) T := by
  classical
  let hU : bitsFinset (finsetBits x.1.1) ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k := by
    rw [bitsFinset_finsetBits]
    exact x.1.2
  let hheader : rawLegitimateHeader? T k (finsetBits x.1.1) = true :=
    (rawLegitimateHeader?_iff T hcard (finsetBits x.1.1)).2 hU
  apply (mem_rawCandidateCodes_iff T hcard _).2
  constructor
  · exact hheader
  · apply (rawLocalBlockSpanValid?_iff_localCharacteristicDecode_ne_none
      T hcard hthin hdegree (finsetBits x.1.1)
      hheader
      (localSubspaceEncodeOfBlockSpan
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        x.1.2 x.2.1)).2
    intro hnone
    have hdecode := localCharacteristicGlobalBlockVertexDecode?_encode
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x
    change localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x) = none at hnone
    have hbad : (some x : Option (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k)) = none :=
      hdecode.symm.trans hnone
    cases hbad

/-! ## Raw candidate decoding -/

/-- The global block vertex represented by a raw candidate that passed both Boolean tests.

Its subspace is the span represented by the accepted local table; its rank and side conditions
come from the equivalence between the Boolean span test and the block-span conditions. -/
noncomputable def rawCandidateVertexOfValid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true) :
    GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  change GlobalBlockVertex I.inst ell k
  let hUraw : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
  let hU : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hUraw
  let hcardU : (bitsFinset sourceBits).card = k :=
    card_of_mem_legitTuples hU
  let hsupport : (rawLocalSupport T sourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard sourceBits hheader
  let W : Submodule F2 (Fin I.n → F2) :=
    localSubspaceDecodeToAmbient I hU localBits
  let hconditions :=
    (rawLocalBlockSpanValid?_iff_blockConditions T hcard hthin hdegree
      sourceBits hUraw hsupport localBits).1 hvalid
  let hWle : W ≤ I.inst.varSpace (bitsFinset sourceBits) := by
    rw [I.inst.varSpace_eq_coordSpace]
    exact localSubspaceDecodeToAmbient_le_coordSpace I hU localBits
  let hWrank : Module.finrank F2 W = ell + (bitsFinset sourceBits).card := by
    rw [hcardU]
    exact hconditions.1
  exact ⟨⟨bitsFinset sourceBits, hU⟩,
    ⟨W, (aVertex_span_exists_iff I hU W).2
      ⟨hconditions.2, hWle, hWrank⟩⟩⟩

theorem rawCandidateCanonicalCode_eq_localCharacteristicGlobalBlockVertexEncode
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true) :
    rawCandidateCanonicalCode T hcard hthin hdegree sourceBits localBits =
      localCharacteristicGlobalBlockVertexEncode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
          hheader hvalid) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let hUraw : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
  let hU : bitsFinset sourceBits ∈ legitTuples I.inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hUraw
  have hxU :
      (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
        hheader hvalid).1.1 = bitsFinset sourceBits := by
    simp [rawCandidateVertexOfValid]
    rfl
  have hxW :
      (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
        hheader hvalid).2.1 =
        localSubspaceDecodeToAmbient I hU localBits := by
    simp [rawCandidateVertexOfValid, I]
  have hcanonical :=
    localCharacteristicGlobalBlockVertexEncode_eq_rowSpanClosure I
      (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
        hheader hvalid)
      localBits hxW
  calc
    rawCandidateCanonicalCode T hcard hthin hdegree sourceBits localBits =
        (finsetBits
          (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
            hheader hvalid).1.1,
          rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k localBits)) := by
      apply Prod.ext
      · funext i
        simp [rawCandidateCanonicalCode, rawCandidateVertexOfValid, finsetBits,
          bitsFinset]
      · rfl
    _ = localCharacteristicGlobalBlockVertexEncode I
        (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
          hheader hvalid) := hcanonical

/-- Decode one accepted raw candidate directly into its supported global block vertex.

The two Boolean tests are the runtime decisions; rejected headers or local tables produce
`none`. -/
noncomputable def rawCandidateVertexFromScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k) :
    Option (GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  change Option (GlobalBlockVertex I.inst ell k)
  exact if hheader : rawLegitimateHeader? T k sourceBits = true then
    if hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true then
      some (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
        hheader hvalid)
    else none
  else none

theorem rawCandidateVertexOfValid_decode
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (sourceBits : Fin m → Bool) (localBits : LocalSubspaceBitString k)
    (hheader : rawLegitimateHeader? T k sourceBits = true)
    (hvalid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true) :
    localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        ell k (sourceBits, localBits) =
      some (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
        hheader hvalid) := by
  classical
  let hUraw : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hheader
  let hU : bitsFinset sourceBits ∈ legitTuples
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k := by
    change bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k
    exact hUraw
  have hne :=
    (rawLocalBlockSpanValid?_iff_localCharacteristicDecode_ne_none
      T hcard hthin hdegree sourceBits hheader localBits).1 hvalid
  cases hdecode : localCharacteristicGlobalBlockVertexDecode?
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      ell k (sourceBits, localBits) with
  | none => exact (hne hdecode).elim
  | some x =>
      have hfields := localCharacteristicGlobalBlockVertexDecode?_some_fields
        T hcard hthin hdegree sourceBits localBits hU hdecode
      congr 1
      rcases x with ⟨⟨Ux, hUx⟩, ⟨Wx, hWx⟩⟩
      have hUeq : Ux = bitsFinset sourceBits := hfields.1
      have hWeq : Wx = localSubspaceDecodeToAmbient
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          hU localBits := hfields.2
      cases hUeq
      cases hWeq
      rfl

/-! ## Normalized explicit vertex catalogue

The raw candidate stream lists generating presentations, so the same span can appear under
several local tables.  The catalogue closes every local table under row span
(`rawCandidateCanonicalCode`) and removes the duplicate canonical codes.  The resulting finite
set is the image `localCharacteristicGlobalBlockVertexCodeImage`, so the catalogue has exactly
one entry per global block vertex.
-/

/-- The canonical codes of all raw candidates, in stream order and with repetitions. -/
def rawCandidateCanonicalCodeList
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    List (LocalCharacteristicGlobalBlockVertexCode
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) k) :=
  (rawCandidateCodes (ell := ell) (k := k) T).map
    (fun candidate => rawCandidateCanonicalCode T hcard hthin hdegree
      candidate.1 candidate.2)

/-- The explicit vertex catalogue: `rawCandidateCanonicalCodeList` with duplicates removed. -/
def rawCandidateCanonicalCodeCatalogue
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    List (LocalCharacteristicGlobalBlockVertexCode
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) k) :=
  (rawCandidateCanonicalCodeList (ell := ell) (k := k) T hcard hthin hdegree).dedup

theorem rawCandidateCanonicalCodeCatalogue_toFinset
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T hcard hthin hdegree).toFinset =
      localCharacteristicGlobalBlockVertexCodeImage
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k := by
  rw [rawCandidateCanonicalCodeCatalogue, List.toFinset_dedup]
  unfold rawCandidateCanonicalCodeList
  ext code
  constructor
  · intro hcode
    rcases List.mem_map.mp (List.mem_toFinset.mp hcode) with
      ⟨candidate, hcandidate, hcanon⟩
    have hmem : candidate ∈ rawCandidateCodes (ell := ell) (k := k) T := hcandidate
    obtain ⟨hheader, hvalid⟩ :=
      (mem_rawCandidateCodes_iff T hcard candidate).1 hmem
    have hxmem := localCharacteristicGlobalBlockVertexEncode_mem_codeImage
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      (rawCandidateVertexOfValid T hcard hthin hdegree candidate.1 candidate.2
        hheader hvalid)
    rw [← hcanon,
      rawCandidateCanonicalCode_eq_localCharacteristicGlobalBlockVertexEncode
        T hcard hthin hdegree candidate.1 candidate.2 hheader hvalid]
    exact hxmem
  · intro hcode
    rcases Finset.mem_image.mp hcode with ⟨x, _, rfl⟩
    let candidate : RawCandidateCode m k :=
        (finsetBits x.1.1,
        localSubspaceEncodeOfBlockSpan
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          x.1.2 x.2.1)
    have hcandidate := mem_rawCandidateCodes_of_vertex T hcard hthin hdegree x
    have hprops :=
      (mem_rawCandidateCodes_iff (ell := ell) (k := k) T hcard candidate).1 hcandidate
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨candidate, hcandidate, ?_⟩)
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    have hW : x.2.1 = localSubspaceDecodeToAmbient I x.1.2 candidate.2 := by
      dsimp [candidate, I]
      exact (localSubspaceDecodeToAmbient_encodeOfBlockSpan I x.1.2 x.2.1
        (blockVertex_le_varSpace x.2)).symm
    calc
      rawCandidateCanonicalCode T hcard hthin hdegree candidate.1 candidate.2 =
          (finsetBits x.1.1,
            rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k candidate.2)) := by
        apply Prod.ext
        · funext i
          simp [rawCandidateCanonicalCode, candidate, finsetBits, bitsFinset]
          rfl
        · rfl
      _ = localCharacteristicGlobalBlockVertexEncode I x :=
        localCharacteristicGlobalBlockVertexEncode_eq_rowSpanClosure I x candidate.2 hW

theorem rawCandidateCanonicalCodeCatalogue_length_eq
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T hcard hthin hdegree).length =
      Fintype.card (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) := by
  calc
    (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T hcard hthin hdegree).length =
        (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T hcard hthin hdegree).toFinset.card := by
      symm
      exact List.toFinset_card_of_nodup (List.nodup_dedup _)
    _ = (localCharacteristicGlobalBlockVertexCodeImage
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).card := by
      rw [rawCandidateCanonicalCodeCatalogue_toFinset T hcard hthin hdegree]
    _ = Fintype.card (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) :=
      localCharacteristicGlobalBlockVertexCodeImage_card
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k

end ExecutableCandidateEnumeration
end UniqueGames.KMS
