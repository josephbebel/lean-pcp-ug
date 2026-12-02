import UniqueGames.KMS.Raw.SourceRuntime
import UniqueGames.KMS.Transitive.Relabeling

/-!
# Raw-coordinate conflict words for the Khot–Minzer–Safra reduction

This file defines the conflict table of the Biased Long Code (BLC) graph of the Khot–Minzer–Safra
2-to-2 reduction directly on raw source tables. For two raw candidates (an equation header and a
local characteristic table) the evaluator decides whether their constraint is the identity, a
1-to-1 map or a 2-to-2 pair of projections, builds the corresponding maps on raw color indices,
tests whether two clouds (subsets of colors) are compatible, and emits the fixed-width word of
the pair when they are not. These operations work on ordered raw color lists and never consult
the semantic labels of the reference evaluator.

The second half transports this raw table to the canonical encoding: the raw branch and cloud
decisions are kept, and the two cube labels are permuted by candidate-specific color
equivalences (`rawCandidateColorEquivOfValid`). The result agrees with the canonical relation
table `encodedLocalCharacteristicBLCRelationTableFromScan`
(`rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical_eq_scan`) and with the
direct evaluator on raw bit strings
(`rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_eq_direct`).
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open ExecutableCandidateEnumeration
open ExecutableColorEncoding
open ExecutableRowReduction
open ExecutableSourceEncoding
open OuterPoints
open SourceEncoding
open TransitiveColoring
open TransitiveGame

/-! ## Raw constraint and cloud scans -/

/-- A constraint on labels `Fin n` given by explicit maps: `inl σ` is the 1-to-1 constraint
`b = σ a`, and `inr (π₁, π₂)` is the 2-to-2 constraint `π₁ a = π₂ b` with projections onto
`Fin t`. -/
abbrev RawConstraintMaps (n t : ℕ) :=
  Sum (Fin n → Fin n) ((Fin n → Fin t) × (Fin n → Fin t))

/-- Boolean test that the label pair `(a, b)` satisfies the constraint `c`. -/
def rawConstraintMapsAccepts?
    {n t : ℕ} (c : RawConstraintMaps n t) (a b : Fin n) : Bool :=
  match c with
  | .inl σ => σ a == b
  | .inr (π₁, π₂) => π₁ a == π₂ b

/-- Boolean test that two clouds `A, B` (subsets of `Fin n`, given as Boolean cubes) are
compatible under `c`: some `a ∈ A` and `b ∈ B` satisfy the constraint. -/
def rawCloudCompatible?
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) : Bool :=
  (ExecutableSourceEncoding.Raw.finList n).any (fun a =>
    A a && (ExecutableSourceEncoding.Raw.finList n).any (fun b =>
      B b && rawConstraintMapsAccepts? c a b))

theorem rawConstraintMapsAccepts?_eq_true_iff
    {n t : ℕ} (c : RawConstraintMaps n t) (a b : Fin n) :
    rawConstraintMapsAccepts? c a b = true ↔
      match c with
      | .inl σ => σ a = b
      | .inr (π₁, π₂) => π₁ a = π₂ b := by
  cases c <;> simp [rawConstraintMapsAccepts?, beq_iff_eq]

theorem rawOneToOneAccepts_relabel_iff
    {n t : ℕ} (source target : Equiv.Perm (Fin n))
    (quotient : Equiv.Perm (Fin t)) (σ : Equiv.Perm (Fin n))
    (rawMap : Fin n → Fin n)
    (hmap : ∀ a, target (rawMap a) = σ (source a))
    (a b : Fin n) :
    rawConstraintMapsAccepts? (n := n) (t := t) (.inl rawMap) a b = true ↔
      accepts (relabelConstraint source.symm target.symm quotient.symm
        (.oneToOne σ)) a b := by
  rw [rawConstraintMapsAccepts?_eq_true_iff]
  change rawMap a = b ↔ target.symm (σ (source a)) = b
  rw [← hmap a]
  simp

theorem rawTwoToTwoAccepts_relabel_iff
    {n t : ℕ} (source target : Equiv.Perm (Fin n))
    (quotient : Equiv.Perm (Fin t)) (π₁ π₂ : Fin n → Fin t)
    (leftMap rightMap : Fin n → Fin t)
    (hleft : ∀ a, quotient (leftMap a) = π₁ (source a))
    (hright : ∀ b, quotient (rightMap b) = π₂ (target b))
    (a b : Fin n) :
    rawConstraintMapsAccepts? (n := n) (t := t) (.inr (leftMap, rightMap)) a b = true ↔
      accepts (relabelConstraint source.symm target.symm quotient.symm
        (.twoToTwo π₁ π₂)) a b := by
  rw [rawConstraintMapsAccepts?_eq_true_iff]
  change leftMap a = rightMap b ↔
    quotient.symm (π₁ (source a)) = quotient.symm (π₂ (target b))
  constructor
  · intro h
    have hsemantic : π₁ (source a) = π₂ (target b) := by
      rw [← hleft a, ← hright b]
      exact congrArg quotient h
    exact congrArg quotient.symm hsemantic
  · intro h
    have hsemantic : π₁ (source a) = π₂ (target b) := by
      exact quotient.symm.injective h
    apply quotient.injective
    rw [hleft a, hright b, hsemantic]

theorem optionMap_function_transport_of_some
    {n : ℕ} (table : Option (Fin n → Fin n))
    (source target : Equiv.Perm (Fin n)) (semantic : Fin n → Fin n)
    (hfixed : table.map (fun table i => target (table (source.symm i))) =
      some semantic) :
    ∃ rawMap, table = some rawMap ∧
      ∀ a, target (rawMap a) = semantic (source a) := by
  cases htable : table with
  | none =>
      simp [htable] at hfixed
  | some rawMap =>
      refine ⟨rawMap, rfl, ?_⟩
      rw [htable] at hfixed
      have hmap : (fun i => target (rawMap (source.symm i))) = semantic := by
        exact Option.some.inj hfixed
      intro a
      have hpoint := congrFun hmap (source a)
      simpa using hpoint

theorem optionPairMap_transport_of_some
    {n t : ℕ}
    (leftTable rightTable : Option (Fin n → Fin t))
    (source target : Equiv.Perm (Fin n))
    (semanticQuotient : Equiv.Perm (Fin t))
    (leftSemantic rightSemantic : Fin n → Fin t)
    (hfixed : (match leftTable, rightTable with
      | some leftMap, some rightMap =>
          some (fun i => semanticQuotient (leftMap (source.symm i)),
            fun j => semanticQuotient (rightMap (target.symm j)))
      | some _, none => none
      | none, some _ => none
      | none, none => none) = some (leftSemantic, rightSemantic)) :
    ∃ leftMap rightMap,
      leftTable = some leftMap ∧ rightTable = some rightMap ∧
        (∀ i, semanticQuotient (leftMap (source.symm i)) = leftSemantic i) ∧
        (∀ j, semanticQuotient (rightMap (target.symm j)) = rightSemantic j) := by
  cases hleft : leftTable with
  | none =>
      cases hright : rightTable with
      | none =>
          simp [hleft, hright] at hfixed
      | some rightMap =>
          simp [hleft, hright] at hfixed
  | some leftMap =>
      cases hright : rightTable with
      | none =>
          rw [hleft, hright] at hfixed
          cases hfixed
      | some rightMap =>
          rw [hleft, hright] at hfixed
          have hpair :
              (fun i => semanticQuotient (leftMap (source.symm i)),
                fun j => semanticQuotient (rightMap (target.symm j))) =
                (leftSemantic, rightSemantic) := by
            exact Option.some.inj hfixed
          refine ⟨leftMap, rightMap, rfl, rfl, ?_, ?_⟩
          · intro i
            exact congrFun (congrArg Prod.fst hpair) i
          · intro j
            exact congrFun (congrArg Prod.snd hpair) j

theorem rawCloudCompatible?_eq_true_iff
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    rawCloudCompatible? c A B = true ↔
      ∃ a, A a = true ∧ ∃ b, B b = true ∧
        rawConstraintMapsAccepts? c a b = true := by
  unfold rawCloudCompatible?
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨a, haList, ha, bs⟩
    rcases bs with ⟨b, hbList, hb, hab⟩
    exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨a, ExecutableSourceEncoding.Raw.finList_mem _ _, ?_⟩
    refine ⟨ha, b, ExecutableSourceEncoding.Raw.finList_mem _ _, hb, hab⟩

theorem rawCloudCompatible_relabel_iff
    {n t : ℕ} (source target : Equiv.Perm (Fin n)) (quotient : Equiv.Perm (Fin t))
    (c : Constraint n t) (raw : RawConstraintMaps n t)
    (hraw : ∀ a b,
      rawConstraintMapsAccepts? raw a b = true ↔
        accepts (relabelConstraint source target quotient c) a b)
    (A B : Boolean.BooleanCube n) :
    rawCloudCompatible? raw
        (permuteCube source A) (permuteCube target B) = true ↔
      TransitiveFamily.cloudCompatible c A B := by
  rw [rawCloudCompatible?_eq_true_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨source.symm a, ?_, target.symm b, ?_, ?_⟩
    · simpa [permuteCube] using ha
    · simpa [permuteCube] using hb
    · exact (accepts_relabelConstraint_iff source target quotient c a b).1
        ((hraw a b).1 hab)
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨source a, ?_, target b, ?_, ?_⟩
    · simpa [permuteCube] using ha
    · simpa [permuteCube] using hb
    · apply (hraw (source a) (target b)).2
      apply (accepts_relabelConstraint_iff source target quotient c
        (source a) (target b)).2
      simpa using hab

theorem rawCloudCompatible_relabel_of_rawCubes
    {n t : ℕ} (source target : Equiv.Perm (Fin n))
    (quotient : Equiv.Perm (Fin t)) (c : Constraint n t)
    (raw : RawConstraintMaps n t)
    (hraw : ∀ a b,
      rawConstraintMapsAccepts? raw a b = true ↔
        accepts (relabelConstraint source target quotient c) a b)
    (leftCube rightCube : Boolean.BooleanCube n) :
    rawCloudCompatible? raw leftCube rightCube = true ↔
      TransitiveFamily.cloudCompatible c
        (permuteCube source.symm leftCube) (permuteCube target.symm rightCube) := by
  have htransport := rawCloudCompatible_relabel_iff source target quotient c raw hraw
    (permuteCube source.symm leftCube) (permuteCube target.symm rightCube)
  simpa [permuteCube] using htransport

/-- Boolean equality of raw candidate codes, compared bit by bit. -/
def rawCandidatePairCodeEq?
    {m k : ℕ} (left right : RawCandidateCode m k) : Bool :=
  (ExecutableSourceEncoding.Raw.finList m).all (fun e => left.1 e == right.1 e) &&
    (ExecutableSourceEncoding.Raw.finList (2 ^ (3 * k))).all
      (fun i => left.2 i == right.2 i)

theorem rawCandidatePairCodeEq?_eq_true_iff
    {m k : ℕ} (left right : RawCandidateCode m k) :
    rawCandidatePairCodeEq? left right = true ↔ left = right := by
  rcases left with ⟨leftHeader, leftBits⟩
  rcases right with ⟨rightHeader, rightBits⟩
  simp only [rawCandidatePairCodeEq?, Bool.and_eq_true]
  constructor
  · intro h
    apply Prod.ext
    · funext e
      have hall := List.all_eq_true.mp h.1 e
        (ExecutableSourceEncoding.Raw.finList_mem m e)
      simpa using hall
    · funext i
      have hall := List.all_eq_true.mp h.2 i
        (ExecutableSourceEncoding.Raw.finList_mem (2 ^ (3 * k)) i)
      simpa using hall
  · intro h
    cases h
    simp

theorem globalBlockOneToOne_self
    (I : BundledThreeLin) {ell k : ℕ}
    {x : GlobalBlockVertex I.inst ell k} :
    blockOneToOne x.2 x.2 := by
  unfold blockOneToOne
  have hside : I.inst.eqSpace x.1.1 ≤ x.2.1 := by
    change (I.inst.sideCondition x.1.1).H ≤ x.2.1
    exact blockVertex_side_le x.2
  constructor
  · rfl
  · rw [sup_eq_left.2 hside, sup_idem]

theorem globalBlockOneToOnePermCanonical_self
    (I : BundledThreeLin) {ell k : ℕ}
    {x : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 x.2) :
    globalBlockOneToOnePermCanonical I.regular.thin hOne =
      (1 : Equiv.Perm (Fin (2 ^ ell))) := by
  apply Equiv.ext
  intro i
  unfold globalBlockOneToOnePermCanonical
  rw [globalBlockOneToOneColorEquivCanonical_eq_blockOneToOneColorEquiv]
  have hself :
      blockOneToOneColorEquiv I.regular.thin hOne
          ((globalBlockColorEquivFin x).symm i) =
        (globalBlockColorEquivFin x).symm i :=
    blockOneToOneColorEquiv_self I.regular.thin hOne _
  simp [Equiv.trans_apply, hself]

theorem globalBlockOneToOnePermCanonical_eq_one_of_eq
    (I : BundledThreeLin) {ell k : ℕ}
    {x y : GlobalBlockVertex I.inst ell k} (hxy : x = y)
    (hOne : blockOneToOne x.2 y.2) :
    globalBlockOneToOnePermCanonical I.regular.thin hOne =
      (1 : Equiv.Perm (Fin (2 ^ ell))) := by
  cases hxy
  exact globalBlockOneToOnePermCanonical_self I hOne

/-! ## Raw branch selection and projection tables -/

/-- The constraint maps between two raw candidates. Both headers must be legitimate and both
local tables valid; equal candidates get the identity map; otherwise, if the 1-to-1 rank test
passes, the map comes from the 1-to-1 color index table; otherwise, if the 2-to-2 rank test
passes, the two projections come from the common-side color index tables. Every other case,
including a failed support or color-count check, returns `none`. The color tables are indexed by
the support and count equalities, which this definition obtains by `dite`. -/
def rawCandidateConstraintMapsFromScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k) :
    Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) := by
  exact if hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true then
    if hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true then
      if hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true then
        if hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true then
          if hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate = true then
            some (.inl (fun i => i))
          else if hOneRaw :
              rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
                rightCandidate.1 rightCandidate.2 = true then
            if hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k then
              if hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k then
                if hleftCount :
                    (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
                      2 ^ ell then
                  if hrightCount :
                      (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
                        2 ^ ell then
                    match rawOneToOneColorIndexTable? T leftCandidate.1 rightCandidate.1
                        hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
                        hleftCount hrightCount with
                    | some map => some (.inl map)
                    | none => none
                  else none
                else none
              else none
            else none
          else if hTwoRaw :
              rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
                rightCandidate.1 rightCandidate.2 = true then
            if hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k then
              if hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k then
                if hleftCount :
                    (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
                      2 ^ ell then
                  if hrightCount :
                      (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
                        2 ^ ell then
                    if hcommonCount :
                        (rawTwoToTwoCommonSideColorCodes T leftCandidate.1 rightCandidate.1
                          hleftSupport hrightSupport leftCandidate.2 rightCandidate.2).length =
                            2 ^ (ell - 1) then
                      match rawTwoToTwoCommonSideColorIndexLeftTable? T leftCandidate.1 rightCandidate.1
                          hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
                          hleftCount hcommonCount,
                          rawTwoToTwoCommonSideColorIndexRightTable? T leftCandidate.1 rightCandidate.1
                            hleftSupport hrightSupport leftCandidate.2 rightCandidate.2
                            hrightCount hcommonCount with
                      | some leftMap, some rightMap => some (.inr (leftMap, rightMap))
                      | _, _ => none
                    else none
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

/-- The constraint maps of `rawCandidateConstraintMapsFromScan?`, computed with the same
ordered case analysis but with every support, span, rank and color lookup replaced by its
Boolean or list version, so that no proof enters the computation. The two agree
(`rawCandidateConstraintMapsFromDirectScan?_eq_of_card`). -/
def rawCandidateConstraintMapsFromDirectScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k) :
    Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) := by
  exact if hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true then
    if hleftValid :
        rawLocalBlockSpanValidDirect? (ell := ell) T leftCandidate.1 leftCandidate.2 = true then
      if hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true then
        if hrightValid :
            rawLocalBlockSpanValidDirect? (ell := ell) T rightCandidate.1 rightCandidate.2 = true then
          if hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate = true then
            some (.inl (fun i => i))
          else if hOneRaw :
              rawOneToOneRankTestDirect? T leftCandidate.1 leftCandidate.2
                rightCandidate.1 rightCandidate.2 = true then
            if hleftSupport :
                (rawLocalSupportList T leftCandidate.1).length = 3 * k then
              if hrightSupport :
                  (rawLocalSupportList T rightCandidate.1).length = 3 * k then
                if hleftCount :
                    (rawBlockSpanSideColorCodesDirect T leftCandidate.1 leftCandidate.2).length =
                      2 ^ ell then
                  if hrightCount :
                      (rawBlockSpanSideColorCodesDirect T rightCandidate.1 rightCandidate.2).length =
                        2 ^ ell then
                    match rawOneToOneColorIndexTableDirect? T leftCandidate.1 rightCandidate.1
                        leftCandidate.2 rightCandidate.2 with
                    | some map => some (.inl map)
                    | none => none
                  else none
                else none
              else none
            else none
          else if hTwoRaw :
              rawTwoToTwoRankTestDirect? T leftCandidate.1 leftCandidate.2
                rightCandidate.1 rightCandidate.2 = true then
            if hleftSupport :
                (rawLocalSupportList T leftCandidate.1).length = 3 * k then
              if hrightSupport :
                  (rawLocalSupportList T rightCandidate.1).length = 3 * k then
                if hleftCount :
                    (rawBlockSpanSideColorCodesDirect T leftCandidate.1 leftCandidate.2).length =
                      2 ^ ell then
                  if hrightCount :
                      (rawBlockSpanSideColorCodesDirect T rightCandidate.1 rightCandidate.2).length =
                        2 ^ ell then
                    if hcommonCount :
                        (rawTwoToTwoCommonSideColorCodesDirect T leftCandidate.1 rightCandidate.1
                          leftCandidate.2 rightCandidate.2).length = 2 ^ (ell - 1) then
                      match rawTwoToTwoCommonSideColorIndexLeftTableDirect?
                          T leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2,
                          rawTwoToTwoCommonSideColorIndexRightTableDirect?
                            T leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2 with
                      | some leftMap, some rightMap => some (.inr (leftMap, rightMap))
                      | _, _ => none
                    else none
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

theorem rawCandidateConstraintMapsFromDirectScan?_eq_of_card
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k) :
    rawCandidateConstraintMapsFromDirectScan? T leftCandidate rightCandidate =
      rawCandidateConstraintMapsFromScan? (ell := ell) T
        leftCandidate rightCandidate := by
  have hsupportLength (sourceBits : Fin m → Bool) :
      (rawLocalSupportList T sourceBits).length =
        (rawLocalSupport T sourceBits).card := by
    rw [← List.toFinset_card_of_nodup (rawLocalSupportList_nodup T sourceBits),
      rawLocalSupportList_toFinset]
  have hvalidEq (sourceBits : Fin m → Bool)
      (localBits : LocalSubspaceBitString k) :
      rawLocalBlockSpanValidDirect? (ell := ell) T sourceBits localBits =
        rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits := by
    unfold rawLocalBlockSpanValidDirect? rawLocalBlockSpanValid?
    by_cases hsupport : (rawLocalSupport T sourceBits).card = 3 * k
    · have hlength : (rawLocalSupportList T sourceBits).length = 3 * k := by
        exact (hsupportLength sourceBits).trans hsupport
      rw [dite_eq_left hlength, dite_eq_left hsupport]
      rfl
    · have hlength : (rawLocalSupportList T sourceBits).length ≠ 3 * k := by
        intro hlength
        exact hsupport ((hsupportLength sourceBits).symm.trans hlength)
      rw [dite_eq_right hlength, dite_eq_right hsupport]
  have hleftValidEq := hvalidEq leftCandidate.1 leftCandidate.2
  have hrightValidEq := hvalidEq rightCandidate.1 rightCandidate.2
  have hOneEq :
      rawOneToOneRankTestDirect? T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 =
        rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 := by
    by_cases hleft : (rawLocalSupport T leftCandidate.1).card = 3 * k
    · by_cases hright : (rawLocalSupport T rightCandidate.1).card = 3 * k
      · exact rawOneToOneRankTestDirect?_eq_of_card T leftCandidate.1 hleft
          leftCandidate.2 rightCandidate.1 hright rightCandidate.2
      · have hrightLength :
            (rawLocalSupportList T rightCandidate.1).length ≠ 3 * k := by
          intro hlength
          exact hright ((hsupportLength rightCandidate.1).symm.trans hlength)
        unfold rawOneToOneRankTestDirect? rawOneToOneRankTestOfCard
        rw [dite_eq_left ((hsupportLength leftCandidate.1).trans hleft),
          dite_eq_right hrightLength, dite_eq_left hleft, dite_eq_right hright]
    · have hleftLength :
          (rawLocalSupportList T leftCandidate.1).length ≠ 3 * k := by
        intro hlength
        exact hleft ((hsupportLength leftCandidate.1).symm.trans hlength)
      unfold rawOneToOneRankTestDirect? rawOneToOneRankTestOfCard
      rw [dite_eq_right hleftLength, dite_eq_right hleft]
  have hTwoEq :
      rawTwoToTwoRankTestDirect? T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 =
        rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 := by
    by_cases hleft : (rawLocalSupport T leftCandidate.1).card = 3 * k
    · by_cases hright : (rawLocalSupport T rightCandidate.1).card = 3 * k
      · exact rawTwoToTwoRankTestDirect?_eq_of_card T leftCandidate.1 hleft
          leftCandidate.2 rightCandidate.1 hright rightCandidate.2
      · have hrightLength :
            (rawLocalSupportList T rightCandidate.1).length ≠ 3 * k := by
          intro hlength
          exact hright ((hsupportLength rightCandidate.1).symm.trans hlength)
        unfold rawTwoToTwoRankTestDirect? rawTwoToTwoRankTestOfCard
        rw [dite_eq_left ((hsupportLength leftCandidate.1).trans hleft),
          dite_eq_right hrightLength, dite_eq_left hleft, dite_eq_right hright]
    · have hleftLength :
          (rawLocalSupportList T leftCandidate.1).length ≠ 3 * k := by
        intro hlength
        exact hleft ((hsupportLength leftCandidate.1).symm.trans hlength)
      unfold rawTwoToTwoRankTestDirect? rawTwoToTwoRankTestOfCard
      rw [dite_eq_right hleftLength, dite_eq_right hleft]
  by_cases hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true
  · by_cases hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1
        leftCandidate.2 = true
    · have hleftValidDirect :
          rawLocalBlockSpanValidDirect? (ell := ell) T leftCandidate.1
            leftCandidate.2 = true := by
        rw [hleftValidEq]
        exact hleftValid
      by_cases hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true
      · by_cases hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1
            rightCandidate.2 = true
        · have hrightValidDirect :
              rawLocalBlockSpanValidDirect? (ell := ell) T rightCandidate.1
                rightCandidate.2 = true := by
            rw [hrightValidEq]
            exact hrightValid
          by_cases hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate = true
          · simp [rawCandidateConstraintMapsFromDirectScan?,
              rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
              hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect,
              hdiagonal]
          · by_cases hOne :
                rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
                  rightCandidate.1 rightCandidate.2 = true
            · have hOneDirect :
                  rawOneToOneRankTestDirect? T leftCandidate.1 leftCandidate.2
                    rightCandidate.1 rightCandidate.2 = true := by
                rw [hOneEq]
                exact hOne
              by_cases hleftSupport :
                  (rawLocalSupport T leftCandidate.1).card = 3 * k
              · have hleftSupportDirect :
                    (rawLocalSupportList T leftCandidate.1).length = 3 * k := by
                  exact (hsupportLength leftCandidate.1).trans hleftSupport
                by_cases hrightSupport :
                    (rawLocalSupport T rightCandidate.1).card = 3 * k
                · have hrightSupportDirect :
                      (rawLocalSupportList T rightCandidate.1).length = 3 * k := by
                    exact (hsupportLength rightCandidate.1).trans hrightSupport
                  have hleftCodesLength := congrArg List.length
                    (rawBlockSpanSideColorCodesDirect_eq_of_card T leftCandidate.1
                      hleftSupport leftCandidate.2)
                  have hrightCodesLength := congrArg List.length
                    (rawBlockSpanSideColorCodesDirect_eq_of_card T rightCandidate.1
                      hrightSupport rightCandidate.2)
                  by_cases hleftCount :
                      (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport
                        leftCandidate.2).length = 2 ^ ell
                  · have hleftCountDirect :
                        (rawBlockSpanSideColorCodesDirect T leftCandidate.1
                          leftCandidate.2).length = 2 ^ ell :=
                      hleftCodesLength.trans hleftCount
                    by_cases hrightCount :
                        (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport
                          rightCandidate.2).length = 2 ^ ell
                    · have hrightCountDirect :
                          (rawBlockSpanSideColorCodesDirect T rightCandidate.1
                            rightCandidate.2).length = 2 ^ ell :=
                        hrightCodesLength.trans hrightCount
                      have hOneTable :=
                        rawOneToOneColorIndexTableDirect_eq_of_card T leftCandidate.1
                          rightCandidate.1 hleftSupport hrightSupport leftCandidate.2
                          rightCandidate.2 hleftCount hrightCount
                      simp [rawCandidateConstraintMapsFromDirectScan?,
                        rawCandidateConstraintMapsFromScan?, hleftHeader,
                        hleftValid, hleftValidDirect, hrightHeader, hrightValid,
                        hrightValidDirect, hdiagonal, hOne, hOneDirect,
                        hleftSupport, hrightSupport, hleftCount,
                        hleftSupportDirect, hrightSupportDirect,
                        hleftCountDirect, hrightCount, hrightCountDirect]
                      rw [hOneTable]
                    · have hrightCountDirect :
                          (rawBlockSpanSideColorCodesDirect T rightCandidate.1
                            rightCandidate.2).length ≠ 2 ^ ell := by
                        intro hcount
                        exact hrightCount (hrightCodesLength.symm.trans hcount)
                      simp [rawCandidateConstraintMapsFromDirectScan?,
                        rawCandidateConstraintMapsFromScan?, hleftHeader,
                        hleftValid, hleftValidDirect, hrightHeader, hrightValid,
                        hrightValidDirect, hdiagonal, hOne, hOneDirect,
                        hleftSupport, hrightSupport, hleftCount,
                        hleftSupportDirect, hrightSupportDirect,
                        hleftCountDirect, hrightCount, hrightCountDirect]
                  · have hleftCountDirect :
                        (rawBlockSpanSideColorCodesDirect T leftCandidate.1
                          leftCandidate.2).length ≠ 2 ^ ell := by
                      intro hcount
                      exact hleftCount (hleftCodesLength.symm.trans hcount)
                    simp [rawCandidateConstraintMapsFromDirectScan?,
                      rawCandidateConstraintMapsFromScan?, hleftHeader,
                      hleftValid, hleftValidDirect, hrightHeader, hrightValid,
                      hrightValidDirect, hdiagonal, hOne, hOneDirect,
                      hleftSupport, hrightSupport, hleftSupportDirect,
                      hrightSupportDirect, hleftCount,
                      hleftCountDirect]
                · have hrightSupportDirect :
                      (rawLocalSupportList T rightCandidate.1).length ≠ 3 * k := by
                    intro hlength
                    exact hrightSupport ((hsupportLength rightCandidate.1).symm.trans hlength)
                  simp [rawCandidateConstraintMapsFromDirectScan?,
                    rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
                    hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect,
                    hdiagonal, hOne, hOneDirect, hleftSupport, hrightSupport,
                    hrightSupportDirect]
              · have hleftSupportDirect :
                    (rawLocalSupportList T leftCandidate.1).length ≠ 3 * k := by
                  intro hlength
                  exact hleftSupport ((hsupportLength leftCandidate.1).symm.trans hlength)
                simp [rawCandidateConstraintMapsFromDirectScan?,
                  rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
                  hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect,
                  hdiagonal, hOne, hOneDirect, hleftSupport, hleftSupportDirect]
            · have hOneDirect :
                  rawOneToOneRankTestDirect? T leftCandidate.1 leftCandidate.2
                    rightCandidate.1 rightCandidate.2 ≠ true := by
                rw [hOneEq]
                exact hOne
              by_cases hTwo :
                  rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
                    rightCandidate.1 rightCandidate.2 = true
              · have hTwoDirect :
                    rawTwoToTwoRankTestDirect? T leftCandidate.1 leftCandidate.2
                      rightCandidate.1 rightCandidate.2 = true := by
                  rw [hTwoEq]
                  exact hTwo
                by_cases hleftSupport :
                    (rawLocalSupport T leftCandidate.1).card = 3 * k
                · have hleftSupportDirect :
                      (rawLocalSupportList T leftCandidate.1).length = 3 * k := by
                    exact (hsupportLength leftCandidate.1).trans hleftSupport
                  by_cases hrightSupport :
                      (rawLocalSupport T rightCandidate.1).card = 3 * k
                  · have hrightSupportDirect :
                        (rawLocalSupportList T rightCandidate.1).length = 3 * k := by
                      exact (hsupportLength rightCandidate.1).trans hrightSupport
                    have hleftCodesLength := congrArg List.length
                      (rawBlockSpanSideColorCodesDirect_eq_of_card T leftCandidate.1
                        hleftSupport leftCandidate.2)
                    have hrightCodesLength := congrArg List.length
                      (rawBlockSpanSideColorCodesDirect_eq_of_card T rightCandidate.1
                        hrightSupport rightCandidate.2)
                    have hcommonCodesLength := congrArg List.length
                      (rawTwoToTwoCommonSideColorCodesDirect_eq_of_card T
                        leftCandidate.1 rightCandidate.1 hleftSupport hrightSupport
                        leftCandidate.2 rightCandidate.2)
                    by_cases hleftCount :
                        (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport
                          leftCandidate.2).length = 2 ^ ell
                    · have hleftCountDirect :
                          (rawBlockSpanSideColorCodesDirect T leftCandidate.1
                            leftCandidate.2).length = 2 ^ ell :=
                        hleftCodesLength.trans hleftCount
                      by_cases hrightCount :
                          (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport
                            rightCandidate.2).length = 2 ^ ell
                      · have hrightCountDirect :
                            (rawBlockSpanSideColorCodesDirect T rightCandidate.1
                              rightCandidate.2).length = 2 ^ ell :=
                          hrightCodesLength.trans hrightCount
                        by_cases hcommonCount :
                            (rawTwoToTwoCommonSideColorCodes T leftCandidate.1
                              rightCandidate.1 hleftSupport hrightSupport
                              leftCandidate.2 rightCandidate.2).length = 2 ^ (ell - 1)
                        · have hcommonCountDirect :
                              (rawTwoToTwoCommonSideColorCodesDirect T leftCandidate.1
                                rightCandidate.1 leftCandidate.2 rightCandidate.2).length =
                                2 ^ (ell - 1) :=
                            hcommonCodesLength.trans hcommonCount
                          have hleftTable :=
                            rawTwoToTwoCommonSideColorIndexLeftTableDirect_eq_of_card
                              T leftCandidate.1 rightCandidate.1 hleftSupport hrightSupport
                              leftCandidate.2 rightCandidate.2 hleftCount hcommonCount
                          have hrightTable :=
                            rawTwoToTwoCommonSideColorIndexRightTableDirect_eq_of_card
                              T leftCandidate.1 rightCandidate.1 hleftSupport hrightSupport
                              leftCandidate.2 rightCandidate.2 hrightCount hcommonCount
                          simp [rawCandidateConstraintMapsFromDirectScan?,
                            rawCandidateConstraintMapsFromScan?, hleftHeader,
                            hleftValid, hleftValidDirect, hrightHeader, hrightValid,
                            hrightValidDirect, hdiagonal, hOne, hOneDirect,
                            hTwo, hTwoDirect, hleftSupport, hrightSupport,
                            hleftSupportDirect, hrightSupportDirect,
                            hleftCount, hleftCountDirect, hrightCount,
                            hrightCountDirect, hcommonCount, hcommonCountDirect]
                          rw [hleftTable, hrightTable]
                        · have hcommonCountDirect :
                              (rawTwoToTwoCommonSideColorCodesDirect T leftCandidate.1
                                rightCandidate.1 leftCandidate.2 rightCandidate.2).length ≠
                                2 ^ (ell - 1) := by
                            intro hcount
                            exact hcommonCount (hcommonCodesLength.symm.trans hcount)
                          simp [rawCandidateConstraintMapsFromDirectScan?,
                            rawCandidateConstraintMapsFromScan?, hleftHeader,
                            hleftValid, hleftValidDirect, hrightHeader, hrightValid,
                            hrightValidDirect, hdiagonal, hOne, hOneDirect,
                            hTwo, hTwoDirect, hleftSupport, hrightSupport,
                            hleftSupportDirect, hrightSupportDirect,
                            hleftCount, hleftCountDirect, hrightCount,
                            hrightCountDirect, hcommonCount, hcommonCountDirect]
                      · have hrightCountDirect :
                            (rawBlockSpanSideColorCodesDirect T rightCandidate.1
                              rightCandidate.2).length ≠ 2 ^ ell := by
                          intro hcount
                          exact hrightCount (hrightCodesLength.symm.trans hcount)
                        simp [rawCandidateConstraintMapsFromDirectScan?,
                          rawCandidateConstraintMapsFromScan?, hleftHeader,
                          hleftValid, hleftValidDirect, hrightHeader, hrightValid,
                          hrightValidDirect, hdiagonal, hOne, hOneDirect,
                          hTwo, hTwoDirect, hleftSupport, hrightSupport,
                          hleftSupportDirect, hrightSupportDirect,
                          hleftCount, hleftCountDirect, hrightCount,
                          hrightCountDirect]
                    · have hleftCountDirect :
                          (rawBlockSpanSideColorCodesDirect T leftCandidate.1
                            leftCandidate.2).length ≠ 2 ^ ell := by
                        intro hcount
                        exact hleftCount (hleftCodesLength.symm.trans hcount)
                      simp [rawCandidateConstraintMapsFromDirectScan?,
                        rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
                        hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect,
                        hdiagonal, hOne, hOneDirect, hTwo, hTwoDirect,
                        hleftSupport, hrightSupport, hleftSupportDirect,
                        hrightSupportDirect, hleftCount, hleftCountDirect]
                  · have hrightSupportDirect :
                        (rawLocalSupportList T rightCandidate.1).length ≠ 3 * k := by
                      intro hlength
                      exact hrightSupport ((hsupportLength rightCandidate.1).symm.trans hlength)
                    simp [rawCandidateConstraintMapsFromDirectScan?,
                      rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
                      hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect,
                      hdiagonal, hOne, hOneDirect, hTwo, hTwoDirect,
                      hleftSupport, hrightSupport, hrightSupportDirect,
                      hleftSupportDirect]
                · have hleftSupportDirect :
                      (rawLocalSupportList T leftCandidate.1).length ≠ 3 * k := by
                    intro hlength
                    exact hleftSupport ((hsupportLength leftCandidate.1).symm.trans hlength)
                  simp [rawCandidateConstraintMapsFromDirectScan?,
                    rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
                    hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect,
                    hdiagonal, hOne, hOneDirect, hTwo, hTwoDirect,
                    hleftSupport, hleftSupportDirect]
              · have hTwoDirect :
                    rawTwoToTwoRankTestDirect? T leftCandidate.1 leftCandidate.2
                      rightCandidate.1 rightCandidate.2 ≠ true := by
                  rw [hTwoEq]
                  exact hTwo
                simp [rawCandidateConstraintMapsFromDirectScan?,
                  rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
                  hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect,
                  hdiagonal, hOne, hOneDirect, hTwo, hTwoDirect]
        · have hrightValidDirect :
              rawLocalBlockSpanValidDirect? (ell := ell) T rightCandidate.1
                rightCandidate.2 ≠ true := by
            rw [hrightValidEq]
            exact hrightValid
          simp [rawCandidateConstraintMapsFromDirectScan?,
            rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
            hleftValidDirect, hrightHeader, hrightValid, hrightValidDirect]
      · simp [rawCandidateConstraintMapsFromDirectScan?,
          rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
          hleftValidDirect, hrightHeader]
    · have hleftValidDirect :
          rawLocalBlockSpanValidDirect? (ell := ell) T leftCandidate.1
            leftCandidate.2 ≠ true := by
        rw [hleftValidEq]
        exact hleftValid
      simp [rawCandidateConstraintMapsFromDirectScan?,
        rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
        hleftValidDirect]
  · simp [rawCandidateConstraintMapsFromDirectScan?,
      rawCandidateConstraintMapsFromScan?, hleftHeader]

theorem rawOneToOneColorIndexTable_relabel_of_valid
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
    (ell : ℕ)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hOne : blockOneToOne
      (rawCandidateVertexOfValid T hcard hthin hdegree
        leftSourceBits leftBits hleftHeader hleftValid).2
      (rawCandidateVertexOfValid T hcard hthin hdegree
        rightSourceBits rightBits hrightHeader hrightValid).2)
    (sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell))
    (targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell))
    (hsourceEquiv : sourceEquiv =
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        leftSourceBits leftBits hleftHeader hleftValid hleftSupport hleftCount).trans
        (globalBlockColorEquivFin
          (rawCandidateVertexOfValid T hcard hthin hdegree
            leftSourceBits leftBits hleftHeader hleftValid)))
    (htargetEquiv : targetEquiv =
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        rightSourceBits rightBits hrightHeader hrightValid hrightSupport hrightCount).trans
        (globalBlockColorEquivFin
          (rawCandidateVertexOfValid T hcard hthin hdegree
            rightSourceBits rightBits hrightHeader hrightValid)))
    (hOneRaw : rawOneToOneRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    ∃ rawMap : Fin (2 ^ ell) → Fin (2 ^ ell),
      rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hleftCount hrightCount = some rawMap ∧
      ∀ i, targetEquiv (rawMap (sourceEquiv.symm i)) =
        globalBlockOneToOneScanFunction
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hOne i := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let semanticMap : Fin (2 ^ ell) → Fin (2 ^ ell) :=
    globalBlockOneToOneScanFunction I I.regular.thin hOne
  have hfixed :
      rawOneToOneColorIndexFixed? T hcard hthin hdegree ell
          leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
          hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount =
        some semanticMap := by
    simpa [I, x, y, hOne, semanticMap] using
      (rawOneToOneColorIndexFixed?_eq_some_of_valid T hcard hthin hdegree ell
        leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount hOneRaw)
  have hfixed' :
      (rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hleftCount hrightCount).map
          (fun table i => targetEquiv (table (sourceEquiv.symm i))) =
        some semanticMap := by
    simpa [rawOneToOneColorIndexFixed?, hsourceEquiv, htargetEquiv, x, y, semanticMap] using hfixed
  obtain ⟨rawMap, htable, hmap⟩ :=
    optionMap_function_transport_of_some
      (rawOneToOneColorIndexTable? T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits hleftCount hrightCount)
      sourceEquiv targetEquiv semanticMap hfixed'
  refine ⟨rawMap, htable, ?_⟩
  intro i
  simpa [I, semanticMap] using hmap (sourceEquiv.symm i)

theorem rawTwoToTwoColorIndexTables_relabel_of_valid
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
    (ell : ℕ) (hell : 1 ≤ ell)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true)
    (hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k)
    (hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k)
    (hleftCount :
      (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell)
    (hrightCount :
      (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length = 2 ^ ell)
    (hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
        hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1))
    (hTwoRaw : rawTwoToTwoRankTestOfCard T leftSourceBits leftBits
      rightSourceBits rightBits = true) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid
    let hTwo : blockTwoToTwo x.2 y.2 :=
      (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
        leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
        (rawCandidateVertexOfValid_decode T hcard hthin hdegree leftSourceBits leftBits
          hleftHeader hleftValid)
        (rawCandidateVertexOfValid_decode T hcard hthin hdegree rightSourceBits rightBits
          hrightHeader hrightValid)).1 hTwoRaw
    let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        leftSourceBits leftBits hleftHeader hleftValid hleftSupport hleftCount).trans
        (globalBlockColorEquivFin x)
    let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        rightSourceBits rightBits hrightHeader hrightValid hrightSupport hrightCount).trans
        (globalBlockColorEquivFin y)
    let commonEquiv : Fin (2 ^ (ell - 1)) ≃ Fin (2 ^ (ell - 1)) :=
      (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
        leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hleftSupport hrightSupport hcommonCount hTwoRaw).trans
        (aVertexCommonSideColorEquivFin I.regular.thin (globalBlockWitness x)
          (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo))
    ∃ leftMap rightMap,
      rawTwoToTwoCommonSideColorIndexLeftTable? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount =
        some leftMap ∧
      rawTwoToTwoCommonSideColorIndexRightTable? T leftSourceBits rightSourceBits
          hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount =
        some rightMap ∧
      (∀ i, commonEquiv (leftMap (sourceEquiv.symm i)) =
        globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo i) ∧
      (∀ j, commonEquiv (rightMap (targetEquiv.symm j)) =
        globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo j) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  let hTwo : blockTwoToTwo x.2 y.2 := by
    apply (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
      leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
      (by
        simpa [x] using rawCandidateVertexOfValid_decode T hcard hthin hdegree
          leftSourceBits leftBits hleftHeader hleftValid)
      (by
        simpa [y] using rawCandidateVertexOfValid_decode T hcard hthin hdegree
          rightSourceBits rightBits hrightHeader hrightValid)).1
    exact hTwoRaw
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      leftSourceBits leftBits hleftHeader hleftValid hleftSupport hleftCount).trans
      (globalBlockColorEquivFin x)
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      rightSourceBits rightBits hrightHeader hrightValid hrightSupport hrightCount).trans
      (globalBlockColorEquivFin y)
  let commonEquiv : Fin (2 ^ (ell - 1)) ≃ Fin (2 ^ (ell - 1)) :=
    (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
      leftSourceBits rightSourceBits leftBits rightBits hleftHeader hleftValid
      hrightHeader hrightValid hleftSupport hrightSupport hcommonCount hTwoRaw).trans
      (aVertexCommonSideColorEquivFin I.regular.thin (globalBlockWitness x)
        (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo))
  let leftTable := rawTwoToTwoCommonSideColorIndexLeftTable? T leftSourceBits rightSourceBits
    hleftSupport hrightSupport leftBits rightBits hleftCount hcommonCount
  let rightTable := rawTwoToTwoCommonSideColorIndexRightTable? T leftSourceBits rightSourceBits
    hleftSupport hrightSupport leftBits rightBits hrightCount hcommonCount
  let leftSemantic : Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
    globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo
  let rightSemantic : Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
    globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo
  have hfixed :
      rawTwoToTwoColorIndexFixed? T hcard hthin hdegree ell hell
          leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
          hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount
          hcommonCount hTwoRaw = some (leftSemantic, rightSemantic) := by
    simpa [I, x, y, hTwo, sourceEquiv, targetEquiv, commonEquiv,
      leftSemantic, rightSemantic] using
      (rawTwoToTwoColorIndexFixed?_eq_some_of_valid T hcard hthin hdegree ell hell
        leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
        hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount
        hcommonCount hTwoRaw)
  have hfixed' :
      (match leftTable, rightTable with
      | some leftMap, some rightMap =>
          some (fun i => commonEquiv (leftMap (sourceEquiv.symm i)),
            fun j => commonEquiv (rightMap (targetEquiv.symm j)))
      | some _, none => none
      | none, some _ => none
      | none, none => none) = some (leftSemantic, rightSemantic) := by
    dsimp [rawTwoToTwoColorIndexFixed?, leftTable, rightTable,
      sourceEquiv, targetEquiv, commonEquiv, I, x, y, hTwo,
      leftSemantic, rightSemantic] at hfixed ⊢
    exact hfixed
  cases hleftTable : leftTable with
  | none =>
      cases hrightTable : rightTable with
      | none =>
          simp [hleftTable, hrightTable] at hfixed'
      | some rightMap =>
          simp [hleftTable, hrightTable] at hfixed'
  | some leftMap =>
      cases hrightTable : rightTable with
      | none =>
          simp [hleftTable, hrightTable] at hfixed'
      | some rightMap =>
          rw [hleftTable, hrightTable] at hfixed'
          have hpair :
              (fun i => commonEquiv (leftMap (sourceEquiv.symm i)),
                fun j => commonEquiv (rightMap (targetEquiv.symm j))) =
                (leftSemantic, rightSemantic) := by
            exact Option.some.inj hfixed'
          refine ⟨leftMap, rightMap, ?_, ?_, ?_, ?_⟩
          · simpa [leftTable] using hleftTable
          · simpa [rightTable] using hrightTable
          · intro i
            exact congrFun (congrArg Prod.fst hpair) i
          · intro j
            exact congrFun (congrArg Prod.snd hpair) j

theorem rawCandidateConstraintMapsFromScan?_oneToOne_relabel_of_valid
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
    (ell : ℕ)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate ≠ true)
    (hOneRaw : rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
      rightCandidate.1 rightCandidate.2 = true) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
    let hOne : blockOneToOne x.2 y.2 :=
      rawOneToOneRankTestOfCard_valid_blockOneToOne T hcard hthin hdegree
        leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2
        hleftHeader hleftValid hrightHeader hrightValid hOneRaw
    let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
    let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
    let hleftU : bitsFinset leftCandidate.1 ∈
        legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
      (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
    let hrightU : bitsFinset rightCandidate.1 ∈
        legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
      (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
    let hleftCount :
        (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
          2 ^ ell :=
      rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
    let hrightCount :
        (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
          2 ^ ell :=
      rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
    let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        leftCandidate.1 leftCandidate.2 hleftHeader hleftValid hleftSupport hleftCount).trans
        (globalBlockColorEquivFin x)
    let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 hrightHeader hrightValid hrightSupport hrightCount).trans
        (globalBlockColorEquivFin y)
    let semanticMap : Equiv.Perm (Fin (2 ^ ell)) :=
      globalBlockOneToOnePermCanonical I.regular.thin hOne
    ∃ rawMap : Fin (2 ^ ell) → Fin (2 ^ ell),
      rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate = some (.inl rawMap) ∧
        ∀ a b, rawConstraintMapsAccepts?
            (n := 2 ^ ell) (t := 2 ^ (ell - 1)) (.inl rawMap) a b = true ↔
          accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm
            (1 : Equiv.Perm (Fin (2 ^ (ell - 1)))) (.oneToOne semanticMap)) a b := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  let hOne : blockOneToOne x.2 y.2 :=
    rawOneToOneRankTestOfCard_valid_blockOneToOne T hcard hthin hdegree
      leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2
      hleftHeader hleftValid hrightHeader hrightValid hOneRaw
  let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
  let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
  let hleftU : bitsFinset leftCandidate.1 ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
  let hrightU : bitsFinset rightCandidate.1 ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
  let hleftCount :
      (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
        2 ^ ell :=
    rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
      leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
  let hrightCount :
      (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
        2 ^ ell :=
    rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
      rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid hleftSupport hleftCount).trans
      (globalBlockColorEquivFin x)
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid hrightSupport hrightCount).trans
      (globalBlockColorEquivFin y)
  let semanticMap : Equiv.Perm (Fin (2 ^ ell)) :=
    globalBlockOneToOnePermCanonical I.regular.thin hOne
  obtain ⟨rawMap, htable, hpoint⟩ :=
    rawOneToOneColorIndexTable_relabel_of_valid T hcard hthin hdegree ell
      leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
      hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport
      hleftCount hrightCount hOne sourceEquiv targetEquiv (by rfl) (by rfl) hOneRaw
  have heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some (.inl rawMap) := by
    simp [rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
      hrightHeader, hrightValid, hdiagonal, hOneRaw, hleftSupport,
      hrightSupport, hleftCount, hrightCount, htable]
  refine ⟨rawMap, heval, ?_⟩
  intro a b
  apply rawOneToOneAccepts_relabel_iff sourceEquiv targetEquiv
    (1 : Equiv.Perm (Fin (2 ^ (ell - 1)))) semanticMap rawMap
  intro a
  have h := hpoint (sourceEquiv a)
  rw [globalBlockOneToOneScanFunction_eq_canonical] at h
  simpa [x, y, sourceEquiv, targetEquiv, semanticMap] using h

theorem rawCandidateConstraintMapsFromScan?_twoToTwo_relabel_of_valid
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
    (ell : ℕ) (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate ≠ true)
    (hOneRaw : ¬ rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
      rightCandidate.1 rightCandidate.2 = true)
    (hTwoRaw : rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
      rightCandidate.1 rightCandidate.2 = true) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
    let hTwo : blockTwoToTwo x.2 y.2 :=
      (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
        leftCandidate.1 hleftHeader leftCandidate.2 rightCandidate.1 hrightHeader rightCandidate.2
        (rawCandidateVertexOfValid_decode T hcard hthin hdegree leftCandidate.1 leftCandidate.2
          hleftHeader hleftValid)
        (rawCandidateVertexOfValid_decode T hcard hthin hdegree rightCandidate.1 rightCandidate.2
          hrightHeader hrightValid)).1 hTwoRaw
    let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
    let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
    let hleftU : bitsFinset leftCandidate.1 ∈
        legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
      (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
    let hrightU : bitsFinset rightCandidate.1 ∈
        legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
      (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
    let hleftCount :
        (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
          2 ^ ell :=
      rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
    let hrightCount :
        (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
          2 ^ ell :=
      rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
    let hcommonCount :
        (rawTwoToTwoCommonSideColorCodes T leftCandidate.1 rightCandidate.1
          hleftSupport hrightSupport leftCandidate.2 rightCandidate.2).length =
            2 ^ (ell - 1) :=
      rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
        leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
        hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport hTwoRaw
    let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        leftCandidate.1 leftCandidate.2 hleftHeader hleftValid hleftSupport hleftCount).trans
        (globalBlockColorEquivFin x)
    let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
      (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 hrightHeader hrightValid hrightSupport hrightCount).trans
        (globalBlockColorEquivFin y)
    let commonEquiv : Fin (2 ^ (ell - 1)) ≃ Fin (2 ^ (ell - 1)) :=
      (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
        leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2
        hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport
        hcommonCount hTwoRaw).trans
        (aVertexCommonSideColorEquivFin I.regular.thin (globalBlockWitness x)
          (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo))
    let leftSemantic : Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
      globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo
    let rightSemantic : Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
      globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo
    ∃ (leftMap rightMap : Fin (2 ^ ell) → Fin (2 ^ (ell - 1))),
      rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate = some (.inr (leftMap, rightMap)) ∧
        ∀ a b, rawConstraintMapsAccepts? (.inr (leftMap, rightMap)) a b = true ↔
          accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm commonEquiv.symm
            (.twoToTwo leftSemantic rightSemantic)) a b := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  let hTwo : blockTwoToTwo x.2 y.2 := by
    apply (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
      leftCandidate.1 hleftHeader leftCandidate.2 rightCandidate.1 hrightHeader rightCandidate.2
      (by
        simpa [x] using rawCandidateVertexOfValid_decode T hcard hthin hdegree
          leftCandidate.1 leftCandidate.2 hleftHeader hleftValid)
      (by
        simpa [y] using rawCandidateVertexOfValid_decode T hcard hthin hdegree
          rightCandidate.1 rightCandidate.2 hrightHeader hrightValid)).1
    exact hTwoRaw
  let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
  let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
  let hleftU : bitsFinset leftCandidate.1 ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
  let hrightU : bitsFinset rightCandidate.1 ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
  let hleftCount :
      (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
        2 ^ ell :=
    rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
      leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
  let hrightCount :
      (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
        2 ^ ell :=
    rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
      rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
  let hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T leftCandidate.1 rightCandidate.1
        hleftSupport hrightSupport leftCandidate.2 rightCandidate.2).length =
          2 ^ (ell - 1) :=
    rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
      leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
      hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport hTwoRaw
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid hleftSupport hleftCount).trans
      (globalBlockColorEquivFin x)
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid hrightSupport hrightCount).trans
      (globalBlockColorEquivFin y)
  let commonEquiv : Fin (2 ^ (ell - 1)) ≃ Fin (2 ^ (ell - 1)) :=
    (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
      leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2
      hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport
      hcommonCount hTwoRaw).trans
      (aVertexCommonSideColorEquivFin I.regular.thin (globalBlockWitness x)
        (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo))
  let leftSemantic : Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
    globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo
  let rightSemantic : Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
    globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo
  obtain ⟨leftMap, rightMap, hleftTable, hrightTable, hleft, hright⟩ :=
    rawTwoToTwoColorIndexTables_relabel_of_valid T hcard hthin hdegree ell hell
      leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
      hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport
      hleftCount hrightCount hcommonCount hTwoRaw
  have heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some (.inr (leftMap, rightMap)) := by
    simp [rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
      hrightHeader, hrightValid, hdiagonal, hOneRaw, hTwoRaw,
      hleftSupport, hrightSupport, hleftCount, hrightCount, hcommonCount,
      hleftTable, hrightTable]
  refine ⟨leftMap, rightMap, heval, ?_⟩
  intro a b
  apply rawTwoToTwoAccepts_relabel_iff sourceEquiv targetEquiv commonEquiv
    leftSemantic rightSemantic leftMap rightMap
  · intro i
    simpa [x, y, sourceEquiv, targetEquiv, commonEquiv, leftSemantic] using
      hleft (sourceEquiv i)
  · intro j
    simpa [x, y, sourceEquiv, targetEquiv, commonEquiv, rightSemantic] using
      hright (targetEquiv j)

/-! ## Deterministic raw pair words -/

/-- The raw word of a BLC vertex: the candidate's header, its local table and the cube label,
concatenated. -/
def rawCandidateBLCVertexCodeEncode
    {m ell k : ℕ} (candidate : RawCandidateCode m k)
    (cube : Boolean.BooleanCube (2 ^ ell)) :
    Fin ((m + 2 ^ (3 * k)) + 2 ^ ell) → Bool :=
  Fin.append (Fin.append candidate.1 candidate.2) cube

/-- The raw word of an ordered pair of BLC vertices: the two vertex words concatenated. -/
def rawCandidatePairCodeEncode
    {m ell k : ℕ} (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell)) :
    Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool := by
  let hwidth :
      ((m + 2 ^ (3 * k)) + 2 ^ ell) +
          ((m + 2 ^ (3 * k)) + 2 ^ ell) =
        2 * ((m + 2 ^ (3 * k)) + 2 ^ ell) := by omega
  exact fun i =>
    Fin.append (rawCandidateBLCVertexCodeEncode leftCandidate leftCube)
      (rawCandidateBLCVertexCodeEncode rightCandidate rightCube)
      (Fin.cast hwidth.symm i)

/-- The raw conflict word of a pair of candidates and cube labels: the pair's word when the
candidates have a constraint and the two clouds are not compatible under it, and `none`
otherwise. -/
def rawCandidatePairWordFromRawScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell)) :
    Option (Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool) :=
  match rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate with
  | none => none
  | some c =>
      if rawCloudCompatible? c leftCube rightCube = true then
        none
      else
        some (rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube)

/-- The raw conflict word computed from `rawCandidateConstraintMapsFromDirectScan?`; it agrees
with `rawCandidatePairWordFromRawScan?` (`rawCandidatePairWordFromDirectScan?_eq_of_card`). -/
def rawCandidatePairWordFromDirectScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell)) :
    Option (Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool) :=
  match rawCandidateConstraintMapsFromDirectScan? T leftCandidate rightCandidate with
  | none => none
  | some c =>
      if rawCloudCompatible? c leftCube rightCube = true then
        none
      else
        some (rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube)

theorem rawCandidatePairWordFromDirectScan?_eq_of_card
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell)) :
    rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube =
      rawCandidatePairWordFromRawScan? (ell := ell) T
        leftCandidate rightCandidate leftCube rightCube := by
  unfold rawCandidatePairWordFromDirectScan? rawCandidatePairWordFromRawScan?
  rw [rawCandidateConstraintMapsFromDirectScan?_eq_of_card (ell := ell) T
    leftCandidate rightCandidate]

/-! ## Canonical image of the raw word stream

The raw scan above produces words in raw coordinates. The relation table of the reduction is
stated in the semantic local-characteristic code space. The construction below keeps the raw
branch and cloud decisions, but permutes the two cube labels by the candidate-specific color
equivalences before applying the canonical semantic encoder. -/

/-- For a valid raw candidate, the bijection of `Fin (2 ^ ell)` from its raw color indices to the
color indices of the corresponding global block vertex `rawCandidateVertexOfValid`. -/
noncomputable def rawCandidateColorEquivOfValid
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
    (hleftHeader : rawLegitimateHeader? T k sourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T sourceBits localBits = true) :
    Fin (2 ^ ell) ≃ Fin (2 ^ ell) := by
  let hsupport : (rawLocalSupport T sourceBits).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard sourceBits hleftHeader
  let hU : bitsFinset sourceBits ∈
      legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
    (rawLegitimateHeader?_iff T hcard sourceBits).1 hleftHeader
  let hcount :
      (rawBlockSpanSideColorCodes T sourceBits hsupport localBits).length = 2 ^ ell :=
    rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
      sourceBits hU hsupport localBits hleftValid
  exact (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      sourceBits localBits hleftHeader hleftValid hsupport hcount).trans
    (globalBlockColorEquivFin
      (rawCandidateVertexOfValid T hcard hthin hdegree sourceBits localBits
        hleftHeader hleftValid))

/-- When the raw scan returns constraint maps for two valid candidates, the game has a constraint
`c` between the corresponding global block vertices, and the raw maps accept exactly the pairs
accepted by `c` relabeled through the two color equivalences (and some permutation of the
quotient colors). -/
theorem rawCandidateConstraintMapsFromScan?_semanticTransport_of_valid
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
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some raw) :
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
    let sourceEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
    let targetEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
    ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
      (quotient : Equiv.Perm (Fin (2 ^ (ell - 1)))),
      globalBlockGameConstraint I.regular.thin hell x y = some c ∧
        (∀ a b,
          rawConstraintMapsAccepts? raw a b = true ↔
            accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm quotient c) a b) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  let sourceEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let targetEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  change ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
      (quotient : Equiv.Perm (Fin (2 ^ (ell - 1)))),
      globalBlockGameConstraint I.regular.thin hell x y = some c ∧
        (∀ a b,
          rawConstraintMapsAccepts? raw a b = true ↔
            accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm quotient c) a b)
  have hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  have hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  have hdiagonalTransport :
      rawCandidatePairCodeEq? leftCandidate rightCandidate = true →
        ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
          (quotient : Equiv.Perm (Fin (2 ^ (ell - 1)))),
          globalBlockGameConstraint I.regular.thin hell x y = some c ∧
            (∀ a b,
              rawConstraintMapsAccepts? raw a b = true ↔
                accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm quotient c) a b) := by
    intro hdiagonal
    have hcandidate : leftCandidate = rightCandidate :=
      (rawCandidatePairCodeEq?_eq_true_iff leftCandidate rightCandidate).1 hdiagonal
    have hxy : x = y := by
      subst rightCandidate
      simp [x, y]
    have hsource : sourceEquiv = targetEquiv := by
      subst rightCandidate
      simp [sourceEquiv, targetEquiv]
    have hevalDiagonal :
        rawCandidateConstraintMapsFromScan? (ell := ell) T
            leftCandidate rightCandidate = some (.inl (fun i => i)) := by
      simp [rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
        hrightHeader, hrightValid, hdiagonal]
    have hraw : raw = .inl (fun i => i) := by
      exact Option.some.inj (heval.symm.trans hevalDiagonal)
    subst raw
    refine ⟨.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1,
      1, ?_, ?_⟩
    · simpa [hxy] using globalBlockGameConstraint_diagonal I.regular.thin hell x
    · intro a b
      simp [hsource, rawConstraintMapsAccepts?, relabelConstraint, accepts]
  have hOneTransport :
      rawCandidatePairCodeEq? leftCandidate rightCandidate ≠ true →
        rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
            rightCandidate.1 rightCandidate.2 = true →
        ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
          (quotient : Equiv.Perm (Fin (2 ^ (ell - 1)))),
          globalBlockGameConstraint I.regular.thin hell x y = some c ∧
            (∀ a b,
              rawConstraintMapsAccepts? raw a b = true ↔
                accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm quotient c) a b) := by
    intro hdiagonal hOneRaw
    let hOne : blockOneToOne x.2 y.2 :=
      rawOneToOneRankTestOfCard_valid_blockOneToOne T hcard hthin hdegree
        leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2
        hleftHeader hleftValid hrightHeader hrightValid hOneRaw
    let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
    let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
    let hleftU : bitsFinset leftCandidate.1 ∈
        legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
      (rawLegitimateHeader?_iff T hcard leftCandidate.1).1 hleftHeader
    let hrightU : bitsFinset rightCandidate.1 ∈
        legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
      (rawLegitimateHeader?_iff T hcard rightCandidate.1).1 hrightHeader
    let hleftCount :
        (rawBlockSpanSideColorCodes T leftCandidate.1 hleftSupport leftCandidate.2).length =
          2 ^ ell :=
      rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        leftCandidate.1 hleftU hleftSupport leftCandidate.2 hleftValid
    let hrightCount :
        (rawBlockSpanSideColorCodes T rightCandidate.1 hrightSupport rightCandidate.2).length =
          2 ^ ell :=
      rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        rightCandidate.1 hrightU hrightSupport rightCandidate.2 hrightValid
    let semanticMap : Equiv.Perm (Fin (2 ^ ell)) :=
      globalBlockOneToOnePermCanonical I.regular.thin hOne
    have htable := rawOneToOneColorIndexTable_relabel_of_valid T hcard hthin hdegree ell
      leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
      hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport
      hleftCount hrightCount hOne sourceEquiv targetEquiv (by rfl) (by rfl) hOneRaw
    rcases htable with ⟨rawMap, htableEval, hpoint⟩
    have hbranchEval :
        rawCandidateConstraintMapsFromScan? (ell := ell) T
            leftCandidate rightCandidate = some (.inl rawMap) := by
      simp [rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
        hrightHeader, hrightValid, hdiagonal, hOneRaw, hleftSupport,
        hrightSupport, hleftCount, hrightCount, htableEval]
    have hraw : raw = .inl rawMap :=
      Option.some.inj (heval.symm.trans hbranchEval)
    let c : Constraint (2 ^ ell) (2 ^ (ell - 1)) :=
      .oneToOne semanticMap
    have hgame : globalBlockGameConstraint I.regular.thin hell x y = some c := by
      by_cases hxy : x = y
      · have hperm :
            globalBlockOneToOnePermCanonical I.regular.thin hOne =
              (1 : Equiv.Perm (Fin (2 ^ ell))) :=
          globalBlockOneToOnePermCanonical_eq_one_of_eq I hxy hOne
        calc
          globalBlockGameConstraint I.regular.thin hell x y =
              globalBlockGameConstraint I.regular.thin hell x x :=
            congrArg (fun z => globalBlockGameConstraint I.regular.thin hell x z)
              hxy.symm
          _ = some (Constraint.oneToOne (n := 2 ^ ell)
              (t := 2 ^ (ell - 1)) 1) :=
            globalBlockGameConstraint_diagonal I.regular.thin hell x
          _ = some c := by
            exact congrArg (fun p => some (Constraint.oneToOne (n := 2 ^ ell)
              (t := 2 ^ (ell - 1)) p)) hperm.symm
      · rw [globalBlockGameConstraint_of_ne I.regular.thin hell hxy]
        rw [globalBlockEdgeConstraint_of_oneToOne I.regular.thin hell hxy hOne]
        rfl
    refine ⟨c, 1, hgame, ?_⟩
    intro a b
    rw [hraw]
    change rawConstraintMapsAccepts? (.inl rawMap) a b = true ↔
      accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm
        (1 : Equiv.Perm (Fin (2 ^ (ell - 1)))) (.oneToOne semanticMap)) a b
    apply rawOneToOneAccepts_relabel_iff sourceEquiv targetEquiv
      (1 : Equiv.Perm (Fin (2 ^ (ell - 1)))) semanticMap rawMap
    intro i
    have h := hpoint (sourceEquiv i)
    rw [globalBlockOneToOneScanFunction_eq_canonical] at h
    simpa [x, y, sourceEquiv, targetEquiv, semanticMap] using h
  have hTwoTransport :
      rawCandidatePairCodeEq? leftCandidate rightCandidate ≠ true →
        ¬ rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
            rightCandidate.1 rightCandidate.2 = true →
        rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
            rightCandidate.1 rightCandidate.2 = true →
        ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
          (quotient : Equiv.Perm (Fin (2 ^ (ell - 1)))),
          globalBlockGameConstraint I.regular.thin hell x y = some c ∧
            (∀ a b,
              rawConstraintMapsAccepts? raw a b = true ↔
                accepts (relabelConstraint sourceEquiv.symm targetEquiv.symm quotient c) a b) := by
    intro hdiagonal hOneRaw hTwoRaw
    have hbranch := rawCandidateConstraintMapsFromScan?_twoToTwo_relabel_of_valid
      T hcard hthin hdegree ell hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid hdiagonal hOneRaw hTwoRaw
    rcases hbranch with ⟨leftMap, rightMap, hbranchEval, hbranchAccepts⟩
    have hraw : raw = .inr (leftMap, rightMap) :=
      Option.some.inj (heval.symm.trans hbranchEval)
    let hTwo : blockTwoToTwo x.2 y.2 :=
      (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
        leftCandidate.1 hleftHeader leftCandidate.2 rightCandidate.1 hrightHeader
        rightCandidate.2 hleftDecode hrightDecode).1 hTwoRaw
    have hxy : x ≠ y := by
      intro hxy
      have hrightToX :
          rawCandidateVertexOfValid T hcard hthin hdegree
              rightCandidate.1 rightCandidate.2 hrightHeader hrightValid = x := by
        change y = x
        exact hxy.symm
      have hOneSelf : blockOneToOne x.2 x.2 :=
        globalBlockOneToOne_self I
      have hOneSelf' : blockOneToOne
          (rawCandidateVertexOfValid T hcard hthin hdegree
            leftCandidate.1 leftCandidate.2 hleftHeader hleftValid).2
          (rawCandidateVertexOfValid T hcard hthin hdegree
            rightCandidate.1 rightCandidate.2 hrightHeader hrightValid).2 := by
        rw [hrightToX]
        simpa [x] using hOneSelf
      have hOneRaw' :
          rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
              rightCandidate.1 rightCandidate.2 = true :=
        (rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
          leftCandidate.1 hleftHeader leftCandidate.2 rightCandidate.1 hrightHeader
          rightCandidate.2 hleftDecode hrightDecode).2 hOneSelf'
      exact hOneRaw hOneRaw'
    let c : Constraint (2 ^ ell) (2 ^ (ell - 1)) :=
      .twoToTwo
        (globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo)
        (globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo)
    have hgame : globalBlockGameConstraint I.regular.thin hell x y = some c := by
      rw [globalBlockGameConstraint_of_ne I.regular.thin hell hxy]
      rw [globalBlockEdgeConstraint_of_twoToTwo I.regular.thin hell hxy hTwo]
      simpa [c, globalBlockTwoToTwoConstraint] using
        (show globalBlockTwoToTwoConstraint I.regular.thin hell hTwo = c by
          simp only [globalBlockTwoToTwoConstraint, c]
          rw [globalBlockTwoToTwoScanFunctionLeft_eq_canonical I
            I.regular.thin hell hTwo]
          rw [globalBlockTwoToTwoScanFunctionRight_eq_canonical I
            I.regular.thin hell hTwo])
    let hleftSupport : (rawLocalSupport T leftCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard leftCandidate.1 hleftHeader
    let hrightSupport : (rawLocalSupport T rightCandidate.1).card = 3 * k :=
      rawLocalSupport_card_of_rawLegitimateHeader T hcard rightCandidate.1 hrightHeader
    let hcommonCount :
        (rawTwoToTwoCommonSideColorCodes T leftCandidate.1 rightCandidate.1
          hleftSupport hrightSupport leftCandidate.2 rightCandidate.2).length =
          2 ^ (ell - 1) :=
      rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
        leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
        hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport hTwoRaw
    let commonEquiv : Equiv.Perm (Fin (2 ^ (ell - 1))) :=
      (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
        leftCandidate.1 rightCandidate.1 leftCandidate.2 rightCandidate.2
        hleftHeader hleftValid hrightHeader hrightValid
        hleftSupport hrightSupport hcommonCount hTwoRaw).trans
        (aVertexCommonSideColorEquivFin I.regular.thin
          (globalBlockWitness x) (globalBlockWitness y) hell
          (globalBlockWitness_twoToTwo hTwo))
    refine ⟨c, commonEquiv.symm, hgame, ?_⟩
    intro a b
    rw [hraw]
    simpa [c, commonEquiv,
      sourceEquiv, targetEquiv, I, x, y, hTwo,
      rawCandidateColorEquivOfValid] using hbranchAccepts a b
  by_cases hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate = true
  · exact hdiagonalTransport hdiagonal
  · by_cases hOneRaw :
      rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 = true
    · exact hOneTransport hdiagonal hOneRaw
    · by_cases hTwoRaw :
        rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
            rightCandidate.1 rightCandidate.2 = true
      · exact hTwoTransport hdiagonal hOneRaw hTwoRaw
      · have hnone :
            rawCandidateConstraintMapsFromScan? (ell := ell) T
                leftCandidate rightCandidate = none := by
          simp [rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
            hrightHeader, hrightValid, hdiagonal, hOneRaw, hTwoRaw]
        cases hnone.symm.trans heval

/-- Conversely, if the game has a constraint between the global block vertices of two valid
candidates, the raw scan returns constraint maps. -/
theorem rawCandidateConstraintMapsFromScan?_some_of_valid_of_gameConstraint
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
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (hgame :
      let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
      let x := rawCandidateVertexOfValid T hcard hthin hdegree
        leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
      let y := rawCandidateVertexOfValid T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
      ∃ c, globalBlockGameConstraint I.regular.thin hell x y = some c) :
    ∃ raw, rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some raw := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  change ∃ c, globalBlockGameConstraint I.regular.thin hell x y = some c at hgame
  change ∃ raw, rawCandidateConstraintMapsFromScan? (ell := ell) T
    leftCandidate rightCandidate = some raw
  obtain ⟨c, hgame⟩ := hgame
  by_cases hdiagonal : rawCandidatePairCodeEq? leftCandidate rightCandidate = true
  · refine ⟨.inl (fun i => i), ?_⟩
    simp [rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
      hrightHeader, hrightValid, hdiagonal]
  · by_cases hOneRaw :
      rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
          rightCandidate.1 rightCandidate.2 = true
    · have hbranch := rawCandidateConstraintMapsFromScan?_oneToOne_relabel_of_valid
        T hcard hthin hdegree ell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid hdiagonal hOneRaw
      dsimp at hbranch
      rcases hbranch with ⟨rawMap, hbranchEval, _⟩
      exact ⟨.inl rawMap, hbranchEval⟩
    · by_cases hTwoRaw :
        rawTwoToTwoRankTestOfCard T leftCandidate.1 leftCandidate.2
            rightCandidate.1 rightCandidate.2 = true
      · have hbranch := rawCandidateConstraintMapsFromScan?_twoToTwo_relabel_of_valid
          T hcard hthin hdegree ell hell leftCandidate rightCandidate
          hleftHeader hleftValid hrightHeader hrightValid hdiagonal hOneRaw hTwoRaw
        dsimp at hbranch
        rcases hbranch with ⟨leftMap, rightMap, hbranchEval, _⟩
        exact ⟨.inr (leftMap, rightMap), hbranchEval⟩
      · have hgameNone :
            globalBlockGameConstraint I.regular.thin hell x y = none := by
          by_cases hxy : x = y
          · have hrightToX :
                rawCandidateVertexOfValid T hcard hthin hdegree
                    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid = x := by
              change y = x
              exact hxy.symm
            have hOneSelf : blockOneToOne x.2 x.2 :=
              globalBlockOneToOne_self I
            have hOneSelf' : blockOneToOne
                (rawCandidateVertexOfValid T hcard hthin hdegree
                  leftCandidate.1 leftCandidate.2 hleftHeader hleftValid).2
                (rawCandidateVertexOfValid T hcard hthin hdegree
                  rightCandidate.1 rightCandidate.2 hrightHeader hrightValid).2 := by
              rw [hrightToX]
              simpa [x] using hOneSelf
            have hOneRaw' :
                rawOneToOneRankTestOfCard T leftCandidate.1 leftCandidate.2
                    rightCandidate.1 rightCandidate.2 = true :=
              (rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
                leftCandidate.1 hleftHeader leftCandidate.2 rightCandidate.1 hrightHeader
                rightCandidate.2
                (rawCandidateVertexOfValid_decode T hcard hthin hdegree
                  leftCandidate.1 leftCandidate.2 hleftHeader hleftValid)
                (rawCandidateVertexOfValid_decode T hcard hthin hdegree
                  rightCandidate.1 rightCandidate.2 hrightHeader hrightValid)).2 hOneSelf'
            exact (hOneRaw hOneRaw').elim
          · rw [globalBlockGameConstraint_of_ne I.regular.thin hell hxy]
            apply (globalBlockEdgeConstraint_eq_none_iff I.regular.thin hell x y).2
            intro hEdge
            rcases hEdge.2 with hOne | hTwo
            · exact hOneRaw ((rawOneToOneRankTestOfCard_iff_blockOneToOne
                T hcard hthin hdegree leftCandidate.1 hleftHeader leftCandidate.2
                rightCandidate.1 hrightHeader rightCandidate.2
                (rawCandidateVertexOfValid_decode T hcard hthin hdegree
                  leftCandidate.1 leftCandidate.2 hleftHeader hleftValid)
                (rawCandidateVertexOfValid_decode T hcard hthin hdegree
                  rightCandidate.1 rightCandidate.2 hrightHeader hrightValid)).2 hOne)
            · exact hTwoRaw ((rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo
                T hcard hthin hdegree leftCandidate.1 hleftHeader leftCandidate.2
                rightCandidate.1 hrightHeader rightCandidate.2
                (rawCandidateVertexOfValid_decode T hcard hthin hdegree
                  leftCandidate.1 leftCandidate.2 hleftHeader hleftValid)
                (rawCandidateVertexOfValid_decode T hcard hthin hdegree
                  rightCandidate.1 rightCandidate.2 hrightHeader hrightValid)).2 hTwo)
        cases hgameNone.symm.trans hgame

/-- The conflict word of two valid candidates in the canonical encoding: the raw scan decides
whether the pair is a conflict, and the word encodes the two global block vertices with their
cube labels permuted by the candidates' color equivalences. -/
noncomputable def rawCandidatePairWordFromRawScanCanonicalOfValid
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
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    Option (Fin (localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  change Option (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    rawCandidateColorEquivOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    rawCandidateColorEquivOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  exact match rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate with
    | none => none
    | some raw =>
        if rawCloudCompatible? raw leftCube rightCube = true then
          none
        else
          some ((canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).encode
            ((localCharacteristicGlobalBlockVertexEncode I x,
                permuteCube sourceEquiv leftCube),
              (localCharacteristicGlobalBlockVertexEncode I y,
                permuteCube targetEquiv rightCube)))

/-- `rawCandidatePairWordFromRawScanCanonicalOfValid`, with the header and validity checks
performed first; `none` when either candidate fails them. -/
noncomputable def rawCandidatePairWordFromRawScanCanonical?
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
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell)) :
    Option (Fin (localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool) := by
  classical
  exact if hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true then
    if hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true then
      if hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true then
        if hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true then
          rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
            leftCandidate rightCandidate leftCube rightCube
            hleftHeader hleftValid hrightHeader hrightValid
        else none
      else none
    else none
  else none

theorem rawCandidatePairWordFromRawScanCanonicalOfValid_none_iff_of_transport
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
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (source target : Equiv.Perm (Fin (2 ^ ell)))
    (quotient : Equiv.Perm (Fin (2 ^ (ell - 1))))
    (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
    (heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some raw)
    (hraw : ∀ a b,
      rawConstraintMapsAccepts? raw a b = true ↔
        accepts (relabelConstraint source target quotient c) a b) :
    rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
        leftCandidate rightCandidate leftCube rightCube
        hleftHeader hleftValid hrightHeader hrightValid = none ↔
      TransitiveFamily.cloudCompatible c
        (permuteCube source.symm leftCube) (permuteCube target.symm rightCube) := by
  have hcloud := rawCloudCompatible_relabel_of_rawCubes source target quotient c raw hraw
    leftCube rightCube
  unfold rawCandidatePairWordFromRawScanCanonicalOfValid
  rw [heval]
  by_cases hcompatible : rawCloudCompatible? raw leftCube rightCube = true
  · constructor
    · exact fun _ => hcloud.mp hcompatible
    · exact fun _ => by simp [hcompatible]
  · constructor
    · intro hnone
      have hfalse : False := by simp [hcompatible] at hnone
      exact hfalse.elim
    · intro hsemantic
      exact (hcompatible (hcloud.mpr hsemantic)).elim

/-- The list of canonical conflict words over all ordered pairs of raw candidates and all pairs
of cube labels. -/
noncomputable def rawCandidatePairWordsFromRawScanCanonical?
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
    List (Fin (localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool) := by
  let candidates := rawCandidateCodes (ell := ell) (k := k) T
  let cubes := rawCubeCodes ell
  exact candidates.flatMap (fun leftCandidate =>
    candidates.flatMap (fun rightCandidate =>
      cubes.flatMap (fun leftCube =>
        cubes.filterMap (fun rightCube =>
          rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
            leftCandidate rightCandidate leftCube rightCube))))

/-- The canonical conflict table computed from the raw scan, as a finite set of words. -/
noncomputable def rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical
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
    Finset (Fin (localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool) :=
  (rawCandidatePairWordsFromRawScanCanonical? (ell := ell) T hcard hthin hdegree).toFinset

/-- The canonical image of the raw scan is the encoded BLC conflict table
`encodedLocalCharacteristicBLCRelationTableFromScan` of the bundled 3-Lin instance, for
`1 ≤ ell`. -/
theorem rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical_eq_scan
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
    (hell : 1 ≤ ell) :
    rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical
        (ell := ell) (k := k) T hcard hthin hdegree =
      encodedLocalCharacteristicBLCRelationTableFromScan
        (k := k)
        (I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell := by
  classical
  change (rawCandidatePairWordsFromRawScanCanonical? (ell := ell) (k := k) T hcard hthin hdegree).toFinset =
    (localCharacteristicBLCRelationTableFromScan
      (I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      (k := k)
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell).image
      (canonicalLocalCharacteristicBLCOrderedPairEncoding
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).encode
  ext word
  constructor
  · intro hword
    rw [List.mem_toFinset] at hword
    simp only [rawCandidatePairWordsFromRawScanCanonical?, List.mem_flatMap, List.mem_filterMap]
      at hword
    rcases hword with ⟨leftCandidate, hleftCandidate, rightCandidate, hrightCandidate,
      leftCube, _, rightCube, _, hwordEq⟩
    have hleft := (mem_rawCandidateCodes_iff T hcard leftCandidate).1 hleftCandidate
    have hright := (mem_rawCandidateCodes_iff T hcard rightCandidate).1 hrightCandidate
    rcases hleft with ⟨hleftHeader, hleftValid⟩
    rcases hright with ⟨hrightHeader, hrightValid⟩
    have hcanonical :
        rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
            leftCandidate rightCandidate leftCube rightCube
            hleftHeader hleftValid hrightHeader hrightValid = some word := by
      simpa [rawCandidatePairWordFromRawScanCanonical?, hleftHeader, hleftValid,
        hrightHeader, hrightValid] using hwordEq
    have hevalExists :
        ∃ raw, rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate = some raw := by
      cases heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate with
      | none =>
          have hnone :
              rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
                  leftCandidate rightCandidate leftCube rightCube
                  hleftHeader hleftValid hrightHeader hrightValid = none := by
            simp [rawCandidatePairWordFromRawScanCanonicalOfValid, heval]
          rw [hnone] at hcanonical
          cases hcanonical
      | some raw => exact ⟨raw, rfl⟩
    obtain ⟨raw, heval⟩ := hevalExists
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    let x := rawCandidateVertexOfValid T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
    let y := rawCandidateVertexOfValid T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
    let sourceEquiv : Equiv.Perm (Fin (2 ^ ell)) :=
      rawCandidateColorEquivOfValid T hcard hthin hdegree
        leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
    let targetEquiv : Equiv.Perm (Fin (2 ^ ell)) :=
      rawCandidateColorEquivOfValid T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
    have htransport := rawCandidateConstraintMapsFromScan?_semanticTransport_of_valid
      T hcard hthin hdegree hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid raw heval
    dsimp at htransport
    rcases htransport with ⟨c, quotient, hgame, hraw⟩
    have hgame' : globalBlockGameConstraint I.regular.thin hell x y = some c := by
      simpa [I, x, y] using hgame
    have hrawCloud := rawCloudCompatible_relabel_of_rawCubes
      sourceEquiv.symm targetEquiv.symm quotient c raw hraw leftCube rightCube
    have hnotRawCloud :
        rawCloudCompatible? raw leftCube rightCube ≠ true := by
      intro hcompatible
      have hnone :
          rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
              leftCandidate rightCandidate leftCube rightCube
              hleftHeader hleftValid hrightHeader hrightValid = none := by
        unfold rawCandidatePairWordFromRawScanCanonicalOfValid
        rw [heval]
        simp [hcompatible]
      have hnotnone :
          rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
              leftCandidate rightCandidate leftCube rightCube
              hleftHeader hleftValid hrightHeader hrightValid ≠ none := by
        intro hnoneCanonical
        rw [hnoneCanonical] at hcanonical
        cases hcanonical
      exact hnotnone hnone
    have hnotCloud :
        ¬ TransitiveFamily.cloudCompatible c
          (permuteCube sourceEquiv leftCube) (permuteCube targetEquiv rightCube) := by
      intro hcompatible
      apply hnotRawCloud
      apply hrawCloud.mpr
      simpa using hcompatible
    have hconflict :
        localCharacteristicBLCConflictFromScan?
          I.regular.thin hell
          (localCharacteristicGlobalBlockVertexEncode I x,
            permuteCube sourceEquiv leftCube)
          (localCharacteristicGlobalBlockVertexEncode I y,
            permuteCube targetEquiv rightCube) := by
      rw [localCharacteristicBLCConflictFromScan?_iff]
      apply (localCharacteristicBLCConflict?_encode_iff I.regular.thin hell x y
        (permuteCube sourceEquiv leftCube) (permuteCube targetEquiv rightCube)).2
      refine ⟨c, ?_, hnotCloud⟩
      simpa [globalBlockGame] using hgame'
    have hwordValue :
        word =
          (canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).encode
            ((localCharacteristicGlobalBlockVertexEncode I x,
                permuteCube sourceEquiv leftCube),
              (localCharacteristicGlobalBlockVertexEncode I y,
                permuteCube targetEquiv rightCube)) := by
      have hcanonical' := hcanonical
      simp [rawCandidatePairWordFromRawScanCanonicalOfValid, heval,
        hnotRawCloud] at hcanonical'
      exact (Option.some.inj hcanonical').symm
    refine Finset.mem_image.mpr ⟨
      ((localCharacteristicGlobalBlockVertexEncode I x, permuteCube sourceEquiv leftCube),
        (localCharacteristicGlobalBlockVertexEncode I y, permuteCube targetEquiv rightCube)),
      ?_, hwordValue.symm⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hconflict⟩
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_product.mpr ⟨
        localCharacteristicGlobalBlockVertexEncode_mem_codeImage I x, Finset.mem_univ _⟩
    · exact Finset.mem_product.mpr ⟨
        localCharacteristicGlobalBlockVertexEncode_mem_codeImage I y, Finset.mem_univ _⟩
  · intro hword
    rcases Finset.mem_image.mp hword with ⟨z, hz, hzw⟩
    rcases z with ⟨⟨leftCode, leftCube⟩, ⟨rightCode, rightCube⟩⟩
    unfold localCharacteristicBLCRelationTableFromScan at hz
    have hz' := Finset.mem_filter.mp hz
    have hzprod := Finset.mem_product.mp hz'.1
    have hzleft := Finset.mem_product.mp hzprod.1
    have hzright := Finset.mem_product.mp hzprod.2
    have hconflict := hz'.2
    rcases Finset.mem_image.mp hzleft.1 with ⟨x, _, hleftCode⟩
    rcases Finset.mem_image.mp hzright.1 with ⟨y, _, hrightCode⟩
    have hleftCode' : localCharacteristicGlobalBlockVertexEncode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x = leftCode := by
      simpa using hleftCode
    have hrightCode' : localCharacteristicGlobalBlockVertexEncode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y = rightCode := by
      simpa using hrightCode
    subst leftCode
    subst rightCode
    have hconflict' : localCharacteristicBLCConflictFromScan?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x, leftCube)
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y, rightCube) := by
      simpa using hconflict
    have hconflictCanonical : localCharacteristicBLCConflict?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x, leftCube)
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y, rightCube) :=
      (localCharacteristicBLCConflictFromScan?_iff
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell _ _).1 hconflict'
    obtain ⟨c0, hgame0, hnotCloud0⟩ :=
      (localCharacteristicBLCConflict?_encode_iff
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell x y leftCube rightCube).1 hconflictCanonical
    let leftCandidate : RawCandidateCode m k :=
      (finsetBits x.1.1, localSubspaceEncodeOfBlockSpan
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        x.1.2 x.2.1)
    let rightCandidate : RawCandidateCode m k :=
      (finsetBits y.1.1, localSubspaceEncodeOfBlockSpan
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        y.1.2 y.2.1)
    have hleftCandidate : leftCandidate ∈ rawCandidateCodes (ell := ell) (k := k) T := by
      exact mem_rawCandidateCodes_of_vertex T hcard hthin hdegree x
    have hrightCandidate : rightCandidate ∈ rawCandidateCodes (ell := ell) (k := k) T := by
      exact mem_rawCandidateCodes_of_vertex T hcard hthin hdegree y
    have hleft := (mem_rawCandidateCodes_iff T hcard leftCandidate).1 hleftCandidate
    have hright := (mem_rawCandidateCodes_iff T hcard rightCandidate).1 hrightCandidate
    have hleftDecodeRaw := rawCandidateVertexOfValid_decode T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleft.1 hleft.2
    have hrightDecodeRaw := rawCandidateVertexOfValid_decode T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hright.1 hright.2
    have hleftDecodeSem : localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
        (leftCandidate.1, leftCandidate.2) = some x := by
      convert (localCharacteristicGlobalBlockVertexDecode?_encode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x) using 1
      simp [leftCandidate, localCharacteristicGlobalBlockVertexEncode]
      rfl
    have hrightDecodeSem : localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
        (rightCandidate.1, rightCandidate.2) = some y := by
      convert (localCharacteristicGlobalBlockVertexDecode?_encode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y) using 1
      simp [rightCandidate, localCharacteristicGlobalBlockVertexEncode]
      rfl
    have hxraw : rawCandidateVertexOfValid T hcard hthin hdegree
        leftCandidate.1 leftCandidate.2 hleft.1 hleft.2 = x := by
      exact Option.some.inj (hleftDecodeRaw.symm.trans hleftDecodeSem)
    have hyraw : rawCandidateVertexOfValid T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 hright.1 hright.2 = y := by
      exact Option.some.inj (hrightDecodeRaw.symm.trans hrightDecodeSem)
    have hrawExists := rawCandidateConstraintMapsFromScan?_some_of_valid_of_gameConstraint
      T hcard hthin hdegree hell leftCandidate rightCandidate
      hleft.1 hleft.2 hright.1 hright.2 (by
        dsimp
        refine ⟨c0, ?_⟩
        simpa [globalBlockGame, hxraw, hyraw] using hgame0)
    obtain ⟨raw, heval⟩ := hrawExists
    let sourceEquiv : Equiv.Perm (Fin (2 ^ ell)) :=
      rawCandidateColorEquivOfValid T hcard hthin hdegree
        leftCandidate.1 leftCandidate.2 hleft.1 hleft.2
    let targetEquiv : Equiv.Perm (Fin (2 ^ ell)) :=
      rawCandidateColorEquivOfValid T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 hright.1 hright.2
    have htransport := rawCandidateConstraintMapsFromScan?_semanticTransport_of_valid
      T hcard hthin hdegree hell leftCandidate rightCandidate
      hleft.1 hleft.2 hright.1 hright.2 raw heval
    dsimp at htransport
    rcases htransport with ⟨c, quotient, hgame, hraw⟩
    have hgameXY : globalBlockGameConstraint
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell x y = some c := by
      simpa [hxraw, hyraw] using hgame
    have hc : c = c0 := Option.some.inj (hgameXY.symm.trans hgame0)
    have hnotCloud : ¬ TransitiveFamily.cloudCompatible c leftCube rightCube := by
      simpa [hc] using hnotCloud0
    let rawLeft : Boolean.BooleanCube (2 ^ ell) := permuteCube sourceEquiv.symm leftCube
    let rawRight : Boolean.BooleanCube (2 ^ ell) := permuteCube targetEquiv.symm rightCube
    have hrawCloud := rawCloudCompatible_relabel_of_rawCubes
      sourceEquiv.symm targetEquiv.symm quotient c raw hraw rawLeft rawRight
    have hnotRawCloud : rawCloudCompatible? raw rawLeft rawRight ≠ true := by
      intro hcompatible
      have hcloud := hrawCloud.mp hcompatible
      apply hnotCloud
      simpa [rawLeft, rawRight, permuteCube] using hcloud
    have hcanonical :
        rawCandidatePairWordFromRawScanCanonicalOfValid (ell := ell) T hcard hthin hdegree
            leftCandidate rightCandidate rawLeft rawRight
            hleft.1 hleft.2 hright.1 hright.2 =
          some ((canonicalLocalCharacteristicBLCOrderedPairEncoding
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).encode
            ((localCharacteristicGlobalBlockVertexEncode
                (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x, leftCube),
              (localCharacteristicGlobalBlockVertexEncode
                (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y, rightCube))) := by
      simp only [rawCandidatePairWordFromRawScanCanonicalOfValid, heval, hnotRawCloud]
      congr 1
      simp [sourceEquiv, targetEquiv, rawLeft, rawRight, permuteCube, hxraw, hyraw]
      rfl
    apply List.mem_toFinset.mpr
    simp only [rawCandidatePairWordsFromRawScanCanonical?, List.mem_flatMap, List.mem_filterMap]
    refine ⟨leftCandidate, hleftCandidate, rightCandidate, hrightCandidate,
      rawLeft, ?_, rawRight, ?_, ?_⟩
    · rw [← List.mem_toFinset]
      simpa only [rawCubeCodes_toFinset] using
        (Finset.mem_univ rawLeft)
    · rw [← List.mem_toFinset]
      simpa only [rawCubeCodes_toFinset] using
        (Finset.mem_univ rawRight)
    · have hwrapper :
          rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
              leftCandidate rightCandidate rawLeft rawRight =
            some ((canonicalLocalCharacteristicBLCOrderedPairEncoding
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).encode
              ((localCharacteristicGlobalBlockVertexEncode
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x, leftCube),
                (localCharacteristicGlobalBlockVertexEncode
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y, rightCube))) := by
        simp only [rawCandidatePairWordFromRawScanCanonical?, dite_eq_left hleft.1,
          dite_eq_left hleft.2, dite_eq_left hright.1, dite_eq_left hright.2]
        exact hcanonical
      exact hwrapper.trans (congrArg (fun w => some w) hzw)

/-! ## The canonical relation table on raw bit strings

The definition below decodes a raw bit string into a source table and applies the same three
source checks as `encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect` (three variables
per equation, pairwise thin, every variable of degree five), so that the canonical table
computed from the raw candidate stream can be compared with that evaluator on every input
string. -/

/-- Decode a raw bit string into a source table and, if every equation has three variables, any
two equations share at most one variable, and every variable lies in five equations, return the
bundled 3-Lin instance with its canonical conflict table computed from the raw scan; otherwise
`none`. -/
noncomputable def rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical
    (n m ell k : ℕ)
    (bits : Fin (m * (n + 1)) → Bool) :
    Option (Σ I : BundledThreeLin,
      Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)) := by
  classical
  exact if hcard : Raw.sourceCardValid? bits = true then
    let hcard' : ∀ e : Fin m,
        (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e).card = 3 :=
      Raw.sourceCardValid_condition bits hcard
    if hthin : Raw.sourcePairwiseThin? bits = true then
      let hthin' : ∀ e e' : Fin m, e ≠ e' →
          (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e ∩
            Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e').card ≤ 1 :=
        Raw.sourcePairwiseThin_condition bits hthin
      if hdegree : Raw.sourceDegreeFive? bits = true then
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈ Raw.sourceTableVarsFinset
                (Raw.sourceTableDecode bits) e)).card = 5 :=
          Raw.sourceDegreeFive_condition bits hdegree
        let T := Raw.sourceTableDecode bits
        let I := Raw.sourceTableToBundled T hcard' hthin' hdegree'
        some ⟨I,
          rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical
            (ell := ell) T hcard' hthin' hdegree'⟩
      else none
    else none
  else none

/-- On raw bit strings, the canonical table from the raw scan agrees with the direct evaluator
`encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect`, for `1 ≤ ell`. -/
theorem rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_eq_direct
    (n m ell k : ℕ) (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool) :
    rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical
        n m ell k bits =
      encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect
        n m ell k hell bits := by
  classical
  by_cases hcard : Raw.sourceCardValid? bits = true
  · let hcard' : ∀ e : Fin m,
        (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e).card = 3 :=
      Raw.sourceCardValid_condition bits hcard
    by_cases hthin : Raw.sourcePairwiseThin? bits = true
    · let hthin' : ∀ e e' : Fin m, e ≠ e' →
          (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e ∩
            Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e').card ≤ 1 :=
        Raw.sourcePairwiseThin_condition bits hthin
      by_cases hdegree : Raw.sourceDegreeFive? bits = true
      · let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈ Raw.sourceTableVarsFinset
                (Raw.sourceTableDecode bits) e)).card = 5 :=
          Raw.sourceDegreeFive_condition bits hdegree
        simp only [
          rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical,
          encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
          dite_eq_left hcard, dite_eq_left hthin, dite_eq_left hdegree]
        rw [rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical_eq_scan
          (Raw.sourceTableDecode bits) hcard' hthin' hdegree' hell]
        rw [encodedLocalCharacteristicBLCRelationTableFromRawScan_eq_scan
          (Raw.sourceTableDecode bits) hcard' hthin' hdegree' hell]
      · simp only [
          rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical,
          encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
          dite_eq_left hcard, dite_eq_left hthin, dite_eq_right hdegree]
    · simp only [
        rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical,
        encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
        dite_eq_left hcard, dite_eq_right hthin]
  · simp only [
      rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical,
      encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
      dite_eq_right hcard]

@[simp] theorem rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_encode
    (I : BundledThreeLin) (ell k : ℕ) (hell : 1 ≤ ell) :
    rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical
        I.n I.m ell k
        (Raw.encodeSourceTable (Raw.sourceTableEncode I)) =
      some ⟨I,
        encodedLocalCharacteristicBLCRelationTableFromScan
          (I := I) I.regular.thin hell⟩ := by
  rw [rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_eq_direct]
  simpa [encodedLocalCharacteristicBLCRelationTableFromRawBits] using
    (encodedLocalCharacteristicBLCRelationTableFromRawBits_encode I ell k hell)

/-- The size of the canonical table is at most `rawDirectRelationTableMachineWorkAt ell k m`. -/
theorem rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_card_le_work
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool)
    {I : BundledThreeLin}
    {R : Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)}
    (hresult : rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical
        n m ell k bits = some ⟨I, R⟩) :
    R.card ≤ rawDirectRelationTableMachineWorkAt ell k m := by
  have hdirect : encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect
      n m ell k hell bits = some ⟨I, R⟩ := by
    rw [← rawEncodedLocalCharacteristicBLCRelationTableFromRawBitsCanonical_eq_direct]
    exact hresult
  exact encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect_card_le_work
    hell bits hdirect

theorem rawCandidatePairWordFromRawScan?_some_iff_of_transport
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (source target : Equiv.Perm (Fin (2 ^ ell)))
    (quotient : Equiv.Perm (Fin (2 ^ (ell - 1))))
    (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
    (heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some raw)
    (hraw : ∀ a b,
      rawConstraintMapsAccepts? raw a b = true ↔
        accepts (relabelConstraint source target quotient c) a b) :
    rawCandidatePairWordFromRawScan? (ell := ell) T
        leftCandidate rightCandidate leftCube rightCube =
        some (rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube) ↔
      ¬ TransitiveFamily.cloudCompatible c
        (permuteCube source.symm leftCube) (permuteCube target.symm rightCube) := by
  have hcloud := rawCloudCompatible_relabel_of_rawCubes source target quotient c raw hraw
    leftCube rightCube
  unfold rawCandidatePairWordFromRawScan?
  rw [heval]
  by_cases hcompatible : rawCloudCompatible? raw leftCube rightCube = true
  · have hsemantic : TransitiveFamily.cloudCompatible c
        (permuteCube source.symm leftCube) (permuteCube target.symm rightCube) :=
      hcloud.mp hcompatible
    simp [hcompatible, hsemantic]
  · have hsemantic : ¬TransitiveFamily.cloudCompatible c
        (permuteCube source.symm leftCube) (permuteCube target.symm rightCube) := by
      intro h
      exact hcompatible (hcloud.mpr h)
    simp [hcompatible, hsemantic]

theorem rawCandidatePairWordFromRawScan?_none_iff_of_transport
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (source target : Equiv.Perm (Fin (2 ^ ell)))
    (quotient : Equiv.Perm (Fin (2 ^ (ell - 1))))
    (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
    (heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = some raw)
    (hraw : ∀ a b,
      rawConstraintMapsAccepts? raw a b = true ↔
        accepts (relabelConstraint source target quotient c) a b) :
    rawCandidatePairWordFromRawScan? (ell := ell) T
        leftCandidate rightCandidate leftCube rightCube = none ↔
      TransitiveFamily.cloudCompatible c
        (permuteCube source.symm leftCube) (permuteCube target.symm rightCube) := by
  have hcloud := rawCloudCompatible_relabel_of_rawCubes source target quotient c raw hraw
    leftCube rightCube
  unfold rawCandidatePairWordFromRawScan?
  rw [heval]
  by_cases hcompatible : rawCloudCompatible? raw leftCube rightCube = true
  · constructor
    · exact fun _ => hcloud.mp hcompatible
    · exact fun _ => by simp [hcompatible]
  · constructor
    · intro hnone
      have hfalse : False := by simp [hcompatible] at hnone
      exact hfalse.elim
    · intro hsemantic
      exact (hcompatible (hcloud.mpr hsemantic)).elim

/-- The list of raw conflict words over all ordered pairs of raw candidates and all pairs of cube
labels. -/
def rawCandidatePairWordsFromRawScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    List (Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool) := by
  let candidates := rawCandidateCodes (ell := ell) (k := k) T
  let cubes := rawCubeCodes ell
  exact candidates.flatMap (fun leftCandidate =>
    candidates.flatMap (fun rightCandidate =>
      cubes.flatMap (fun leftCube =>
        cubes.filterMap (fun rightCube =>
          rawCandidatePairWordFromRawScan? (ell := ell) T
            leftCandidate rightCandidate leftCube rightCube))))

/-- The list of all cube labels, decoded by `rawLocalBoolVectorDecode` (little-endian
`Nat.testBit`) rather than by `boolVectorDecode`, which goes through `Fin.decodeFun`. The list is
the same, in the same order (`rawCubeCodesDirect_eq_rawCubeCodes`). -/
def rawCubeCodesDirect (ell : ℕ) : List (Boolean.BooleanCube (2 ^ ell)) :=
  ExecutableSourceEncoding.Raw.finList (2 ^ (2 ^ ell)) |>.map
    (rawLocalBoolVectorDecode (2 ^ ell))

theorem rawCubeCodesDirect_eq_rawCubeCodes (ell : ℕ) :
    rawCubeCodesDirect ell = rawCubeCodes ell := by
  unfold rawCubeCodesDirect rawCubeCodes
  apply List.map_congr_left
  intro i hi
  exact rawLocalBoolVectorDecode_eq_boolVectorDecode _ _

/-- The list of raw conflict words computed with the direct scan; it equals
`rawCandidatePairWordsFromRawScan?` (`rawCandidatePairWordsFromDirectScan?_eq_of_card`). -/
def rawCandidatePairWordsFromDirectScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    List (Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool) := by
  let candidates := rawCandidateCodes (ell := ell) (k := k) T
  let cubes := rawCubeCodesDirect ell
  exact candidates.flatMap (fun leftCandidate =>
    candidates.flatMap (fun rightCandidate =>
      cubes.flatMap (fun leftCube =>
        cubes.filterMap (fun rightCube =>
          rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube))))

theorem rawCandidatePairWordsFromDirectScan?_eq_of_card
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawCandidatePairWordsFromDirectScan? (ell := ell) (k := k) T =
      rawCandidatePairWordsFromRawScan? (ell := ell) (k := k) T := by
  unfold rawCandidatePairWordsFromDirectScan? rawCandidatePairWordsFromRawScan?
  rw [rawCubeCodesDirect_eq_rawCubeCodes]
  simp only
  simp only [rawCandidatePairWordFromDirectScan?_eq_of_card (ell := ell) T]

/-- The raw conflict table, as a finite set of raw words. -/
def rawEncodedLocalCharacteristicBLCRelationTableFromRawScan
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    Finset (Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool) :=
  (rawCandidatePairWordsFromRawScan? (ell := ell) T).toFinset

end ComputationalEncoding
end UniqueGames.KMS
