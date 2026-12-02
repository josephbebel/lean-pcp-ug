import UniqueGames.DKKMS.MainResult.Weighted
import UniqueGames.DKKMS.ThreeLinEncoding

namespace UniqueGames.DKKMS

/-- **Legitimate `k`-tuples exist as soon as the equation count is linear in `k`.** The
`BundledThreeLin` face of `ThreeLin.legitTuples_nonempty_of_isRegular`: greedily, a legitimate
`j`-tuple blocks at most `241·j` equations (`card_notExtends_le`), so any equation outside that
set extends it, and `241 * k ≤ I.m` forces the **first** clause of
`UniqueGames.DKKMS.NonDegenerate`. -/
theorem legitTuples_nonempty_of_le (I : BundledThreeLin) {k : ℕ} (hk : 241 * k ≤ I.m) :
    (ThreeLin.legitTuples I.inst k).Nonempty :=
  ThreeLin.legitTuples_nonempty_of_isRegular I.regular k (by simpa using hk)

/-- **Past `k = 13`, `NonDegenerate` is exactly its second clause.**

`3m = 5n` (`three_mul_m_eq_five_mul_n`) turns the cube `k ^ 3 ≤ I.n` into
`3 · 241 · k = 723k ≤ 5k ^ 3 ≤ 5n = 3m`, so the first clause is implied by the second as soon as
`723 ≤ 5k ^ 2`, i.e. `k ≥ 13` (at `k = 12` the arithmetic fails by `3`: `5 · 144 = 720 < 723`).

`k` is fixed before the instance and `weightedMainResultOn` takes it as large as it likes (it
maximises over `k₀`, `ell + 3` and `n`), so the hypothesis is free at every call site. -/
theorem nonDegenerate_iff_cube_le {k : ℕ} (hk : 13 ≤ k) (I : BundledThreeLin) :
    NonDegenerate k I ↔ k ^ 3 ≤ I.n := by
  refine ⟨fun h => h.2, fun h => ⟨legitTuples_nonempty_of_le I ?_, h⟩⟩
  have hk2 : 169 ≤ k ^ 2 := by nlinarith
  have hcube : 723 * k ≤ 5 * k ^ 3 := by nlinarith
  have h3 := three_mul_m_eq_five_mul_n I
  have hmn : 5 * k ^ 3 ≤ 5 * I.n := Nat.mul_le_mul_left 5 h
  omega

/-- Test the size gate used by the weighted-game producer on a wire input. -/
def encodedNonDegenerate (k : ℕ) (w : List Bool) : Bool :=
  decide (k ^ 3 ≤ (wirePairPrefix w).length)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedNonDegenerate_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (encodedNonDegenerate k) encBits encBool := by
  have hn := length_bits.comp wirePairPrefix_computableInPolyTime
  exact unary_le.comp ((const (k ^ 3)).prod hn)

theorem encodedNonDegenerate_encode {k : ℕ} (hk : 13 ≤ k) (I : BundledThreeLin) :
    encodedNonDegenerate k I.encode = true ↔ NonDegenerate k I := by
  simp [encodedNonDegenerate, BundledThreeLin.encode, unary, nonDegenerate_iff_cube_le hk]

open BundledThreeLin in
theorem encodedLegitTuple_sort (I : BundledThreeLin) (U : Finset (Fin I.m)) :
    encodedLegitTuple I.encode ((U.sort (· ≤ ·)).map Fin.val) = true ↔
      I.inst.Legit U ∧ I.inst.LegitB U := by
  classical
  simp only [encodedLegitTuple, List.all_map, Function.comp_apply, List.all_eq_true,
    Finset.mem_sort, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq_true_eq, Fin.val_inj,
    encodedVarsDisjoint_encode, encodedNoLink_encode]
  constructor
  · intro h
    exact ⟨fun e he f hf hne => ((h e he f hf).resolve_left hne).1,
      fun e he f hf hne => ((h e he f hf).resolve_left hne).2⟩
  · rintro ⟨ha, hb⟩ e he f hf
    by_cases hef : e = f
    · exact Or.inl hef
    · exact Or.inr ⟨ha e he f hf hef, hb e he f hf hef⟩

open BundledThreeLin in
theorem mem_encodedLegitTuples_sort (I : BundledThreeLin) (k : ℕ) (U : Finset (Fin I.m)) :
    (U.sort (· ≤ ·)).map Fin.val ∈ encodedLegitTuples k I.encode ↔
      U ∈ I.inst.legitTuples k := by
  rw [encodedLegitTuples, List.mem_filter, encodedEquationCount_encode,
    mem_increasingEquationTuples, encodedLegitTuple_sort, ThreeLin.mem_legitTuples]
  simp only [List.length_map, Finset.length_sort]
  have hsorted : ((U.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (Finset.sortedLT_sort U).pairwise
  have hbound : ∀ e ∈ (U.sort (· ≤ ·)).map Fin.val, e < I.m := by
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact i.isLt
  simp [hsorted, hbound, and_assoc]

open BundledThreeLin in
theorem mem_encodedLegitTuples_iff (I : BundledThreeLin) (k : ℕ) (es : List ℕ) :
    es ∈ encodedLegitTuples k I.encode ↔
      ∃ U ∈ I.inst.legitTuples k, es = (U.sort (· ≤ ·)).map Fin.val := by
  classical
  constructor
  · intro h
    have hmem := (List.mem_filter.mp h).1
    rw [encodedEquationCount_encode, mem_increasingEquationTuples] at hmem
    obtain ⟨_, hpair, hbound⟩ := hmem
    let indices := es.pmap (fun e he => (⟨e, he⟩ : Fin I.m)) hbound
    have hmap : indices.map Fin.val = es := by
      simp [indices, List.map_pmap, List.pmap_eq_map]
    have hp : indices.Pairwise (fun a b => a < b) := by
      have hvals : (indices.map Fin.val).Pairwise (· < ·) := hmap.symm ▸ hpair
      exact (List.pairwise_map (f := Fin.val) (R := (· < ·))).mp hvals
    have hsort : indices.toFinset.sort (· ≤ ·) = indices :=
      (List.toFinset_sort (· ≤ ·) (hp.imp (fun h => ne_of_lt h))).mpr
        (hp.imp (fun h => le_of_lt h))
    have heq : es = (indices.toFinset.sort (· ≤ ·)).map Fin.val := by
      rw [hsort, hmap]
    exact ⟨indices.toFinset, (mem_encodedLegitTuples_sort I k _).mp (heq ▸ h), heq⟩
  · rintro ⟨U, hU, rfl⟩
    exact (mem_encodedLegitTuples_sort I k U).mpr hU

open BundledThreeLin in
theorem length_encodedTupleSupport (I : BundledThreeLin) (k : ℕ)
    (U : ↥(I.inst.legitTuples k)) :
    (encodedTupleSupport I.encode ((U.val.sort (· ≤ ·)).map Fin.val)).length = 3 * k := by
  classical
  let support := encodedTupleSupport I.encode ((U.val.sort (· ≤ ·)).map Fin.val)
  have hnodup : support.Nodup := List.nodup_range.filter _
  have hset : support.toFinset = (U.val.biUnion I.inst.vars).image Fin.val := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hx
      have hn : x < I.n := by
        have hmem := (List.mem_filter.mp hx).1
        simpa [encode, unary] using hmem
      let i : Fin I.n := ⟨x, hn⟩
      exact ⟨i, Finset.mem_biUnion.mpr ((mem_encodedTupleSupport_encode I U.val i).mp hx), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (mem_encodedTupleSupport_encode I U.val i).mpr (Finset.mem_biUnion.mp hi)
  obtain ⟨hk, ha, _⟩ := ThreeLin.mem_legitTuples.mp U.prop
  change support.length = _
  rw [← List.toFinset_card_of_nodup hnodup, hset,
    Finset.card_image_of_injective _ Fin.val_injective, ThreeLin.card_biUnion_vars ha, hk]

open BundledThreeLin in
/-- Identify the mathematical left vertices with their positions in the encoded tuple table. -/
noncomputable def encodedLegitTupleEquiv (I : BundledThreeLin) (k : ℕ) :
    ↥(I.inst.legitTuples k) ≃ Fin (encodedLegitTuples k I.encode).length := by
  let rows := encodedLegitTuples k I.encode
  let toRow : ↥(I.inst.legitTuples k) → {es // es ∈ rows} :=
    fun U => ⟨(U.val.sort (· ≤ ·)).map Fin.val, (mem_encodedLegitTuples_sort I k U).mpr U.prop⟩
  have hrow : Function.Bijective toRow := by
    constructor
    · intro U V h
      apply Subtype.ext
      have heq := congrArg Subtype.val h
      change (U.val.sort (· ≤ ·)).map Fin.val = (V.val.sort (· ≤ ·)).map Fin.val at heq
      have hsort := List.map_injective_iff.mpr Fin.val_injective heq
      ext i
      rw [← Finset.mem_sort (· ≤ ·), hsort, Finset.mem_sort]
    · intro es
      obtain ⟨U, hU, he⟩ := (mem_encodedLegitTuples_iff I k es.val).mp es.prop
      exact ⟨⟨U, hU⟩, Subtype.ext he.symm⟩
  let getRow : Fin rows.length → {es // es ∈ rows} :=
    fun i => ⟨rows.get i, List.get_mem _ _⟩
  have hget : Function.Bijective getRow := by
    constructor
    · intro i j h
      exact (encodedLegitTuples_nodup k I.encode).injective_get (congrArg Subtype.val h)
    · intro es
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp es.prop
      exact ⟨i, Subtype.ext hi⟩
  exact (Equiv.ofBijective toRow hrow).trans (Equiv.ofBijective getRow hget).symm

open BundledThreeLin in
theorem encodedLegitTupleAt_encode (I : BundledThreeLin) (k : ℕ)
    (U : ↥(I.inst.legitTuples k)) :
    encodedLegitTupleAt k I.encode (encodedLegitTupleEquiv I k U).val =
      (U.val.sort (· ≤ ·)).map Fin.val := by
  unfold encodedLegitTupleAt
  rw [List.getD_eq_getElem _ _ (encodedLegitTupleEquiv I k U).isLt]
  unfold encodedLegitTupleEquiv
  simp only [Equiv.trans_apply]
  let rows := encodedLegitTuples k I.encode
  let getRow : Fin rows.length → {es // es ∈ rows} :=
    fun i => ⟨rows.get i, List.get_mem _ _⟩
  have hread (hget : Function.Bijective getRow) (row : {es // es ∈ rows}) :
      rows.get ((Equiv.ofBijective getRow hget).symm row) = row.val :=
    congrArg Subtype.val ((Equiv.ofBijective getRow hget).apply_symm_apply row)
  apply hread
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact (encodedLegitTuples_nodup k I.encode).injective_get (congrArg Subtype.val hij)
  · intro es
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp es.prop
    exact ⟨i, Subtype.ext hi⟩

end UniqueGames.DKKMS
