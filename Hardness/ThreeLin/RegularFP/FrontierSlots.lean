import Hardness.ThreeLin.RegularFP.FrontierWriter

namespace Hardness.ThreeLin.RegFP

open Turing.MultiTapeTM Regular UniqueGames.DKKMS

local notation "queryEncoding" =>
  encPair rawEncoding.embedding (encPair encUnary encUnary)

theorem nZ_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (nZ E) rawEncoding.embedding encUnary := by
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' rawLength_computableInPolyTime (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const (E.degree + 1))

theorem nCore_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (nCore E) rawEncoding.embedding encUnary := by
  unfold nCore
  exact ComputableInPolyTime.unary_add' (nZ_computableInPolyTime E)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' rawLength_computableInPolyTime (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const E.degree))

theorem cvN_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => cvN E p.1 p.2.1 p.2.2)
      queryEncoding encUnary := by
  unfold cvN
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  have h := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have hg := (ComputableInPolyTime.fst encUnary encUnary).comp h
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp h
  exact ComputableInPolyTime.unary_add' ((nZ_computableInPolyTime E).comp hJ)
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hg (ComputableInPolyTime.const 5)) hk)

theorem pvN_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => pvN E p.1 p.2.1 p.2.2)
      queryEncoding encUnary := by
  unfold pvN
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  have h := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have hp := (ComputableInPolyTime.fst encUnary encUnary).comp h
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp h
  exact ComputableInPolyTime.unary_add' ((nZ_computableInPolyTime E).comp hJ)
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' ((nCore_computableInPolyTime E).comp hJ)
        (ComputableInPolyTime.const 5))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hp (ComputableInPolyTime.const 13)) hk))

theorem xN_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ => xN E p.1 p.2)
      (encPair rawEncoding.embedding encUnary) encUnary := by
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding encUnary
  have hc := ComputableInPolyTime.snd rawEncoding.embedding encUnary
  have hz := (nZ_computableInPolyTime E).comp hJ
  have hoff := ComputableInPolyTime.unary_sub' hc hz
  have hd : ComputableInPolyTime (fun _ : RawThreeLin × ℕ => E.degree)
      (encPair rawEncoding.embedding encUnary) encUnary := ComputableInPolyTime.const E.degree
  have hq := ComputableInPolyTime.unary_div' hoff hd
  have hr := ComputableInPolyTime.unary_mod' hoff hd
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hc hz) hc
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hq (ComputableInPolyTime.const (E.degree + 1)))
      (ComputableInPolyTime.unary_add' hr (ComputableInPolyTime.const 1)))

theorem yN_computableInPolyTime (E : Regular.ExpanderFamily)
    (hrot : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => rotNum E p.1 p.2.1 p.2.2)
      queryEncoding (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ => yN E p.1 p.2)
      (encPair rawEncoding.embedding encUnary) encUnary := by
  let enc := encPair rawEncoding.embedding encUnary
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding encUnary
  have hc := ComputableInPolyTime.snd rawEncoding.embedding encUnary
  have hz := (nZ_computableInPolyTime E).comp hJ
  have hoff := ComputableInPolyTime.unary_sub' hc hz
  let offset (p : RawThreeLin × ℕ) := p.2 - nZ E p.1
  have hquery : ComputableInPolyTime
      (fun p : RawThreeLin × ℕ => (p.1, offset p / E.degree, offset p % E.degree))
      enc queryEncoding :=
    hJ.prod ((ComputableInPolyTime.unary_div' hoff (ComputableInPolyTime.const E.degree)).prod
      (ComputableInPolyTime.unary_mod' hoff (ComputableInPolyTime.const E.degree)))
  have hpartner := hrot.comp hquery
  have hd : ComputableInPolyTime (fun _ : RawThreeLin × ℕ => E.degree + 1)
      enc encUnary := ComputableInPolyTime.const (E.degree + 1)
  have hcycle := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_div' hc hd) hd)
    (ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mod' hc hd)
        (ComputableInPolyTime.const 1)) hd)
  refine ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hc hz) hcycle ?_
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hpartner.fst' (ComputableInPolyTime.const (E.degree + 1)))
    (ComputableInPolyTime.unary_add' hpartner.snd' (ComputableInPolyTime.const 1))

theorem coreSlotN_computableInPolyTime (E : Regular.ExpanderFamily)
    (hy : ComputableInPolyTime (fun p : RawThreeLin × ℕ => yN E p.1 p.2)
      (encPair rawEncoding.embedding encUnary) encUnary) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => coreSlotN E p.1 p.2.1 p.2.2)
      queryEncoding encUnary := by
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  have h := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have hc := (ComputableInPolyTime.fst encUnary encUnary).comp h
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp h
  have hproj := hJ.prod hc
  unfold coreSlotN
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_eq' hk (ComputableInPolyTime.const 0))
    ((xN_computableInPolyTime E).comp hproj)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_eq' hk (ComputableInPolyTime.const 1)) (hy.comp hproj)
      ((cvN_computableInPolyTime E).comp
        (hJ.prod (hc.prod (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 2))))))

theorem ifaceN_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ => ifaceN E p.1 p.2)
      (encPair rawEncoding.embedding encUnary) encUnary := by
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding encUnary
  have hp := ComputableInPolyTime.snd rawEncoding.embedding encUnary
  have hz := (nZ_computableInPolyTime E).comp hJ
  have hsep := ComputableInPolyTime.unary_add' hz (ComputableInPolyTime.unary_mul'
    (rawLength_computableInPolyTime.comp hJ) (ComputableInPolyTime.const 3))
  have hoff := ComputableInPolyTime.unary_sub' hp hsep
  refine ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hp hz) hp ?_
  refine ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hp hsep)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_sub' hp hz)
      (ComputableInPolyTime.const (E.degree + 1))) ?_
  exact (cvN_computableInPolyTime E).comp (hJ.prod
    ((ComputableInPolyTime.unary_div' hoff (ComputableInPolyTime.const 15)).prod
      (ComputableInPolyTime.unary_div'
        (ComputableInPolyTime.unary_mod' hoff (ComputableInPolyTime.const 15))
        (ComputableInPolyTime.const 3))))

theorem padSlotN_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => padSlotN E p.1 p.2.1 p.2.2)
      queryEncoding encUnary := by
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  have h := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have hp := (ComputableInPolyTime.fst encUnary encUnary).comp h
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp h
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_eq' hk (ComputableInPolyTime.const 0))
    ((ifaceN_computableInPolyTime E).comp (hJ.prod hp))
    ((pvN_computableInPolyTime E).comp
      (hJ.prod (hp.prod (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)))))

theorem slotN_computableInPolyTime (E : Regular.ExpanderFamily)
    (hrot : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => rotNum E p.1 p.2.1 p.2.2)
      queryEncoding (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => slotN E p.1 p.2.1 p.2.2)
      queryEncoding encUnary := by
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  have h := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have he := (ComputableInPolyTime.fst encUnary encUnary).comp h
  have hs := (ComputableInPolyTime.snd encUnary encUnary).comp h
  have hlen := rawLength_computableInPolyTime.comp hJ
  have hcoreLen := ComputableInPolyTime.unary_mul' ((nCore_computableInPolyTime E).comp hJ)
    (ComputableInPolyTime.const 4)
  have hcoreOffset := ComputableInPolyTime.unary_sub' he hlen
  have hpadOffset := ComputableInPolyTime.unary_sub' hcoreOffset hcoreLen
  have hlookup (tab : List ℕ) (width : ℕ) {offset : RawThreeLin × ℕ × ℕ → ℕ}
      (hoffset : ComputableInPolyTime offset queryEncoding encUnary) :
      ComputableInPolyTime (fun p => tab.getD (offset p % width * 3 + p.2.2) 0)
        queryEncoding encUnary := by
    have hindex := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mod' hoffset (ComputableInPolyTime.const width))
        (ComputableInPolyTime.const 3)) hs
    exact (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((ComputableInPolyTime.const tab).prod hindex)
  have hmain := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' he (ComputableInPolyTime.const 3)) hs)
    (ComputableInPolyTime.const (E.degree + 1))
  have hcore := (coreSlotN_computableInPolyTime E (yN_computableInPolyTime E hrot)).comp
    (hJ.prod
      ((ComputableInPolyTime.unary_div' hcoreOffset (ComputableInPolyTime.const 4)).prod
        (hlookup coreTab 4 hcoreOffset)))
  have hpad := (padSlotN_computableInPolyTime E).comp
    (hJ.prod
      ((ComputableInPolyTime.unary_div' hpadOffset (ComputableInPolyTime.const 22)).prod
        (hlookup padTab 22 hpadOffset)))
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' he hlen) hmain
    (ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hcoreOffset hcoreLen)
      hcore hpad)

/-- Read a row-major incidence bit using the equation's three variable numbers. -/
theorem regOut_varsBit_computableInPolyTime (E : Regular.ExpanderFamily)
    (hslot : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => slotN E p.1 p.2.1 p.2.2)
      queryEncoding encUnary) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ => bitAt (regOut E p.1).varsBits p.2)
      (encPair rawEncoding.embedding encUnary) encBool := by
  let enc := encPair rawEncoding.embedding encUnary
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding encUnary
  have hi := ComputableInPolyTime.snd rawEncoding.embedding encUnary
  obtain ⟨hn, hm⟩ := regOut_sizes_computableInPolyTime E
  have hn := hn.comp hJ
  have hm := hm.comp hJ
  have he := ComputableInPolyTime.unary_div' hi hn
  have hv := ComputableInPolyTime.unary_mod' hi hn
  have hmatch (s : ℕ) : ComputableInPolyTime (fun p : RawThreeLin × ℕ =>
      decide (p.2 % (regOut E p.1).n = slotN E p.1 (p.2 / (regOut E p.1).n) s))
      enc encBool :=
    ComputableInPolyTime.unary_eq' hv (hslot.comp (hJ.prod (he.prod (ComputableInPolyTime.const s))))
  have hbits := ComputableInPolyTime.bool_or' (hmatch 0)
    (ComputableInPolyTime.bool_or' (hmatch 1) (hmatch 2))
  have hbound := ComputableInPolyTime.unary_lt' hi (ComputableInPolyTime.unary_mul' hm hn)
  apply (ComputableInPolyTime.ite' hbound hbits (ComputableInPolyTime.const false)).of_enc_eq
  rintro ⟨J, i⟩
  congr 1
  let I := regOut E J
  change bitAt I.varsBits i = if decide (i < I.m * I.n) then
    decide (i % I.n = slotN E J (i / I.n) 0) ||
      (decide (i % I.n = slotN E J (i / I.n) 1) ||
        decide (i % I.n = slotN E J (i / I.n) 2)) else false
  by_cases h : i < I.m * I.n
  · let p := finProdFinEquiv.symm (⟨i, h⟩ : Fin (I.m * I.n))
    have hp₁ : p.1.val = i / I.n := rfl
    have hp₂ : p.2.val = i % I.n := rfl
    simp only [h, decide_true, ite_true, ← hp₁, ← hp₂, ← Bool.decide_or]
    rw [show bitAt I.varsBits i = decide (p.2 ∈ I.inst.vars p.1) from
      bitAt_ofFn _ ⟨i, h⟩]
    exact decide_eq_decide.2 (mem_vars_regOut_iff E J p.1 p.2)
  · have hout : I.varsBits.length ≤ i := by
      simpa only [BundledThreeLin.varsBits, List.length_ofFn] using Nat.le_of_not_gt h
    simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hout, h]

/-- Compile the numbered regularizer given its occurrence-rotation evaluator. -/
theorem regOut_computableInPolyTime_of_rotation (E : Regular.ExpanderFamily)
    (hrot : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => rotNum E p.1 p.2.1 p.2.2)
      queryEncoding (encPair encUnary encUnary)) :
    ComputableInPolyTime (regOut E) rawEncoding.embedding bundledThreeLinEncoding.embedding :=
  regOut_computableInPolyTime E
    (regOut_varsBit_computableInPolyTime E (slotN_computableInPolyTime E hrot))

end Hardness.ThreeLin.RegFP
