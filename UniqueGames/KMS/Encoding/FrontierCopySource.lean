import UniqueGames.KMS.Encoding.FrontierSourceChecks
import UniqueGames.KMS.Encoding.CopySource
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace UniqueGames.KMS.ComputationalEncoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Read one cell of the disjoint copies of the source, including its right-hand-side column. -/
def frontierCopiedSourceBit (r : ℕ) (p : SourcePayload) (e i : ℕ) : Bool :=
  if i = r * p.1 then frontierSourceBit p (e % p.2.1) p.1
  else if e / p.2.1 = i / p.1 then frontierSourceBit p (e % p.2.1) (i % p.1)
  else false

theorem frontierCopiedSourceBit_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × ℕ) × ℕ => frontierCopiedSourceBit r x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary)
      encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let row := encPair source encUnary
  have hp := (fst row encUnary).fst'
  have he := (fst row encUnary).snd'
  have hi := snd row encUnary
  have hn := hp.fst'
  have hm := hp.snd'.fst'
  have hrow := hp.prod (unary_mod' he hm)
  have hrhs := frontierSourceBit_computableInPolyTime.comp (hrow.prod hn)
  have hvar := frontierSourceBit_computableInPolyTime.comp (hrow.prod (unary_mod' hi hn))
  have heq := unary_eq' (unary_div' he hm) (unary_div' hi hn)
  have hlast := unary_eq' hi (unary_mul' (const r) hn)
  apply (hlast.ite hrhs (heq.ite hvar (const false))).of_enc_eq
  intro x
  simp only [frontierCopiedSourceBit, Function.comp_def, decide_eq_true_eq]

/-- The copied source's row-major payload, without its wire headers. -/
def frontierCopiedSource (r : ℕ) (p : SourcePayload) : List Bool :=
  let width := r * p.1 + 1
  (List.range ((r * p.2.1) * width)).map fun j =>
    frontierCopiedSourceBit r p (j / width) (j % width)

theorem frontierCopiedSource_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (frontierCopiedSource r)
      (encPair encUnary (encPair encUnary encBits)) encBits := by
  let source := encPair encUnary (encPair encUnary encBits)
  have hn := fst encUnary (encPair encUnary encBits)
  have hm := (snd encUnary (encPair encUnary encBits)).fst'
  have hw := unary_add' (unary_mul' (const r) hn) (const 1)
  have hc := unary_mul' (unary_mul' (const r) hm) hw
  have hp := fst source encUnary
  have hj := snd source encUnary
  have hwidth := hw.comp hp
  have hbit := (frontierCopiedSourceBit_computableInPolyTime r).comp
    ((hp.prod (unary_div' hj hwidth)).prod (unary_mod' hj hwidth))
  apply (mapToBitsWithInput (range.comp hc)
    (f := fun p j =>
      frontierCopiedSourceBit r p (j / (r * p.1 + 1)) (j % (r * p.1 + 1)))
    (by simpa only [Function.comp_def] using hbit)).of_enc_eq
  intro p
  rfl

open UniqueGames.DKKMS ExecutableSourceEncoding in
theorem frontierSourceBit_encoded (I : BundledThreeLin) (e : Fin I.m) (i : Fin (I.n + 1)) :
    frontierSourceBit (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I)) e.val i.val =
      if h : i.val < I.n then SourceEncoding.finsetBits (I.inst.vars e) ⟨i.val, h⟩
      else boolF2Equiv.symm (I.inst.rhs e) := by
  let q := sourceBitIndex e i
  have hq : q.val = e.val * (I.n + 1) + i.val := by
    simp [q, sourceBitIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [frontierSourceBit, ← hq]
  have hlen : q.val < (List.ofFn (encodeBundledThreeLinBits I)).length := by
    rw [List.length_ofFn]
    exact q.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp only [List.getElem_ofFn, Option.getD_some]
  change encodeBundledThreeLinBits I q = _
  simp only [q, encodeBundledThreeLinBits, sourceBitIndex, Equiv.symm_apply_apply]

open UniqueGames.DKKMS ExecutableSourceEncoding in
theorem frontierCopiedSource_eq_encode (r : ℕ) (I : BundledThreeLin) :
    frontierCopiedSource r (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I)) =
      List.ofFn (Raw.encodeSourceTable (Raw.disjointCopySourceTable r I)) := by
  apply List.ext_getElem
  · simp [frontierCopiedSource]
  · intro j hj hj'
    have hbound : j < (r * I.m) * (r * I.n + 1) := by simpa using hj'
    let e : Fin (r * I.m) := ⟨j / (r * I.n + 1),
      Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hbound)⟩
    let i : Fin (r * I.n + 1) := ⟨j % (r * I.n + 1), Nat.mod_lt _ (by omega)⟩
    have hm : 0 < I.m := by
      by_contra h
      have hz : I.m = 0 := by omega
      simp [hz] at hbound
    have he : e.val < r * I.m := e.isLt
    have hi : i.val < r * I.n + 1 := i.isLt
    simp only [frontierCopiedSource, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change frontierCopiedSourceBit r _ e.val i.val =
      Raw.encodeSourceTable (Raw.disjointCopySourceTable r I) ⟨j, hbound⟩
    simp only [Raw.encodeSourceTable, show j / (r * I.n + 1) = e.val from rfl,
      show j % (r * I.n + 1) = i.val from rfl, dite_eq_left he]
    by_cases hv : i.val < r * I.n
    · have hn : 0 < I.n := by
        by_contra h
        have hz : I.n = 0 := by omega
        simp [hz] at hv
      have hmod : i.val % I.n < I.n := Nat.mod_lt _ hn
      rw [dite_eq_left hv, frontierCopiedSourceBit,
        ite_eq_right (Nat.ne_of_lt hv : i.val ≠ r * I.n)]
      simp only [Raw.disjointCopySourceTable, finProdFinEquiv, Equiv.coe_fn_symm_mk, Fin.divNat,
        Fin.modNat, Fin.mk.injEq]
      by_cases hcopy : e.val / I.m = i.val / I.n
      · rw [ite_eq_left hcopy]
        rw [frontierSourceBit_encoded I ⟨e.val % I.m, Nat.mod_lt _ hm⟩
          ⟨i.val % I.n, Nat.lt_succ_of_lt hmod⟩]
        simp [hmod, hcopy, SourceEncoding.finsetBits]
      · simp [hcopy]
    · have hlast : i.val = r * I.n := by omega
      rw [dite_eq_right hv, frontierCopiedSourceBit, ite_eq_left hlast]
      have hb := frontierSourceBit_encoded I ⟨e.val % I.m, Nat.mod_lt _ hm⟩ (Fin.last I.n)
      simpa [Raw.disjointCopySourceTable, finProdFinEquiv, Fin.modNat] using hb

end UniqueGames.KMS.ComputationalEncoding
