import UniqueGames.KMS.Encoding.FrontierCopySource
import UniqueGames.KMS.Encoding.VariableMajor

/-! Compile disjoint source copies in variable-major column order. -/

namespace UniqueGames.KMS.ComputationalEncoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Read one cell of the disjoint copies of the source, in variable-major order, including its right-hand-side column. -/
def frontierVariableMajorSourceBit (r : ℕ) (p : SourcePayload) (e i : ℕ) : Bool :=
  if i = p.1 * r then frontierSourceBit p (e % p.2.1) p.1
  else if e / p.2.1 = i % r then frontierSourceBit p (e % p.2.1) (i / r)
  else false

theorem frontierVariableMajorSourceBit_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × ℕ) × ℕ => frontierVariableMajorSourceBit r x.1.1 x.1.2 x.2)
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
  have hvar := frontierSourceBit_computableInPolyTime.comp (hrow.prod (unary_div' hi (const r)))
  have heq := unary_eq' (unary_div' he hm) (unary_mod' hi (const r))
  have hlast := unary_eq' hi (unary_mul' hn (const r))
  apply (hlast.ite hrhs (heq.ite hvar (const false))).of_enc_eq
  intro x
  simp only [frontierVariableMajorSourceBit, Function.comp_def, decide_eq_true_eq]

/-- The source payload with variable-major columns and the original equation order. -/
def frontierVariableMajorSource (r : ℕ) (p : SourcePayload) : List Bool :=
  let width := p.1 * r + 1
  (List.range ((r * p.2.1) * width)).map fun j =>
    frontierVariableMajorSourceBit r p (j / width) (j % width)

theorem frontierVariableMajorSource_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (frontierVariableMajorSource r)
      (encPair encUnary (encPair encUnary encBits)) encBits := by
  let source := encPair encUnary (encPair encUnary encBits)
  have hn := fst encUnary (encPair encUnary encBits)
  have hm := (snd encUnary (encPair encUnary encBits)).fst'
  have hw := unary_add' (unary_mul' hn (const r)) (const 1)
  have hc := unary_mul' (unary_mul' (const r) hm) hw
  have hp := fst source encUnary
  have hj := snd source encUnary
  have hwidth := hw.comp hp
  have hbit := (frontierVariableMajorSourceBit_computableInPolyTime r).comp
    ((hp.prod (unary_div' hj hwidth)).prod (unary_mod' hj hwidth))
  apply (mapToBitsWithInput (range.comp hc)
    (f := fun p j =>
      frontierVariableMajorSourceBit r p (j / (p.1 * r + 1)) (j % (p.1 * r + 1)))
    (by simpa only [Function.comp_def] using hbit)).of_enc_eq
  intro p
  rfl

open UniqueGames.DKKMS ExecutableSourceEncoding in
theorem frontierVariableMajorSource_eq_encode (r : ℕ) (I : BundledThreeLin) :
    frontierVariableMajorSource r (I.n, I.m, List.ofFn (encodeBundledThreeLinBits I)) =
      List.ofFn (Raw.encodeSourceTable (Raw.disjointCopySourceTableVariableMajor r I)) := by
  apply List.ext_getElem
  · simp [frontierVariableMajorSource]
  · intro j hj hj'
    have hbound : j < (r * I.m) * (I.n * r + 1) := by simpa using hj'
    let e : Fin (r * I.m) := ⟨j / (I.n * r + 1),
      Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hbound)⟩
    let i : Fin (I.n * r + 1) := ⟨j % (I.n * r + 1), Nat.mod_lt _ (by omega)⟩
    have hm : 0 < I.m := by
      by_contra h
      have hz : I.m = 0 := by omega
      simp [hz] at hbound
    have he : e.val < r * I.m := e.isLt
    have hi : i.val < I.n * r + 1 := i.isLt
    simp only [frontierVariableMajorSource, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change frontierVariableMajorSourceBit r _ e.val i.val =
      Raw.encodeSourceTable (Raw.disjointCopySourceTableVariableMajor r I) ⟨j, hbound⟩
    simp only [Raw.encodeSourceTable, show j / (I.n * r + 1) = e.val from rfl,
      show j % (I.n * r + 1) = i.val from rfl, dite_eq_left he]
    by_cases hv : i.val < I.n * r
    · have hmod : i.val / r < I.n :=
        Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hv)
      rw [dite_eq_left hv, frontierVariableMajorSourceBit,
        ite_eq_right (Nat.ne_of_lt hv : i.val ≠ I.n * r)]
      simp only [Raw.disjointCopySourceTableVariableMajor, finProdFinEquiv, Equiv.coe_fn_symm_mk, Fin.divNat,
        Fin.modNat, Fin.mk.injEq]
      by_cases hcopy : e.val / I.m = i.val % r
      · rw [ite_eq_left hcopy]
        rw [frontierSourceBit_encoded I ⟨e.val % I.m, Nat.mod_lt _ hm⟩
          ⟨i.val / r, Nat.lt_succ_of_lt hmod⟩]
        simp [hmod, hcopy, SourceEncoding.finsetBits]
      · simp [hcopy]
    · have hlast : i.val = I.n * r := by omega
      rw [dite_eq_right hv, frontierVariableMajorSourceBit, ite_eq_left hlast]
      have hb := frontierSourceBit_encoded I ⟨e.val % I.m, Nat.mod_lt _ hm⟩ (Fin.last I.n)
      simpa [Raw.disjointCopySourceTableVariableMajor, finProdFinEquiv, Fin.modNat] using hb

end UniqueGames.KMS.ComputationalEncoding
