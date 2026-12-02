import PCP.BGHSV05.EccStar.Program.Rank.EdgeCount
import PCP.BGHSV05.EccStar.Program.Rank.FrontierBoolean

/-! Binary computation of the complete fixed affine count for a Tanner edge prefix. -/

namespace PCP.BGHSV05

open Codes.Spielman PCP.DinurReingold Turing.MultiTapeTM
open scoped BigOperators

theorem signedPoly_strongRankCaseRhs {σ : Type} {e : σ ↪ List Bool}
    (a b : AffineForm) (qx qy sz sf tz tf : ℤ) (m : σ → ℤ)
    (low high : σ → Fin 4 → ℤ) (hm : SignedPoly e m)
    (hl : ∀ i, SignedPoly e (fun p => low p i)) (hh : ∀ i, SignedPoly e (fun p => high p i))
    (atom : EdgeRankAtom) :
    SignedPoly e (fun p => (strongRankCaseRows a b (m p) qx qy sz sf tz tf (low p) (high p) atom).2.2) := by
  have hsrc (i : Fin 4) : SignedPoly e (fun _ => (sourceAffineDigits sz sf i).2.2) :=
    SignedPoly.const _
  have htgt (i : Fin 4) :
      SignedPoly e (fun p => (endpointAffineDigits a b (m p) qx qy tz tf i).2.2) := by
    fin_cases i
    · exact (SignedPoly.const a.2.2).sub ((SignedPoly.const qx).mul hm)
    · exact (SignedPoly.const b.2.2).sub ((SignedPoly.const qy).mul hm)
    · exact SignedPoly.const tz
    · exact SignedPoly.const tf
  have hrow (u v : σ → AffineForm) (s : Bool) (hu : SignedPoly e (fun p => (u p).2.2))
      (hv : SignedPoly e (fun p => (v p).2.2)) :
      SignedPoly e (fun p => (affineComparisonRow (u p) (v p) s).2.2) :=
    (hv.sub hu).sub (SignedPoly.const (if s then 1 else 0))
  let A := fun _ : σ => sourceAffineDigits sz sf
  let B := fun p : σ => endpointAffineDigits a b (m p) qx qy tz tf
  let L := fun p : σ => constantAffineDigits (low p)
  let H := fun p : σ => constantAffineDigits (high p)
  rcases atom with i | ⟨g, i, rev⟩
  · fin_cases i
    · exact hrow (fun _ => (0, 0, 0)) (fun p => B p 0) false (SignedPoly.const 0) (htgt 0)
    · exact hrow (fun p => B p 0) (fun p => (0, 0, m p)) true (htgt 0) hm
    · exact hrow (fun _ => (0, 0, 0)) (fun p => B p 1) false (SignedPoly.const 0) (htgt 1)
    · exact hrow (fun p => B p 1) (fun p => (0, 0, m p)) true (htgt 1) hm
  · fin_cases g <;> cases rev
    · exact hrow (fun p => A p i) (fun p => B p i) false (hsrc i) (htgt i)
    · exact hrow (fun p => B p i) (fun p => A p i) false (htgt i) (hsrc i)
    · exact hrow (fun p => A p i) (fun p => L p i) false (hsrc i) (hl i)
    · exact hrow (fun p => L p i) (fun p => A p i) false (hl i) (hsrc i)
    · exact hrow (fun p => B p i) (fun p => H p i) false (htgt i) (hh i)
    · exact hrow (fun p => H p i) (fun p => B p i) false (hh i) (htgt i)

theorem signedPoly_strongRankCaseDoubleCount {σ : Type} {e : σ ↪ List Bool}
    (a b : AffineForm) (qx qy sz sf tz tf : ℤ) (m : σ → ℤ)
    (low high : σ → Fin 4 → ℤ) (hm : SignedPoly e m)
    (hl : ∀ i, SignedPoly e (fun p => low p i)) (hh : ∀ i, SignedPoly e (fun p => high p i)) :
    SignedPoly e (fun p => strongRankCaseDoubleCount a b (m p) qx qy sz sf tz tf (low p) (high p)) := by
  let fixed := strongRankCaseRows a b 0 0 0 0 0 0 0 (fun _ => 0) (fun _ => 0)
  let family : EdgeRankAtom → AffineRowFamily σ := fun atom =>
    ((fixed atom).1, (fixed atom).2.1, fun p =>
      (strongRankCaseRows a b (m p) qx qy sz sf tz tf (low p) (high p) atom).2.2)
  let hi := fun p => m p - 1
  have hhi : SignedPoly e hi := hm.sub (SignedPoly.const 1)
  have h := signedPoly_affineFamilyDoubleCount (strongRankCaseStride a b)
    (affineFamilyStride_pos fixed) family edgeRankAccept (fun _ => 0) hi (fun _ => 0) hi
    (SignedPoly.const 0) hhi (SignedPoly.const 0) hhi
    (signedPoly_strongRankCaseRhs a b qx qy sz sf tz tf m low high hm hl hh)
  refine h.of_eq fun p => ?_
  have hf : (fun i => affineRowFamilyAt (family i) p) =
      strongRankCaseRows a b (m p) qx qy sz sf tz tf (low p) (high p) := by
    funext atom
    have hs := strongRankCaseRows_slopes a b (m p) qx qy sz sf tz tf (low p) (high p) atom
    exact Prod.ext (congrArg Prod.fst hs).symm (Prod.ext (congrArg Prod.snd hs).symm rfl)
  rw [hf]
  rfl

noncomputable def strongRankPrefixDoubleCountDigits (m : ℤ) (low high : Fin 4 → ℤ) : ℤ :=
  ∑ p : StrongRankFixedData,
    let h := p.1
    let z := p.2.1
    let f := p.2.2
    let a := strongIncrementAffineData h
    ∑ q ∈ (affineRowQuotients a.1).product (affineRowQuotients a.2.1),
      strongRankCaseDoubleCount a.1 a.2.1 m q.1 q.2 z.val (strongFiberKey f)
        (z + a.2.2).val (strongFiberKey (f + h.val)) low high

theorem strongRankPrefixDoubleCountDigits_eq {m : ℕ} (low high : MGGLift.LVtx m × StrongFiber) :
    strongRankPrefixDoubleCountDigits m (strongRankVertexDigits low) (strongRankVertexDigits high) =
      strongRankPrefixDoubleCount low high := rfl

theorem signedPoly_strongRankPrefixDoubleCountDigits {σ : Type} {e : σ ↪ List Bool}
    (m : σ → ℤ) (low high : σ → Fin 4 → ℤ) (hm : SignedPoly e m)
    (hl : ∀ i, SignedPoly e (fun p => low p i)) (hh : ∀ i, SignedPoly e (fun p => high p i)) :
    SignedPoly e (fun p => strongRankPrefixDoubleCountDigits (m p) (low p) (high p)) := by
  unfold strongRankPrefixDoubleCountDigits
  refine SignedPoly.sum Finset.univ _ (fun p _ => ?_)
  dsimp only
  refine SignedPoly.sum _ _ (fun q _ => ?_)
  exact signedPoly_strongRankCaseDoubleCount _ _ _ _ _ _ _ _ m low high hm hl hh

end PCP.BGHSV05
