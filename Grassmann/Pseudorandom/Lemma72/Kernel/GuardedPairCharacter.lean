import Grassmann.Pseudorandom.Lemma72.Disintegration.SourceCoordinateIdentity

/-!
# Guarded pair characters in the proof of Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The *live* coordinates are the §7 variables
`K₁, …, K₄` on which the restrictions are Fourier-expanded, the *static* ones are the remaining
coordinates, held fixed. A product of two indicator "guards"
`[firstLive = target] · [secondLive = target]` times two static characters is written, by
character orthogonality, as a double average over two independent live assignments that share
the static assignment (`liveGuards_mul_staticPairCharacter`). For two sources of one paper row
(one matrix `M_s`), the characters in that average are then rewritten in form-(18) coordinates
(`semanticLiveGuards_mul_staticPairCharacter`); "semantic" coordinates are those of basis (26),
"raw" ones those of form (18).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/-- For an orthogonal pairing `B`, the product of the indicators
`[firstLive = target]` and `[secondLive = target]` with the static characters
`χ_{firstStatic}(static) · χ_{secondStatic}(static)` equals the average over two independent live
assignments `a₁ a₂` of the full characters at `(static, a₁)` and `(static, a₂)` times
`χ_target(a₁ + a₂)`. -/
theorem liveGuards_mul_staticPairCharacter
    {Static : Type u} {Live : Type u} {V : Type v}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstStatic secondStatic : Static → V)
    (firstLive secondLive target : Live → V)
    (static : Static → V) :
    ((if firstLive = target then 1 else 0) *
        (if secondLive = target then 1 else 0)) *
          (hCharacter B firstStatic static *
            hCharacter B secondStatic static) =
      Probability.avg (fun firstAssignment : Live → V =>
        Probability.avg (fun secondAssignment : Live → V =>
          hCharacter B (Sum.elim firstStatic firstLive)
              (Sum.elim static firstAssignment) *
            hCharacter B (Sum.elim secondStatic secondLive)
              (Sum.elim static secondAssignment) *
            hCharacter B target
              (firstAssignment + secondAssignment))) := by
  classical
  have hfirst :
      Probability.avg (fun assignment : Live → V =>
        hCharacter B firstLive assignment *
          hCharacter B target assignment) =
        if firstLive = target then 1 else 0 :=
    avg_hCharacter_mul_eq_if_eq B hB firstLive target
  have hsecond :
      Probability.avg (fun assignment : Live → V =>
        hCharacter B secondLive assignment *
          hCharacter B target assignment) =
        if secondLive = target then 1 else 0 :=
    avg_hCharacter_mul_eq_if_eq B hB secondLive target
  have htarget (firstAssignment secondAssignment : Live → V) :
      hCharacter B target (firstAssignment + secondAssignment) =
        hCharacter B target firstAssignment *
          hCharacter B target secondAssignment := by
    change hCharacter B target
        (fun coordinate => firstAssignment coordinate +
          secondAssignment coordinate) = _
    exact hCharacter_add_right B target firstAssignment secondAssignment
  simp_rw [hCharacter_sumElim, htarget]
  simp only [Sum.elim_inl, Sum.elim_inr]
  symm
  calc
    _ = Probability.avg (fun firstAssignment : Live → V =>
        Probability.avg (fun secondAssignment : Live → V =>
          (hCharacter B firstStatic static *
              hCharacter B secondStatic static) *
            (hCharacter B firstLive firstAssignment *
              hCharacter B target firstAssignment) *
            (hCharacter B secondLive secondAssignment *
              hCharacter B target secondAssignment))) := by
      apply congrArg Probability.avg
      funext firstAssignment
      apply congrArg Probability.avg
      funext secondAssignment
      ring
    _ = (hCharacter B firstStatic static *
          hCharacter B secondStatic static) *
        (Probability.avg (fun firstAssignment : Live → V =>
            hCharacter B firstLive firstAssignment *
              hCharacter B target firstAssignment) *
          Probability.avg (fun secondAssignment : Live → V =>
            hCharacter B secondLive secondAssignment *
              hCharacter B target secondAssignment)) := by
      rw [avg_avg_mul_separable]
      rw [Probability.avg_mul_left]
      ring
    _ = _ := by
      rw [hfirst, hsecond]
      ring

/-- The raw form-(18) source character evaluated at the assignment obtained
from semantic basis-(26) coordinates. -/
noncomputable def MainTheorem.Eq30.form18SourceCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (source : Fin idx.1 → V)
    (assignment : data.source.simultaneousSplitIndex A → V) : ℝ :=
  hCharacter B
    (fun coordinate =>
      Sum.elim
        (termOneD1RowSourceStaticFrequency data s source)
        (termOneD1RowSourceLiveFrequency data s source)
        (termOneReprSplit data coordinate))
    (tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap assignment)

/-- The two-source live-assignment average produced by coupling a target
character to the two transported form-(18) source characters. -/
noncomputable def MainTheorem.Eq30.guardedRowPairAverage
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (first second : Fin idx.1 → V)
    (target : data.source.simultaneousLiveIndex → V)
    (static : data.source.simultaneousStaticIndex A → V) : ℝ :=
  Probability.avg
    (fun firstLive : data.source.simultaneousLiveIndex → V =>
      Probability.avg
        (fun secondLive : data.source.simultaneousLiveIndex → V =>
          MainTheorem.Eq30.form18SourceCharacter
                data hnormal B s first (Sum.elim static firstLive) *
              MainTheorem.Eq30.form18SourceCharacter
                data hnormal B s second (Sum.elim static secondLive) *
            hCharacter B target (firstLive + secondLive)))

/-- For two sources `first`, `second` of paper row `s`, the product of the two live-frequency
guards with the two static characters equals `guardedRowPairAverage`, the double live average of
the form-(18) source characters coupled to the target character. -/
theorem MainTheorem.Eq30.semanticLiveGuards_mul_staticPairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (s : Fin 4) (first second : Fin idx.1 → V)
    (target : data.source.simultaneousLiveIndex → V)
    (static : data.source.simultaneousStaticIndex A → V) :
    ((if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) s first = target then 1 else 0) *
      (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) s second = target then 1 else 0)) *
        (hCharacter B
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data
              (data.paperRows hnormal) s first) static *
          hCharacter B
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data
              (data.paperRows hnormal) s second) static) =
      MainTheorem.Eq30.guardedRowPairAverage
        data hnormal B s first second target static := by
  unfold MainTheorem.Eq30.guardedRowPairAverage
  rw [liveGuards_mul_staticPairCharacter B hB
    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) s first)
    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) s second)
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) s first)
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) s second)
    target static]
  apply congrArg Probability.avg
  funext firstLive
  apply congrArg Probability.avg
  funext secondLive
  unfold MainTheorem.Eq30.form18SourceCharacter
  rw [← MainTheorem.Eq30.semanticSourceCharacter_eq_rawCharacter
    data hnormal B s first (Sum.elim static firstLive)]
  rw [← MainTheorem.Eq30.semanticSourceCharacter_eq_rawCharacter
    data hnormal B s second (Sum.elim static secondLive)]

end Grassmann.Pseudorandom
