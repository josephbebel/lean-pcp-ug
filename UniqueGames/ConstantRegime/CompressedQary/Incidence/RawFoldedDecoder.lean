import UniqueGames.ConstantRegime.CompressedQary.Incidence.TableEquiv

/-!
# Raw folded incidence table decoder

The route-2 local decoder is proved for folded `LongCodeFunc` tables.  The incidence sampler's
native table labels are functions on `SmallQuery q r`.  This file transports the folded decoder
across the coordinate equivalence from `...IncidenceTableEquiv`, keeping foldedness explicit as a
subtype of the native raw table-label space.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace SmallLocalPairListDecoder

variable {A Table Table' Edge : Type*} [Fintype A] [DecidableEq A]

/-- Pull a pair-list decoder back along an equivalence of table representations. -/
def pullbackTableEquiv
    (D : SmallLocalPairListDecoder A Table Edge) (e : Table' ≃ Table) :
    SmallLocalPairListDecoder A Table' Edge where
  M := D.M
  M_pos := D.M_pos
  tau := D.tau
  tau_nonneg := D.tau_nonneg
  tau_lt_one := D.tau_lt_one
  decode := fun t => D.decode (e t)
  decode_card := fun t => D.decode_card (e t)
  theta := D.theta
  localValue := fun c t0 t1 => D.localValue c (e t0) (e t1)
  localValue_nonneg := fun c t0 t1 => D.localValue_nonneg c (e t0) (e t1)
  localValue_le_one := fun c t0 t1 => D.localValue_le_one c (e t0) (e t1)
  sound := fun c t0 t1 => D.sound c (e t0) (e t1)

@[simp]
theorem pullbackTableEquiv_tau
    (D : SmallLocalPairListDecoder A Table Edge) (e : Table' ≃ Table) :
    (D.pullbackTableEquiv e).tau = D.tau :=
  rfl

@[simp]
theorem pullbackTableEquiv_decode
    (D : SmallLocalPairListDecoder A Table Edge) (e : Table' ≃ Table) (t : Table') :
    (D.pullbackTableEquiv e).decode t = D.decode (e t) :=
  rfl

@[simp]
theorem pullbackTableEquiv_localValue
    (D : SmallLocalPairListDecoder A Table Edge) (e : Table' ≃ Table)
    (c : Edge) (t0 t1 : Table') :
    (D.pullbackTableEquiv e).localValue c t0 t1 = D.localValue c (e t0) (e t1) :=
  rfl

theorem compressedValue_pullbackTableEquiv
    {Patch : Type*} [Fintype Edge]
    (D : SmallLocalPairListDecoder A Table Edge) (e : Table' ≃ Table)
    (w : Edge → NNReal) (left right : Edge → Patch) (ℓ : Patch → Table') :
    (D.pullbackTableEquiv e).compressedValue w left right ℓ =
      D.compressedValue w left right (fun v => e (ℓ v)) := by
  rfl

end SmallLocalPairListDecoder

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Native raw incidence table labels whose transported long-code table is folded. -/
abbrev FoldedIncidenceTableLabel
    (ιA : SmallLabelSpace q r ≃ Fin R) :=
  {t : AffineProjectionIncidenceTableLabel q r //
    LongCodeFolded (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t)}

/-- Folded raw incidence tables are equivalent to folded long-code tables. -/
def foldedIncidenceTableLabelEquiv
    (ιA : SmallLabelSpace q r ≃ Fin R) :
    FoldedIncidenceTableLabel (q := q) (r := r) ιA ≃ FoldedLongCodeTable q R where
  toFun t := ⟨incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t.1, t.2⟩
  invFun F :=
    ⟨(incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA).symm F.1, by
      simpa using F.2⟩
  left_inv t := by
    apply Subtype.ext
    simp
  right_inv F := by
    apply Subtype.ext
    simp

@[simp]
theorem foldedIncidenceTableLabelEquiv_apply
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (t : FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA t =
      ⟨incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t.1, t.2⟩ :=
  rfl

@[simp]
theorem foldedIncidenceTableLabelEquiv_symm_apply_coe
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (F : FoldedLongCodeTable q R) :
    ((foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA).symm F).1 =
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA).symm F.1 :=
  rfl

/-- The route-2 incidence decoder transported to native folded raw table labels. -/
def incidenceRawFoldedCrossPairListDecoder
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ) :
    SmallLocalPairListDecoder
      (SmallLabelSpace q r)
      (FoldedIncidenceTableLabel (q := q) (r := r) ιA)
      (AffineProjectionIncidenceCompressedEdge G r) :=
  SmallLocalPairListDecoder.pullbackTableEquiv
    (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
    (foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA)

theorem incidenceRawFoldedCrossPairListDecoder_compressedValue_eq
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    SmallLocalPairListDecoder.compressedValue
        (incidenceRawFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
        (uniformWeight (G := G) (r := r))
        leftVertex
        rightVertex
        ℓ
      =
    SmallLocalPairListDecoder.compressedValue
        (incidenceFoldedCrossPairListDecoder (G := G) (r := r) ιA hρ0 hρ1 Dcross)
        (uniformWeight (G := G) (r := r))
        leftVertex
        rightVertex
        (fun v => foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA (ℓ v)) := by
  rfl

/-- Honest native folded raw table labels induced by affine-projection outer labels. -/
def incidenceRawFoldedHonestLabeling
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    AffineProjectionIncidenceVertex G r →
      FoldedIncidenceTableLabel (q := q) (r := r) ιA :=
  fun v =>
    ⟨incidenceRawHonestTableLabeling (G := G) (r := r) ιA labU labV v,
      incidenceRawHonestTableLabeling_folded (G := G) (r := r) ιA labU labV v⟩

theorem foldedIncidenceTableLabelEquiv_rawHonest
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (v : AffineProjectionIncidenceVertex G r) :
    foldedIncidenceTableLabelEquiv (q := q) (r := r) ιA
        (incidenceRawFoldedHonestLabeling (G := G) (r := r) ιA labU labV v)
      =
    incidenceFoldedHonestLabeling (G := G) (r := r) ιA labU labV v := by
  apply Subtype.ext
  exact incidenceRawHonestTableLabeling_toLongCode_eq (G := G) (r := r) ιA labU labV v

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
