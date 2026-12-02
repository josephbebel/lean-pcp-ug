import UniqueGames.ConstantRegime.ShortCodeUG.GameInt
import UniqueGames.LongCode.Averaging
import Games.Unique.ConstraintList

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Basic

Integer-weighted Unique-Games packaging of the shortcode verifier.

Under the kernel parameter restriction `0 ≤ ρ ≤ 1`, the denominator-cleared shortcode verifier
induces a finite Unique-Games instance with integer edge weights on the full verifier sample space.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Normalize a long-code point to the compressed shortcode model by fixing coordinate `0` to `0`
and then dropping that coordinate. -/
def longCodePointToShortCode
    {q n : ℕ} [NeZero q] :
    LongCodePoint q (n + 1) → LongCodeShortCode q n :=
  fun x => longCodeCanonicalSliceToShortCode (q := q) (longCodeNormalizePoint x)

/-- Shortcode vertex type for the verifier UG package. -/
abbrev LongCodeShortCodeVertex
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D) :=
  G.V × LongCodeShortCode q n

/-- Left shortcode endpoint of one verifier sample. -/
def longCodeVerifierShortCodeConstraintLhs
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (u : G.U) (x : LongCodePoint q (n + 1)) (kk : Fin D × Fin D) :
    LongCodeShortCodeVertex (q := q) (n := n) G :=
  (G.edgeVertex u kk.1,
    longCodePointToShortCode (q := q)
      (longCodePermutePoint (q := q) (R := n + 1) (G.edgePerm u kk.1) x))

/-- Right shortcode endpoint of one verifier sample. -/
def longCodeVerifierShortCodeConstraintRhs
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (u : G.U) (y : LongCodePoint q (n + 1)) (kk : Fin D × Fin D) :
    LongCodeShortCodeVertex (q := q) (n := n) G :=
  (G.edgeVertex u kk.2,
    longCodePointToShortCode (q := q)
      (longCodePermutePoint (q := q) (R := n + 1) (G.edgePerm u kk.2) y))

/-- Shortcode-label formulation of the sampled verifier constraint. -/
def longCodeVerifierShortCodeConstraintAccepts
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G)
    (u : G.U) (x y : LongCodePoint q (n + 1)) (kk : Fin D × Fin D) : Prop :=
  L (G.edgeVertex u kk.1)
      (longCodePointToShortCode (q := q)
        (longCodePermutePoint (q := q) (R := n + 1) (G.edgePerm u kk.1) x))
    =
  L (G.edgeVertex u kk.2)
      (longCodePointToShortCode (q := q)
        (longCodePermutePoint (q := q) (R := n + 1) (G.edgePerm u kk.2) y))
      + longCodeVerifierConstraintOffset (q := q) (R := n + 1) G u x y kk

theorem longCodeShortCodeLabelFamilyToQuotientLabelFamily_apply_mk
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G)
    (v : G.V) (x : LongCodePoint q (n + 1)) :
    longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L v
        (Quotient.mk (longCodeConstShiftSetoid q (n + 1)) x)
      =
    L v (longCodePointToShortCode (q := q) x) := by
  rfl

theorem longCodeVerifierShortCodeConstraintAccepts_iff
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G)
    (u : G.U) (x y : LongCodePoint q (n + 1)) (kk : Fin D × Fin D) :
    longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk
      ↔
    longCodeVerifierConstraintAccepts (q := q) (R := n + 1) G
      (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L)
      u x y kk := by
  simp [longCodeVerifierShortCodeConstraintAccepts, longCodeVerifierConstraintAccepts,
    longCodeShortCodeLabelFamilyToQuotientLabelFamily_apply_mk]

/-- Number of ordered edge pairs accepted by the shortcode formulation for a fixed `(u,x,y)`. -/
def longCodeVerifierShortCodeConstraintCount
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G)
    (u : G.U) (x y : LongCodePoint q (n + 1)) : ℕ := by
  classical
  exact
    (Finset.univ.filter
      (fun kk : Fin D × Fin D =>
        longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk)).card

theorem longCodeVerifierShortCodeConstraintCount_eq
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G)
    (u : G.U) (x y : LongCodePoint q (n + 1)) :
    longCodeVerifierShortCodeConstraintCount (q := q) (n := n) G L u x y
      =
    longCodeVerifierConstraintCount (q := q) (R := n + 1) G
      (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L) u x y := by
  unfold longCodeVerifierShortCodeConstraintCount longCodeVerifierConstraintCount
  apply congrArg Finset.card
  ext kk
  simp [longCodeVerifierShortCodeConstraintAccepts_iff]

theorem longCodeVerifierTripleWeightRat_nonneg_of_unitInterval
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (x y : LongCodePoint q (n + 1)) :
    0 ≤ longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y := by
  have hρr : (0 : ℝ) ≤ (ρ : ℝ) ∧ (ρ : ℝ) ≤ 1 := by
    exact_mod_cast hρ
  have hreal :
      0 ≤ ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y : ℚ) : ℝ) := by
    rw [longCodeVerifierTripleWeightRat_cast]
    have hkernel : 0 ≤ longCodeKernel (q := q) (R := n + 1) (ρ : ℝ) x y :=
      longCodeKernel_nonneg_of_unitInterval (q := q) (R := n + 1) hρr x y
    have hU : 0 ≤ ((Fintype.card G.U : ℝ)⁻¹) := by positivity
    have hX : 0 ≤ ((Fintype.card (LongCodePoint q (n + 1)) : ℝ)⁻¹) := by positivity
    have hK : 0 ≤ ((Fintype.card (Fin D × Fin D) : ℝ)⁻¹) := by positivity
    simpa [mul_assoc] using
      mul_nonneg (mul_nonneg hkernel hU) (mul_nonneg hX hK)
  exact Rat.cast_nonneg.mp hreal

theorem longCodeVerifierTripleMultiplicityInt_nonneg_of_unitInterval
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (x y : LongCodePoint q (n + 1)) :
    0 ≤ longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y := by
  have hq :
      0 ≤ ((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y : ℤ) : ℚ) := by
    rw [longCodeVerifierTripleMultiplicityInt_cast]
    exact mul_nonneg
      (by exact_mod_cast Nat.zero_le _)
      (longCodeVerifierTripleWeightRat_nonneg_of_unitInterval (q := q) (n := n) G hρ x y)
  exact_mod_cast hq

/-- Natural multiplicity of one `(x,y)` shortcode verifier sample after denominator clearing. -/
def longCodeVerifierTripleMultiplicityNat
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) (x y : LongCodePoint q (n + 1)) : ℕ :=
  Int.toNat (longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y)

theorem longCodeVerifierTripleMultiplicityNat_cast_of_unitInterval
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (x y : LongCodePoint q (n + 1)) :
    ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℚ)
      =
    (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) *
      longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y := by
  have hnonneg :
      0 ≤ longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y :=
    longCodeVerifierTripleMultiplicityInt_nonneg_of_unitInterval
      (q := q) (n := n) G hρ x y
  have hcast :
      ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℚ)
        =
      ((longCodeVerifierTripleMultiplicityInt (q := q) (n := n) G ρ x y : ℤ) : ℚ) := by
    unfold longCodeVerifierTripleMultiplicityNat
    exact_mod_cast (Int.toNat_of_nonneg hnonneg)
  rw [hcast]
  exact longCodeVerifierTripleMultiplicityInt_cast (q := q) (n := n) G ρ x y

/-- Accessors for the full verifier sample tuple. -/
def longCodeVerifierSampleU
    {q n D : ℕ} [NeZero q] {G : LongCodeOuter (n + 1) D}
    (s : LongCodeVerifierSample (q := q) G) : G.U :=
  s.1

def longCodeVerifierSampleX
    {q n D : ℕ} [NeZero q] {G : LongCodeOuter (n + 1) D}
    (s : LongCodeVerifierSample (q := q) G) : LongCodePoint q (n + 1) :=
  s.2.1

def longCodeVerifierSampleY
    {q n D : ℕ} [NeZero q] {G : LongCodeOuter (n + 1) D}
    (s : LongCodeVerifierSample (q := q) G) : LongCodePoint q (n + 1) :=
  s.2.2.1

def longCodeVerifierSampleKK
    {q n D : ℕ} [NeZero q] {G : LongCodeOuter (n + 1) D}
    (s : LongCodeVerifierSample (q := q) G) : Fin D × Fin D :=
  s.2.2.2

/-- Labeling of shortcode vertices determined by a vertex-wise shortcode label family. -/
def longCodeShortCodeVertexLabeling
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    LongCodeShortCodeVertex (q := q) (n := n) G → LongCodeValue q
  | (v, z) => L v z

/-- Convert an arbitrary shortcode `Games.Unique.UG` vertex labeling back to the equivalent vertex-wise
shortcode-label family. -/
def longCodeShortCodeLabelFamilyOfVertexLabeling
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ℓ : LongCodeShortCodeVertex (q := q) (n := n) G → LongCodeValue q) :
    LongCodeShortCodeLabelFamily (q := q) (n := n) G :=
  fun v z => ℓ (v, z)

@[simp]
theorem longCodeShortCodeVertexLabeling_ofVertexLabeling
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ℓ : LongCodeShortCodeVertex (q := q) (n := n) G → LongCodeValue q) :
    longCodeShortCodeVertexLabeling (q := q) (n := n) G
        (longCodeShortCodeLabelFamilyOfVertexLabeling (q := q) (n := n) G ℓ)
      =
    ℓ := by
  funext p
  cases p
  rfl

/-- Translation constraint on shortcode labels attached to one verifier sample. -/
def longCodeVerifierShortCodeUGConstraint
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (s : LongCodeVerifierSample (q := q) G) :
    Games.Unique.UGConstraint
      (LongCodeShortCodeVertex (q := q) (n := n) G) (LongCodeValue q) where
  u := longCodeVerifierShortCodeConstraintRhs (q := q) (n := n) G
    (longCodeVerifierSampleU s) (longCodeVerifierSampleY s) (longCodeVerifierSampleKK s)
  v := longCodeVerifierShortCodeConstraintLhs (q := q) (n := n) G
    (longCodeVerifierSampleU s) (longCodeVerifierSampleX s) (longCodeVerifierSampleKK s)
  pi := Equiv.addRight
    (longCodeVerifierConstraintOffset (q := q) (R := n + 1) G
      (longCodeVerifierSampleU s) (longCodeVerifierSampleX s)
      (longCodeVerifierSampleY s) (longCodeVerifierSampleKK s))

theorem longCodeVerifierShortCodeUGConstraint_sat_iff
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G)
    (s : LongCodeVerifierSample (q := q) G) :
    (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).sat
        (longCodeShortCodeVertexLabeling (q := q) (n := n) G L)
      ↔
    longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L
      (longCodeVerifierSampleU s) (longCodeVerifierSampleX s)
      (longCodeVerifierSampleY s) (longCodeVerifierSampleKK s) := by
  rcases s with ⟨u, x, y, kk⟩
  simp [Games.Unique.UGConstraint.sat, longCodeVerifierShortCodeUGConstraint,
    longCodeShortCodeVertexLabeling, longCodeVerifierShortCodeConstraintAccepts,
    longCodeVerifierShortCodeConstraintLhs, longCodeVerifierShortCodeConstraintRhs,
    longCodeVerifierSampleU, longCodeVerifierSampleX, longCodeVerifierSampleY,
    longCodeVerifierSampleKK, eq_comm]

/-- Integer-weighted shortcode verifier as a finite Unique-Games instance. -/
def longCodeShortCodeUG
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) :
    Games.Unique.UG
      (LongCodeShortCodeVertex (q := q) (n := n) G)
      (LongCodeValue q)
      (LongCodeVerifierSample (q := q) G) where
  src := fun s => (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).u
  tgt := fun s => (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).v
  π := fun s => (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).pi
  w := fun s =>
    longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ
      (longCodeVerifierSampleX s) (longCodeVerifierSampleY s)

end

end UniqueGames.ConstantRegime
