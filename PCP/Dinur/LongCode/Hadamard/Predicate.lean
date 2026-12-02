import PCP.Dinur.LongCode.Hadamard.Encoding

/-!
# Hadamard-source robustized predicates for Dinur §7

`PCP.Dinur.LongCode.Encoding` robustizes a source edge using one-hot endpoint bits, whose
distance floor shrinks with the source alphabet.  This file gives the constant-distance
version for §7 of Dinur, *The PCP theorem by gap amplification*: each endpoint value is
represented by its Hadamard codeword, and the edge predicate `hadPsiE` accepts exactly the
paired Hadamard codewords of satisfying source pairs.

The main theorem is `hadPsiE_far_of_decode_fail`: if nearest-Hadamard decoding of the paired
source block `σ` fails the source relation, then every satisfying `hadPsiE` point is at
`rdistBits` distance at least `1/8` from `σ`.  This is the distance `δ` used in
Proposition 7.3's modified long-code soundness theorem.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The long-code dimension for a paired Hadamard source block. -/
abbrev sHadE (S : Type*) [Fintype S] [DecidableEq S] : ℕ :=
  Fintype.card (HadPairCoord S)

/-- A fixed equivalence between paired Hadamard coordinates and `Fin (sHadE S)`.
It is used only to present the predicate to the long-code development,
which is indexed by `Fin s`. -/
noncomputable def hadCoordEquiv (S : Type*) [Fintype S] [DecidableEq S] :
    HadPairCoord S ≃ Fin (sHadE S) :=
  Fintype.equivFin (HadPairCoord S)

/-- Unpack a `Fin (sHadE S)` Boolean vector into its semantic paired-Hadamard
coordinate function. -/
noncomputable def hadUnpack (a : Fin (sHadE S) → Bool) : HadPairCoord S → Bool :=
  fun c => a (hadCoordEquiv S c)

/-- Pack a semantic paired-Hadamard coordinate function as a `Fin (sHadE S)`
Boolean vector. -/
noncomputable def hadPack (σ : HadPairCoord S → Bool) : Fin (sHadE S) → Bool :=
  fun i => σ ((hadCoordEquiv S).symm i)

theorem hadUnpack_hadPack (σ : HadPairCoord S → Bool) :
    hadUnpack (hadPack σ) = σ := by
  funext c
  simp [hadUnpack, hadPack, hadCoordEquiv]

theorem hadPack_hadUnpack (a : Fin (sHadE S) → Bool) :
    hadPack (hadUnpack a) = a := by
  funext i
  simp [hadUnpack, hadPack, hadCoordEquiv]

/-- The Hadamard-source robustized edge predicate: accept exactly paired
Hadamard encodings of satisfying source pairs. -/
noncomputable def hadPsiE (rel : Finset (S × S)) : LongCodeInput (sHadE S) := by
  classical
  exact fun a => decide (∃ p ∈ rel, hadUnpack a = hadPairEnc p)

/-- A packed satisfying pair satisfies `hadPsiE`. -/
theorem hadPsiE_hadPack_pair (rel : Finset (S × S)) {p : S × S} (hp : p ∈ rel) :
    hadPsiE rel (hadPack (hadPairEnc p)) = true := by
  classical
  simp only [hadPsiE, decide_eq_true_eq, hadUnpack_hadPack]
  exact ⟨p, hp, rfl⟩

/-- `hadPsiE` is satisfiable exactly when the source relation is nonempty. -/
theorem hadPsiE_sat_iff (rel : Finset (S × S)) :
    (∃ a : Fin (sHadE S) → Bool, hadPsiE rel a = true) ↔ rel.Nonempty := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    simp only [hadPsiE, decide_eq_true_eq] at ha
    obtain ⟨p, hp, _⟩ := ha
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨hadPack (hadPairEnc p), hadPsiE_hadPack_pair rel hp⟩

/-- Bad-coordinate subtypes are equivalent under the fixed coordinate
equivalence. -/
noncomputable def hadBadCoordEquiv (σ τ : HadPairCoord S → Bool) :
    {i : Fin (sHadE S) // hadPack σ i ≠ hadPack τ i} ≃
      {c : HadPairCoord S // σ c ≠ τ c} where
  toFun i := ⟨(hadCoordEquiv S).symm i.1, by
    simpa [hadPack] using i.2⟩
  invFun c := ⟨hadCoordEquiv S c.1, by
    simpa [hadPack] using c.2⟩
  left_inv i := by
    ext
    simp [hadCoordEquiv]
  right_inv c := by
    ext
    simp [hadCoordEquiv]

/-- Packing paired-Hadamard coordinate functions preserves the relative Hamming
distance, translating `boolDist` into the `rdistBits` metric used by the
long-code soundness theorem. -/
theorem rdistBits_hadPack (σ τ : HadPairCoord S → Bool) :
    rdistBits (hadPack σ) (hadPack τ) = boolDist σ τ := by
  classical
  unfold rdistBits boolDist
  have hleft :
      Fintype.card {i : Fin (sHadE S) // hadPack σ i ≠ hadPack τ i} =
        (Finset.univ.filter (fun i : Fin (sHadE S) => hadPack σ i ≠ hadPack τ i)).card :=
    Fintype.card_of_subtype _ (by intro i; simp)
  have hright :
      Fintype.card {c : HadPairCoord S // σ c ≠ τ c} =
        (Finset.univ.filter (fun c : HadPairCoord S => σ c ≠ τ c)).card :=
    Fintype.card_of_subtype _ (by intro c; simp)
  have hcard :
      (Finset.univ.filter (fun i : Fin (sHadE S) => hadPack σ i ≠ hadPack τ i)).card =
        (Finset.univ.filter (fun c : HadPairCoord S => σ c ≠ τ c)).card := by
    rw [← hleft, ← hright]
    exact Fintype.card_congr (hadBadCoordEquiv σ τ)
  have hden : Fintype.card (Fin (sHadE S)) = Fintype.card (HadPairCoord S) := by
    rw [Fintype.card_fin]
  rw [hcard, hden]

/-- If nearest paired-Hadamard decoding of `σ` fails the source relation, then every
`hadPsiE`-satisfying point is at distance at least `1/8` from `σ` in the long-code
coordinate metric `rdistBits`. -/
theorem hadPsiE_far_of_decode_fail [Nonempty S] (rel : Finset (S × S))
    (σ : Fin (sHadE S) → Bool)
    (hfail : nearestHadPair (hadUnpack σ) ∉ rel) :
    ∀ a : Fin (sHadE S) → Bool, hadPsiE rel a = true →
      (1 / 8 : ℝ) ≤ rdistBits σ a := by
  classical
  intro a ha
  simp only [hadPsiE, decide_eq_true_eq] at ha
  obtain ⟨p, hp, hpack⟩ := ha
  have hfar := hadPair_far_of_nearestPair_not_mem rel (hadUnpack σ) hfail p hp
  rw [← hadPack_hadUnpack σ, ← hadPack_hadUnpack a, hpack, rdistBits_hadPack]
  exact hfar

end LongCode
end
end PCP.Dinur
