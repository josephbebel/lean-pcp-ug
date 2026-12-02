import Grassmann.Pseudorandom.ThreeWise.Bounds
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm

/-!
# The `A₁` bound for Theorem 4.4

In the proof of Theorem 4.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), after Lemma 4.6 the three-wise argument fixes the
common prefix `g` and a middle Fourier block `T`. The remaining coefficient square mass
`A₁(T) = ∑_{P,Q} ĥ(T,P,Q)²` is the fixed-prefix restricted Fourier mass of Lemma 3.20 with no
averaged prefix, `p = n`, and a tail block of length `2m`. This file identifies the two and
derives display (17) of the paper, the bound `A₁(T) ≤ a1Bound`, from Lemma 3.20.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace ThreeWiseScalar


open scoped BigOperators
open Boolean

universe u

/--
The restricted Lemma 3.20 mass with `t = 0` and a tail of length `m + m` is the paper's
`A₁(T) = ∑_{P,Q} ĥ(T,P,Q)²`, with the `P,Q` block written as an appended Fourier tuple.
-/
theorem lemma320RestrictedFourierMass_threewiseA1_eq_sum_pair
    {n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H : HVertex (Fin (0 + (n + (m + m)))) V → ℝ) (T : Fin n → V) :
    lemma320RestrictedFourierMass B H T =
      ∑ P : Fin m → V, ∑ Q : Fin m → V,
        (fourierCoeff B H (Fin.append (fun i : Fin 0 => Fin.elim0 i)
          (Fin.append T (Fin.append P Q)))) ^ 2 := by
  classical
  let emptyFreq : Fin 0 → V := fun i => Fin.elim0 i
  let f : (Fin (m + m) → V) → ℝ := fun U =>
    (fourierCoeff B H (Fin.append emptyFreq (Fin.append T U))) ^ 2
  have hparseval :
      lemma320RestrictedFourierMass B H T =
        ∑ Q₀ : Fin 0 → V, ∑ U : Fin (m + m) → V,
          (fourierCoeff B H (Fin.append Q₀ (Fin.append T U))) ^ 2 := by
    dsimp [lemma320RestrictedFourierMass]
    rw [avg_sum_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_append_sq
      B hB]
  have hempty :
      (∑ Q₀ : Fin 0 → V, ∑ U : Fin (m + m) → V,
          (fourierCoeff B H (Fin.append Q₀ (Fin.append T U))) ^ 2) =
        ∑ U : Fin (m + m) → V,
          (fourierCoeff B H (Fin.append emptyFreq (Fin.append T U))) ^ 2 := by
    apply Finset.sum_eq_single emptyFreq
    · intro Q₀ _ hQ₀
      exact False.elim (hQ₀ (Subsingleton.elim Q₀ emptyFreq))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ emptyFreq))
  calc
    lemma320RestrictedFourierMass B H T
        = ∑ U : Fin (m + m) → V,
            (fourierCoeff B H (Fin.append emptyFreq (Fin.append T U))) ^ 2 := by
          exact hparseval.trans hempty
    _ = ∑ P : Fin m → V, ∑ Q : Fin m → V,
        (fourierCoeff B H (Fin.append (fun i : Fin 0 => Fin.elim0 i)
          (Fin.append T (Fin.append P Q)))) ^ 2 := by
          dsimp [f, emptyFreq]
          exact (sum_finAppend_eq_sum f).symm

/--
The Lemma 3.20 bound with no averaged prefix, middle block of length `n` and tail of length `2m`
equals `a1Bound (3(s + n + 2m)³) (n + m) ((s + n + 2m) + tail) ε`.
-/
theorem lemma320FinalBound_threewiseA1_eq_a1Bound
    (s n m tail : ℕ) (eps : ℝ) :
    lemma320FinalBound (s + (n + 2 * m))
        (lemma320PrefixDenom s 0 n (2 * m) tail) eps =
      a1Bound (3 * (s + n + 2 * m) ^ 3) (n + m)
        ((s + n + 2 * m) + tail) eps := by
  dsimp [lemma320FinalBound, lemma320PrefixDenom, a1Bound]
  rw [show ((2 : ℝ) ^ (3 * (s + n + 2 * m) ^ 3)) ^ 2 =
      (2 : ℝ) ^ (6 * (s + (n + 2 * m)) * (s + (n + 2 * m)) *
        (s + (n + 2 * m))) by
    rw [sq, ← pow_add]
    congr 1
    ring_nf]
  congr 1
  ring_nf

/--
Display (17) of the paper, for the fixed-prefix function: if `F` is basis-invariant,
`{0,1}`-valued and pseudorandom with parameter `ε`, then for every prefix `a` and middle block
`T` the restricted Fourier mass of the Lemma 3.20 prefix function (no averaged prefix, middle
block of length `n`, tail of length `2m`) is at most
`a1Bound (3(s + n + 2m)³) (n + m) ((s + n + 2m) + tail) ε`.
-/
theorem lemma320PrefixFunction_le_threewiseA1Bound
    {s n m tail : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : s + (0 + (n + 2 * m)) < (s + (0 + (n + 2 * m))) + tail)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (0 + (n + 2 * m))) + tail)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (s + (0 + (n + 2 * m))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : HVertex (Fin s) V) (T : Fin n → V) :
    lemma320RestrictedFourierMass B
        (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := 2 * m)
          (n := tail) F a) T ≤
      a1Bound (3 * (s + n + 2 * m) ^ 3) (n + m)
        ((s + n + 2 * m) + tail) eps := by
  have h320 := lemma320PrefixFunction_le_final
    (s := s) (t := 0) (p := n) (q := 2 * m) (n := tail)
    hrn B hB (F := F) hF hpr h01 a T
  rw [← lemma320FinalBound_threewiseA1_eq_a1Bound s n m tail eps]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h320

/--
The arithmetic of `lemma320FinalBound_threewiseA1_eq_a1Bound`, with the tail block written as
`m + m` to match the split into `P` and `Q`.
-/
theorem lemma320FinalBound_threewiseA1Pair_eq_a1Bound
    (s n m tail : ℕ) (eps : ℝ) :
    lemma320FinalBound (s + (n + (m + m)))
        (lemma320PrefixDenom s 0 n (m + m) tail) eps =
      a1Bound (3 * (s + n + m + m) ^ 3) (n + m)
        ((s + n + m + m) + tail) eps := by
  dsimp [lemma320FinalBound, lemma320PrefixDenom, a1Bound]
  rw [show ((2 : ℝ) ^ (3 * (s + n + m + m) ^ 3)) ^ 2 =
      (2 : ℝ) ^ (6 * (s + (n + (m + m))) * (s + (n + (m + m))) *
        (s + (n + (m + m)))) by
    rw [sq, ← pow_add]
    congr 1
    ring_nf]
  congr 1
  ring_nf

/--
Display (17) of the paper with the tail of length `m + m`: the form of
`lemma320PrefixFunction_le_threewiseA1Bound` whose Fourier tail splits as `P,Q`.
-/
theorem lemma320PrefixFunction_le_threewiseA1PairBound
    {s n m tail : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : s + (0 + (n + (m + m))) < (s + (0 + (n + (m + m)))) + tail)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : HVertex (Fin s) V) (T : Fin n → V) :
    lemma320RestrictedFourierMass B
        (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := m + m)
          (n := tail) F a) T ≤
      a1Bound (3 * (s + n + m + m) ^ 3) (n + m)
        ((s + n + m + m) + tail) eps := by
  have h320 := lemma320PrefixFunction_le_final
    (s := s) (t := 0) (p := n) (q := m + m) (n := tail)
    hrn B hB (F := F) hF hpr h01 a T
  rw [← lemma320FinalBound_threewiseA1Pair_eq_a1Bound s n m tail eps]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h320

/--
The coefficient bound
`A₁(T) = ∑_{P,Q} ĥ(T,P,Q)² ≤ a1Bound (3(s + n + m + m)³) (n + m) ((s + n + m + m) + tail) ε`
for the Lemma 3.20 prefix function of a basis-invariant, `{0,1}`-valued, `ε`-pseudorandom `F`;
this is the form used by the three-wise convolution estimate.
-/
theorem lemma320PrefixFunction_threewiseA1Pair_sum_le_a1Bound
    {s n m tail : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : s + (0 + (n + (m + m))) < (s + (0 + (n + (m + m)))) + tail)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : HVertex (Fin s) V) (T : Fin n → V) :
    (∑ P : Fin m → V, ∑ Q : Fin m → V,
        (fourierCoeff B
          (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := m + m)
            (n := tail) F a)
          (Fin.append (fun i : Fin 0 => Fin.elim0 i) (Fin.append T (Fin.append P Q)))) ^
            2) ≤
      a1Bound (3 * (s + n + m + m) ^ 3) (n + m)
        ((s + n + m + m) + tail) eps := by
  rw [← lemma320RestrictedFourierMass_threewiseA1_eq_sum_pair B hB]
  exact lemma320PrefixFunction_le_threewiseA1PairBound
    hrn B hB hF hpr h01 a T

end ThreeWiseScalar
end Grassmann.Pseudorandom
