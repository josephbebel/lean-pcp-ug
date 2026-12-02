import Grassmann.Pseudorandom.ThreeWise.A1Bound
import Grassmann.Pseudorandom.ThreeWise.A2Bound

/-!
# Three-wise Fourier convolution bound

For Theorem 4.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), this file combines the three inputs of the proof after Lemma 4.6:

* the repeated Cauchy–Schwarz bound of Lemma A.4 for the convolution;
* the `A₁` coefficient bound from Lemma 3.20;
* the `A₂` coefficient bound from Lemma 4.3.

The theorem is stated for two functions: `F₂`, whose zoom level gives the two `A₂` factors, and
`F₁`, whose Lemma 3.20 prefix function gives the `A₁` factor. In the paper both are coordinate
presentations of the same fixed-prefix function in the Lemma 4.6 normal form; the theorem does
not identify them.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace ThreeWiseScalar


open scoped BigOperators
open Boolean

universe u

/--
Convolution bound for the three-wise Fourier sum of Section 4.2. Let `F₂` be basis-invariant
with `E[(F₂^{=i})²] ≤ η`, and `F₁` basis-invariant, `{0,1}`-valued and pseudorandom with
parameter `ε`, where `i = s + m + n + m ≤ r` and `0 < tail`. Then the average over prefixes `g` of
`∑_T |∑_{W,P,Q} â(W,T,P) â(W,T,Q) ĉ(T,P,Q)|`, where `â` are Fourier coefficients of the zoom
level of `F₂` and `ĉ` those of the Lemma 3.20 prefix function of `F₁`, is at most
`finalBound (3r³) (r²) ((n + m) + i) (i + tail) η ε`.
-/
theorem avg_threewise_fourier_convolution_le_finalBound
    {s n m tail r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (htail : 0 < tail) (hir : s + (m + (n + m)) ≤ r)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ}
    (hF₂ : BasisInvariant F₂) {F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF₁ : BasisInvariant F₁)
    {eta eps : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
      (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) ≤ eta)
    (hpr : HPseudorandom F₁ (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F₁ x = 0 ∨ F₁ x = 1) :
    Probability.avg (fun g : HVertex (Fin s) V =>
        ∑ T : Fin n → V,
          |∑ W : Fin m → V, ∑ P : Fin m → V, ∑ Q : Fin m → V,
            fourierCoeff B
                (fun z : HVertex (Fin (m + (n + m))) V =>
                  zoomLevel (s + (m + (n + m))) tail F₂ (Fin.append g z))
                (Fin.append W (Fin.append T P)) *
              fourierCoeff B
                (fun z : HVertex (Fin (m + (n + m))) V =>
                  zoomLevel (s + (m + (n + m))) tail F₂ (Fin.append g z))
                (Fin.append W (Fin.append T Q)) *
              fourierCoeff B
                (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := m + m)
                  (n := tail) F₁ g)
                (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                  (Fin.append T (Fin.append P Q)))|) ≤
      finalBound (3 * r ^ 3) (r ^ 2) ((n + m) + (s + (m + (n + m))))
        ((s + (m + (n + m))) + tail) eta eps := by
  classical
  let iRank : ℕ := s + (m + (n + m))
  let ell : ℕ := iRank + tail
  let beta : ℝ := a1Bound (3 * iRank ^ 3) (n + m) ell eps
  let alpha : ℝ := a2Bound (iRank * iRank) iRank ell eta
  let aCoeff :
      HVertex (Fin s) V → (Fin m → V) → (Fin n → V) → (Fin m → V) → ℝ :=
    fun g W T P =>
      fourierCoeff B
        (fun z : HVertex (Fin (m + (n + m))) V =>
          zoomLevel (s + (m + (n + m))) tail F₂ (Fin.append g z))
        (Fin.append W (Fin.append T P))
  let cCoeff :
      HVertex (Fin s) V → (Fin n → V) → (Fin m → V) → (Fin m → V) → ℝ :=
    fun g T P Q =>
      fourierCoeff B
        (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := m + m)
          (n := tail) F₁ g)
        (Fin.append (fun i : Fin 0 => Fin.elim0 i) (Fin.append T (Fin.append P Q)))
  have heta_nonneg : 0 ≤ eta := by
    have hsource :
        0 ≤ Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
          (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) := by
      unfold Probability.avg
      positivity
    exact hsource.trans heta
  have heps_nonneg : 0 ≤ eps :=
    HPseudorandom.eps_nonneg_of_zero_or_one hpr h01
  have halpha_nonneg : 0 ≤ alpha := by
    dsimp [alpha, iRank, ell]
    exact a2Bound_nonneg heta_nonneg
  have hC :
      ∀ g T, (∑ P : Fin m → V, ∑ Q : Fin m → V, (cCoeff g T P Q) ^ 2) ≤ beta := by
    intro g T
    have hbound := lemma320PrefixFunction_threewiseA1Pair_sum_le_a1Bound
      (s := s) (n := n) (m := m) (tail := tail)
      (by omega) B hB (F := F₁) hF₁ hpr h01 g T
    simpa [cCoeff, beta, iRank, ell, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hbound
  have hA :
      Probability.avg (fun g : HVertex (Fin s) V =>
        ∑ T : Fin n → V, ∑ W : Fin m → V, ∑ P : Fin m → V,
          (aCoeff g W T P) ^ 2) ≤ alpha := by
    have hbound := avg_threewiseA2CoefficientMass_zoomLevelPrefix_le_a2Bound
      (s := s) (t := m) (n := n) (m := m) (tail := tail)
      htail B hB (F := F₂) hF₂ heta
    simpa [threewiseA2CoefficientMass, aCoeff, alpha, iRank, ell,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound
  have hbase :
      Probability.avg (fun g : HVertex (Fin s) V => ∑ T : Fin n → V,
        |∑ W : Fin m → V, ∑ P : Fin m → V, ∑ Q : Fin m → V,
          aCoeff g W T P * aCoeff g W T Q * cCoeff g T P Q|) ≤
        finalBound (3 * iRank ^ 3) (iRank * iRank) ((n + m) + iRank) ell eta eps :=
    avg_sum_abs_threewise_convolution_le_finalBound
      aCoeff cCoeff heta_nonneg heps_nonneg halpha_nonneg hC hA le_rfl le_rfl rfl
  have hp : 3 * iRank ^ 3 ≤ 3 * r ^ 3 := by
    exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hir 3)
  have hq : iRank * iRank ≤ r ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hir hir
  exact hbase.trans (finalBound_mono_pq hp hq heta_nonneg)

end ThreeWiseScalar
end Grassmann.Pseudorandom
