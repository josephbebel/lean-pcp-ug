import Grassmann.Pseudorandom.Zoom.OutFourier

/-!
# Parseval for ambient-indexed Fourier coefficients on submodules

The hyperplane restriction in Lemma 3.19 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), uses Fourier coefficients of `F_{W_A}` tested
against ambient frequencies. Ambient frequencies overcount characters on a submodule by the size
of the annihilator. This file proves the corresponding finite Parseval identities: for
coordinatewise submodules, for arbitrary submodules of a tuple space, for affine cosets of such a
submodule, and for the orthogonal hyperplane `W_A`, where the overcount is `2^ell`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/--
Dual orthogonality after coercing submodule-valued tuple points into the ambient
space.  Summing over ambient frequency representatives still separates distinct
submodule points.
-/
theorem sum_hCharacter_submodule_coe_mul_eq_card_if_eq
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (W : Submodule F2 V) [Fintype W]
    (x y : HVertex ι W) :
    (∑ T : ι → V,
        hCharacter B T (fun i => ((x i : W) : V)) *
          hCharacter B T (fun i => ((y i : W) : V))) =
      if x = y then (Fintype.card (HVertex ι V) : ℝ) else 0 := by
  classical
  let xV : HVertex ι V := fun i => ((x i : W) : V)
  let yV : HVertex ι V := fun i => ((y i : W) : V)
  let nV : ℝ := Fintype.card (HVertex ι V)
  have hnV : nV ≠ 0 := by
    dsimp [nV]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (HVertex ι V) ≠ 0)
  have horth :=
    inv_card_mul_sum_hCharacter_mul_hCharacter_eq_if_eq B hB xV yV
  have hcoe_eq_iff : xV = yV ↔ x = y := by
    constructor
    · intro hxy
      ext i
      exact congr_fun hxy i
    · intro hxy
      subst y
      rfl
  by_cases hxy : x = y
  · have hxV : xV = yV := hcoe_eq_iff.mpr hxy
    rw [ite_eq_left hxV] at horth
    have hsum :
        (∑ T : ι → V, hCharacter B T xV * hCharacter B T yV) = nV := by
      field_simp [nV, hnV] at horth
      exact horth
    rw [ite_eq_left hxy]
    exact hsum
  · have hxV : xV ≠ yV := by
      intro h
      exact hxy (hcoe_eq_iff.mp h)
    rw [ite_eq_right hxV] at horth
    have hsum :
        (∑ T : ι → V, hCharacter B T xV * hCharacter B T yV) = 0 := by
      field_simp [nV, hnV] at horth
      simpa using horth
    rw [ite_eq_right hxy]
    exact hsum

/-- Fourier coefficient of a function on an arbitrary linear subspace of a
tuple space, tested against an ambient tuple frequency. -/
noncomputable def tupleSubmoduleFourierCoeff
    {ι : Type u} {V : Type v}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 (HVertex ι V)) [Fintype W]
    (G : W → ℝ) (frequency : ι → V) : ℝ :=
  Probability.avg (fun point : W =>
    G point * hCharacter B frequency (point : HVertex ι V))

/-- Ambient tuple characters separate distinct points of an arbitrary
submodule of the tuple space. -/
theorem sum_hCharacter_tupleSubmodule_coe_mul_eq_card_if_eq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (W : Submodule F2 (HVertex ι V))
    (x y : W) :
    (∑ frequency : ι → V,
        hCharacter B frequency (x : HVertex ι V) *
          hCharacter B frequency (y : HVertex ι V)) =
      if x = y then (Fintype.card (HVertex ι V) : ℝ) else 0 := by
  classical
  let xV : HVertex ι V := x
  let yV : HVertex ι V := y
  let nV : ℝ := Fintype.card (HVertex ι V)
  have hnV : nV ≠ 0 := by
    dsimp [nV]
    exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (HVertex ι V) ≠ 0)
  have horth :=
    inv_card_mul_sum_hCharacter_mul_hCharacter_eq_if_eq B hB xV yV
  have hcoe_eq_iff : xV = yV ↔ x = y := by
    constructor
    · intro hxy
      exact Subtype.ext hxy
    · intro hxy
      subst y
      rfl
  by_cases hxy : x = y
  · have hxV : xV = yV := hcoe_eq_iff.mpr hxy
    rw [ite_eq_left hxV] at horth
    have hsum :
        (∑ frequency : ι → V,
          hCharacter B frequency xV * hCharacter B frequency yV) = nV := by
      field_simp [nV, hnV] at horth
      exact horth
    rw [ite_eq_left hxy]
    exact hsum
  · have hxV : xV ≠ yV := by
      intro h
      exact hxy (hcoe_eq_iff.mp h)
    rw [ite_eq_right hxV] at horth
    have hsum :
        (∑ frequency : ι → V,
          hCharacter B frequency xV * hCharacter B frequency yV) = 0 := by
      field_simp [nV, hnV] at horth
      simpa using horth
    rw [ite_eq_right hxy]
    exact hsum

/-- Parseval for a function on an arbitrary submodule `W` of a tuple space `V^ι`.

Ambient tuple frequencies overcount the character group of the submodule by
the exact cardinality ratio `|V^ι| / |W|`. Unlike
`sum_submoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq`, the submodule here
need not be coordinatewise; this is the form needed for kernels of linear maps on tuple
spaces in Lemma 7.2 of TR18-006. -/
theorem sum_tupleSubmoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (W : Submodule F2 (HVertex ι V)) [Fintype W]
    (G : W → ℝ) :
    (∑ frequency : ι → V,
        tupleSubmoduleFourierCoeff B W G frequency ^ 2) =
      ((Fintype.card (HVertex ι V) : ℝ) / (Fintype.card W : ℝ)) *
        Probability.avg (fun point : W => G point ^ 2) := by
  classical
  let nV : ℝ := Fintype.card (HVertex ι V)
  let nW : ℝ := Fintype.card W
  let character : (ι → V) → W → ℝ := fun frequency point =>
    hCharacter B frequency (point : HVertex ι V)
  have hnW : nW ≠ 0 := by
    dsimp [nW]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card W ≠ 0)
  have hdual (x y : W) :
      (∑ frequency : ι → V,
          character frequency x * character frequency y) =
        if x = y then nV else 0 := by
    dsimp [character, nV]
    exact sum_hCharacter_tupleSubmodule_coe_mul_eq_card_if_eq
      B hB W x y
  have hcoeff (frequency : ι → V) :
      tupleSubmoduleFourierCoeff B W G frequency =
        nW⁻¹ * ∑ point : W, G point * character frequency point := by
    dsimp [tupleSubmoduleFourierCoeff, Probability.avg, character, nW]
    ring
  calc
    (∑ frequency : ι → V,
        tupleSubmoduleFourierCoeff B W G frequency ^ 2) =
        nW⁻¹ ^ 2 *
          ∑ frequency : ι → V, ∑ x : W, ∑ y : W,
            (G x * character frequency x) *
              (G y * character frequency y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro frequency _
      rw [hcoeff frequency]
      calc
        (nW⁻¹ * ∑ point : W,
            G point * character frequency point) ^ 2 =
            nW⁻¹ ^ 2 *
              ((∑ x : W, G x * character frequency x) *
                ∑ y : W, G y * character frequency y) := by
          ring
        _ = nW⁻¹ ^ 2 *
            ∑ x : W, ∑ y : W,
              (G x * character frequency x) *
                (G y * character frequency y) := by
          rw [Finset.sum_mul_sum]
    _ = nW⁻¹ ^ 2 *
        ∑ x : W, ∑ y : W,
          G x * G y *
            ∑ frequency : ι → V,
              character frequency x * character frequency y := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro frequency _
      ring
    _ = nW⁻¹ ^ 2 * ∑ x : W, G x * G x * nV := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · rw [hdual x x, ite_eq_left rfl]
      · intro y _ hyx
        rw [hdual x y, ite_eq_right]
        · ring
        · intro hxy
          exact hyx hxy.symm
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    _ = (nV / nW) * Probability.avg (fun x : W => G x ^ 2) := by
      dsimp [Probability.avg, nW]
      field_simp [hnW]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- Parseval on an affine coset `base + W` of an arbitrary tuple submodule `W`.

The fixed coset representative contributes the factor `χ_T(base)` to every
coefficient. Its square is one, so the square mass equals the one for `W` itself,
`(|V^ι| / |W|) · 𝔼_W G²`. Lemma 7.2 of TR18-006 uses this on the fibers obtained by fixing
a prefix of coordinates. -/
theorem sum_affineTupleSubmoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (W : Submodule F2 (HVertex ι V)) [Fintype W]
    (base : HVertex ι V) (G : W → ℝ) :
    (∑ frequency : ι → V,
        (Probability.avg (fun point : W =>
          G point *
            hCharacter B frequency
              (base + (point : HVertex ι V)))) ^ 2) =
      ((Fintype.card (HVertex ι V) : ℝ) / (Fintype.card W : ℝ)) *
        Probability.avg (fun point : W => G point ^ 2) := by
  classical
  have hcoefficient (frequency : ι → V) :
      Probability.avg (fun point : W =>
          G point *
            hCharacter B frequency
              (base + (point : HVertex ι V))) =
        hCharacter B frequency base *
          tupleSubmoduleFourierCoeff B W G frequency := by
    unfold tupleSubmoduleFourierCoeff
    rw [← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro point
    change
      G point *
          hCharacter B frequency
            (fun coordinate =>
              base coordinate + (point : HVertex ι V) coordinate) =
        hCharacter B frequency base *
          (G point *
            hCharacter B frequency (point : HVertex ι V))
    rw [hCharacter_add_right B frequency base
      (point : HVertex ι V)]
    ring
  calc
    (∑ frequency : ι → V,
        (Probability.avg (fun point : W =>
          G point *
            hCharacter B frequency
              (base + (point : HVertex ι V)))) ^ 2) =
      ∑ frequency : ι → V,
        tupleSubmoduleFourierCoeff B W G frequency ^ 2 := by
      apply Finset.sum_congr rfl
      intro frequency _
      rw [hcoefficient frequency, mul_pow, hCharacter_sq, one_mul]
    _ = _ :=
      sum_tupleSubmoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq
        B hB W G

/--
Parseval for submodule functions whose Fourier coefficients are indexed by
ambient frequencies.  The factor
`|V|^ι / |W|^ι` is the exact overcount from ambient frequency representatives.
-/
theorem sum_submoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (W : Submodule F2 V) [Fintype W]
    (G : HVertex ι W → ℝ) :
    (∑ T : ι → V, (submoduleFourierCoeff B W G T) ^ 2) =
      ((Fintype.card (HVertex ι V) : ℝ) / (Fintype.card (HVertex ι W) : ℝ)) *
        Probability.avg (fun x : HVertex ι W => G x ^ 2) := by
  classical
  let nV : ℝ := Fintype.card (HVertex ι V)
  let nW : ℝ := Fintype.card (HVertex ι W)
  let χ : (ι → V) → HVertex ι W → ℝ := fun T x =>
    hCharacter B T (fun i => ((x i : W) : V))
  have hnW : nW ≠ 0 := by
    dsimp [nW]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (HVertex ι W) ≠ 0)
  have hdual : ∀ x y : HVertex ι W,
      (∑ T : ι → V, χ T x * χ T y) = if x = y then nV else 0 := by
    intro x y
    dsimp [χ, nV]
    exact sum_hCharacter_submodule_coe_mul_eq_card_if_eq B hB W x y
  have hcoeff : ∀ T : ι → V,
      submoduleFourierCoeff B W G T =
        nW⁻¹ * ∑ x : HVertex ι W, G x * χ T x := by
    intro T
    dsimp [submoduleFourierCoeff, Probability.avg, χ, nW]
    ring
  calc
    (∑ T : ι → V, (submoduleFourierCoeff B W G T) ^ 2)
        = nW⁻¹ ^ 2 *
            ∑ T : ι → V, ∑ x : HVertex ι W, ∑ y : HVertex ι W,
              (G x * χ T x) * (G y * χ T y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _
          rw [hcoeff T]
          calc
            (nW⁻¹ * ∑ x : HVertex ι W, G x * χ T x) ^ 2
                = nW⁻¹ ^ 2 *
                    ((∑ x : HVertex ι W, G x * χ T x) *
                      ∑ y : HVertex ι W, G y * χ T y) := by
                  ring
            _ = nW⁻¹ ^ 2 *
                ∑ x : HVertex ι W, ∑ y : HVertex ι W,
                  (G x * χ T x) * (G y * χ T y) := by
                  rw [Finset.sum_mul_sum]
    _ = nW⁻¹ ^ 2 *
          ∑ x : HVertex ι W, ∑ y : HVertex ι W,
            G x * G y * ∑ T : ι → V, χ T x * χ T y := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _
          ring
    _ = nW⁻¹ ^ 2 * ∑ x : HVertex ι W, G x * G x * nV := by
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_eq_single x]
          · rw [hdual x x, ite_eq_left rfl]
          · intro y _ hyx
            rw [hdual x y, ite_eq_right]
            · ring
            · intro hxy
              exact hyx hxy.symm
          · intro hx
            exact False.elim (hx (Finset.mem_univ x))
    _ = (nV / nW) * Probability.avg (fun x : HVertex ι W => G x ^ 2) := by
          dsimp [Probability.avg, nW]
          field_simp [hnW]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring

/--
For a codimension-one orthogonal hyperplane, ambient-indexed submodule Parseval
overcounts by exactly `2^ell`.
-/
theorem sum_submoduleFourierCoeff_orthogonalSubmodule_sq_eq_two_pow_mul_avg_sq
    {ell : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (G : HVertex (Fin ell) (orthogonalSubmodule B A) → ℝ) :
    (∑ T : Fin ell → V,
        (submoduleFourierCoeff B (orthogonalSubmodule B A) G T) ^ 2) =
      (2 : ℝ) ^ ell * Probability.avg (fun x : HVertex (Fin ell) (orthogonalSubmodule B A) =>
        G x ^ 2) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  have hcodim : submoduleCodim W = 1 := by
    dsimp [W]
    exact submoduleCodim_orthogonalSubmodule hB hA
  have hdim : Module.finrank F2 V = Module.finrank F2 W + 1 := by
    have hle : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
    dsimp [submoduleCodim] at hcodim
    omega
  have hcard_ratio :
      ((Fintype.card V : ℝ) / (Fintype.card W : ℝ)) = 2 := by
    rw [realCard_f2VectorSpace V, realCard_f2VectorSpace W, hdim, pow_succ]
    have hpow_ne : (2 : ℝ) ^ Module.finrank F2 W ≠ 0 := by
      positivity
    field_simp [hpow_ne]
  have hvertex_ratio :
      ((Fintype.card (HVertex (Fin ell) V) : ℝ) /
          (Fintype.card (HVertex (Fin ell) W) : ℝ)) = (2 : ℝ) ^ ell := by
    rw [show Fintype.card (HVertex (Fin ell) V) = Fintype.card V ^ ell by
      simp [HVertex], show Fintype.card (HVertex (Fin ell) W) = Fintype.card W ^ ell by
      simp [HVertex]]
    norm_num [Nat.cast_pow]
    rw [← div_pow, hcard_ratio]
  calc
    (∑ T : Fin ell → V, (submoduleFourierCoeff B W G T) ^ 2)
        = ((Fintype.card (HVertex (Fin ell) V) : ℝ) /
            (Fintype.card (HVertex (Fin ell) W) : ℝ)) *
            Probability.avg (fun x : HVertex (Fin ell) W => G x ^ 2) := by
          exact sum_submoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq B hB W G
    _ = (2 : ℝ) ^ ell *
          Probability.avg (fun x : HVertex (Fin ell) W => G x ^ 2) := by
          rw [hvertex_ratio]

end Grassmann.Pseudorandom
