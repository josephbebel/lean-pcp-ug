import Grassmann.Pseudorandom.Zoom.Lemma320.FixedCharacterBaseSlice

/-!
# Lemma 3.20 in the coarse displayed form

Lemma 3.20 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), with the coarser displayed numerator `2^(6r³)`
(`lemma320FinalBound`). It is stated for a prefix of length `s + 1` written as a first character
consed onto `s` further characters (the form used by the induction), and in the paper's
fixed-prefix form for every `s ≥ 0`. The file also proves the `s = 0`, `p = 1` base cases, for one
fixed character and summed over all fixed characters.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/--
TR18-006 Lemma 3.20 with the coarser displayed `2^(6r³)` numerator, for a fixed prefix
`(a0, a)` of length `s + 1`: for a basis-invariant `{0,1}`-valued `(r, eps)`-`H`-pseudorandom
`F` with `r = s + t + p + q + 1` and `n > 0`, the restricted Fourier mass of
`lemma320SuccPrefixFunction F a0 a` at `A` is at most
`lemma320FinalBound r (lemma320PaperDenom s t p q n) eps`.
-/
theorem lemma320SuccPrefixFunction_le_final
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : (s + (t + (p + q))) + 1 < ((s + (t + (p + q))) + 1) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((s + (t + (p + q))) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a0 : V) (a : HVertex (Fin s) V)
    (A : Fin p → V) :
    lemma320RestrictedFourierMass B (lemma320SuccPrefixFunction F a0 a) A ≤
      lemma320FinalBound ((s + (t + (p + q))) + 1)
        (lemma320PaperDenom s t p q n) eps := by
  have heps : 0 ≤ eps := HPseudorandom.eps_nonneg_of_zero_or_one hpr h01
  have hpaper :=
    lemma320SuccPrefixFunction_le_paper hrn B hB hF hpr h01 a0 a A
  exact hpaper.trans
    (lemma320PaperBound_le_final (s + 1) ((s + (t + (p + q))) + 1)
      (lemma320PaperDenom s t p q n) (by omega) heps)

/--
TR18-006 Lemma 3.20 in the paper's fixed-prefix statement, including the `s = 0` case: for a
basis-invariant `{0,1}`-valued `(r, eps)`-`H`-pseudorandom `F` with `r = s + t + p + q` and
`n > 0`, and a fixed tuple `a` of length exactly `s`, the restricted Fourier mass of
`lemma320PrefixFunction F a` at `A` is at most
`lemma320PaperBound s r (lemma320PrefixDenom s t p q n) eps`.
-/
theorem lemma320PrefixFunction_le_paper
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : s + (t + (p + q)) < (s + (t + (p + q))) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (t + (p + q))) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (s + (t + (p + q))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : HVertex (Fin s) V) (A : Fin p → V) :
    lemma320RestrictedFourierMass B (lemma320PrefixFunction F a) A ≤
      lemma320PaperBound s (s + (t + (p + q)))
        (lemma320PrefixDenom s t p q n) eps := by
  classical
  cases s with
  | zero =>
      have hbase := lemma320RestrictedFourierMass_zoomLevel_s0_emptyPrefix_le_paper
        (t := t) (p := p) (q := q) (n := n) hrn B hB hF hpr h01 a A
      have hprefix :
          lemma320PrefixFunction F a =
            (fun z => zoomLevel (0 + (t + (p + q))) n F (Fin.append a z)) := by
        rfl
      rw [hprefix]
      simpa [lemma320PrefixDenom] using hbase
  | succ s =>
      let F' : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ :=
        recastTupleFunction
          (by omega : ((s + (t + (p + q))) + 1) + n =
            ((s + 1) + (t + (p + q))) + n) F
      have hpr' : HPseudorandom F' ((s + (t + (p + q))) + 1) eps := by
        dsimp [F']
        exact HPseudorandom.recastTupleFunction
          (by omega : ((s + (t + (p + q))) + 1) + n =
            ((s + 1) + (t + (p + q))) + n)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpr)
      have hsucc := lemma320SuccPrefixFunction_le_paper
        (s := s) (t := t) (p := p) (q := q) (n := n)
        (by omega) B hB (F := F')
        (recastTupleFunction_basisInvariant
          (by omega : ((s + (t + (p + q))) + 1) + n =
            ((s + 1) + (t + (p + q))) + n) hF)
        hpr'
        (by
          intro x
          exact h01 (finTupleCast
            (by omega : ((s + (t + (p + q))) + 1) + n =
              ((s + 1) + (t + (p + q))) + n) x))
        (a 0) (Fin.tail a) A
      have hfun := lemma320SuccPrefixFunction_recast_tail_eq_append
        (s := s) (t := t) (p := p) (q := q) (n := n) (F := F) a
      rw [hfun] at hsucc
      have hprefix :
          lemma320PrefixFunction F a =
            (fun z => zoomLevel ((s + 1) + (t + (p + q))) n F (Fin.append a z)) := by
        rfl
      rw [hprefix]
      simpa [lemma320PrefixDenom, lemma320PaperDenom,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsucc

/--
TR18-006 Lemma 3.20 in the paper's fixed-prefix statement with the coarser displayed `2^(6r³)`
numerator: the bound of `lemma320PrefixFunction_le_paper` weakened to `lemma320FinalBound`.
-/
theorem lemma320PrefixFunction_le_final
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : s + (t + (p + q)) < (s + (t + (p + q))) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (t + (p + q))) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (s + (t + (p + q))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : HVertex (Fin s) V) (A : Fin p → V) :
    lemma320RestrictedFourierMass B (lemma320PrefixFunction F a) A ≤
      lemma320FinalBound (s + (t + (p + q))) (lemma320PrefixDenom s t p q n) eps := by
  have heps : 0 ≤ eps := HPseudorandom.eps_nonneg_of_zero_or_one hpr h01
  have hpaper := lemma320PrefixFunction_le_paper hrn B hB hF hpr h01 a A
  exact hpaper.trans
    (lemma320PaperBound_le_final s (s + (t + (p + q)))
      (lemma320PrefixDenom s t p q n) (by omega) heps)

/--
Exponent arithmetic: `4 r² + w r ≤ 6 r³` when `w ≤ 2 r`. With `w = t + 2p + q` this compares the
numerator `2^(4r²)` and the denominator `2^(w r)` of an empty-tail (`n = 0`) bound with the
coarse numerator `2^(6r³)`.
-/
theorem lemma320_emptyTail_exponent_le (r w : ℕ) (hw : w ≤ 2 * r) :
    4 * r * r + w * r ≤ 6 * r * r * r := by
  have h1 : w * r ≤ 2 * r * r := Nat.mul_le_mul_right r hw
  have h2 : r * r ≤ r * r * r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · nlinarith
  nlinarith [h1, h2]

/--
The `s = 0` case of TR18-006 Lemma 3.20 with the coarser displayed `2^(6r³)` numerator: the
restricted Fourier mass `lemma320RestrictedFourierMass` of the zoom level of `F` at `A` is at most
`2^(6r³) eps / 2^((t + 2p + q)(r + n))`, where `r = t + p + q`.
-/
theorem lemma320RestrictedFourierMass_zoomLevel_s0_le_final
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : t + (p + q) < t + (p + q) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + (p + q)) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + (p + q)) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : Fin p → V) :
    lemma320RestrictedFourierMass B (zoomLevel (t + (p + q)) n F) A ≤
      (((2 : ℝ) ^ (6 * (t + (p + q)) * (t + (p + q)) * (t + (p + q))) * eps) /
        (2 : ℝ) ^ ((t + 2 * p + q) * ((t + (p + q)) + n))) := by
  have hbase :=
    avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_sq_le_final
      hrn B hB hF hpr h01 A
  simpa [lemma320RestrictedFourierMass] using hbase

/--
The `s = 0`, `p = 1` base slice of TR18-006 Lemma 3.20 for recursive zoom
levels.

The left side is the averaged square mass of the restricted Fourier
coefficients after fixing one character and leaving `q` tail characters free.
It is bounded by Lemma 3.19 with `j = 1` after prefix Parseval and a span
transport from `(Q, A, T)` to `(A, Q, T)`.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_j1_paper
    {t q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((t + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((t + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (recastTupleFunction
              (by omega : t + (1 + q) = (t + q) + 1)
              (zoomLevel ((t + q) + 1) n F))
            (Fin.append (fun _ : Fin 1 => A) T) x) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps) /
        (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))) := by
  classical
  let hlen : t + (1 + q) = (t + q) + 1 := by omega
  let H : HVertex (Fin ((t + q) + 1)) V → ℝ := zoomLevel ((t + q) + 1) n F
  let G : HVertex (Fin (t + (1 + q))) V → ℝ := recastTupleFunction hlen H
  let fixed : Fin 1 → V := fun _ => A
  let coeffSummand : (Fin ((t + q) + 1) → V) → ℝ := fun S =>
    (fourierCoeff B H S) ^ 2
  let embeddedSummand : (Fin t → V) × (Fin q → V) → ℝ := fun p =>
    coeffSummand (Fin.cons A (Fin.append p.1 p.2))
  let embed : (Fin t → V) × (Fin q → V) → Fin (t + q) → V := fun p =>
    Fin.append p.1 p.2
  have hcoeff (Q : Fin t → V) (T : Fin q → V) :
      fourierCoeff B G (Fin.append Q (Fin.append fixed T)) =
        fourierCoeff B H (Fin.cons A (Fin.append Q T)) := by
    have hrecast :
        fourierCoeff B G (Fin.append Q (Fin.append fixed T)) =
          fourierCoeff B H (finTupleCast hlen (Fin.append Q (Fin.append fixed T))) := by
      dsimp [G]
      rw [fourierCoeff_recastTupleFunction hlen]
    have hspan :
        Submodule.span F2
            (Set.range (finTupleCast hlen (Fin.append Q (Fin.append fixed T)))) =
          Submodule.span F2 (Set.range (Fin.cons A (Fin.append Q T))) := by
      calc
        Submodule.span F2
            (Set.range (finTupleCast hlen (Fin.append Q (Fin.append fixed T))))
            = Submodule.span F2 (Set.range (Fin.append Q (Fin.append fixed T))) := by
              rw [span_range_finTupleCast hlen]
        _ = Submodule.span F2 (Set.range (Fin.cons A (Fin.append Q T))) := by
              dsimp [fixed]
              rw [span_range_append_single_middle_frequency A Q T]
    have hsame :
        fourierCoeff B H (finTupleCast hlen (Fin.append Q (Fin.append fixed T))) =
          fourierCoeff B H (Fin.cons A (Fin.append Q T)) := by
      exact fourierCoeff_eq_of_span_eq B (zoomLevel_basisInvariant hF) hspan
    exact hrecast.trans hsame
  have hinj : Function.Injective embed := by
    intro p p' h
    rcases p with ⟨Q, T⟩
    rcases p' with ⟨Q', T'⟩
    have hQ : Q = Q' := by
      funext i
      simpa [embed] using congr_fun h (Fin.castAdd q i)
    have hT : T = T' := by
      funext i
      simpa [embed] using congr_fun h (Fin.natAdd t i)
    simp [hQ, hT]
  have hparseval :
      Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ T : Fin q → V,
            (prefixFourierCoefficientFunction B G (Fin.append fixed T) x) ^ 2) =
        ∑ Q : Fin t → V, ∑ T : Fin q → V,
          (fourierCoeff B G (Fin.append Q (Fin.append fixed T))) ^ 2 := by
    exact avg_sum_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_append_sq
      B hB G fixed
  have hdouble_eq :
      (∑ Q : Fin t → V, ∑ T : Fin q → V,
          (fourierCoeff B G (Fin.append Q (Fin.append fixed T))) ^ 2) =
        ∑ p : (Fin t → V) × (Fin q → V), embeddedSummand p := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro Q _
    apply Finset.sum_congr rfl
    intro T _
    dsimp [embeddedSummand, coeffSummand, H]
    rw [hcoeff Q T]
  have hmap :
      (∑ p : (Fin t → V) × (Fin q → V), embeddedSummand p) =
        ∑ S ∈ (Finset.univ.map ⟨embed, hinj⟩), coeffSummand (Fin.cons A S) := by
    simp [embeddedSummand, embed]
  have hsubset :
      (∑ p : (Fin t → V) × (Fin q → V), embeddedSummand p) ≤
        ∑ S : Fin (t + q) → V, coeffSummand (Fin.cons A S) := by
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg
      (s := Finset.univ.map ⟨embed, hinj⟩) (fun S => sq_nonneg _)
  have hlemma319 :
      (∑ S : Fin (t + q) → V, coeffSummand (Fin.cons A S)) ≤
        (((2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps) /
          (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))) := by
    dsimp [coeffSummand, H]
    exact sum_fourierCoeff_zoomLevel_succ_fixedCharacter_sq_le_j1_paper
      (r := t + q) (n := n) B hB hF hpr h01 A
  change
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B G (Fin.append fixed T) x) ^ 2) ≤
      (((2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps) /
        (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n)))
  rw [hparseval]
  rw [hdouble_eq]
  exact hsubset.trans hlemma319

/--
The `s = 0`, fixed-character `p = 1` base slice of TR18-006 Lemma 3.20 with
the coarser displayed `2^(6r³)` numerator, where `r = t + q + 1`.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_final
    {t q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((t + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((t + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (recastTupleFunction
              (by omega : t + (1 + q) = (t + q) + 1)
              (zoomLevel ((t + q) + 1) n F))
            (Fin.append (fun _ : Fin 1 => A) T) x) ^ 2) ≤
      (((2 : ℝ) ^ (6 * ((t + q) + 1) * ((t + q) + 1) * ((t + q) + 1)) * eps) /
        (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))) := by
  have hbase :=
    avg_sum_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_j1_paper
      B hB hF hpr h01 A
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hconst :
      (2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) ≤
        (2 : ℝ) ^ (6 * ((t + q) + 1) * ((t + q) + 1) * ((t + q) + 1)) := by
    simpa [Nat.zero_mul, Nat.zero_add] using
      lemma320_constant_le_final 0 ((t + q) + 1) (Nat.zero_le ((t + q) + 1))
  have hnum :
      (2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps ≤
        (2 : ℝ) ^ (6 * ((t + q) + 1) * ((t + q) + 1) * ((t + q) + 1)) * eps := by
    exact mul_le_mul_of_nonneg_right hconst heps_nonneg
  exact hbase.trans
    (div_le_div_of_nonneg_right hnum (by positivity))

/--
The `s = 0`, `p = 1` base slice of TR18-006 Lemma 3.20, summed over all fixed
characters.

This is the all-character form of
`avg_sum_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_j1_paper`; the
only additional cost is the finite multiplicity `|V|`.
-/
theorem avg_sum_all_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_j1_paper
    {t q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((t + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((t + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ A : V, ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (recastTupleFunction
              (by omega : t + (1 + q) = (t + q) + 1)
              (zoomLevel ((t + q) + 1) n F))
            (Fin.append (fun _ : Fin 1 => A) T) x) ^ 2) ≤
      (Fintype.card V : ℝ) *
        (((2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps) /
          (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))) := by
  classical
  let hlen : t + (1 + q) = (t + q) + 1 := by omega
  let G : HVertex (Fin (t + (1 + q))) V → ℝ :=
    recastTupleFunction hlen (zoomLevel ((t + q) + 1) n F)
  let bound : ℝ :=
    ((2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps) /
      (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))
  change
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ A : V, ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B G
            (Fin.append (fun _ : Fin 1 => A) T) x) ^ 2) ≤
      (Fintype.card V : ℝ) * bound
  rw [Probability.avg_sum_comm]
  calc
    (∑ A : V, Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B G
            (Fin.append (fun _ : Fin 1 => A) T) x) ^ 2))
        ≤ ∑ _A : V, bound := by
          apply Finset.sum_le_sum
          intro A _
          dsimp [G, bound]
          exact avg_sum_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_j1_paper
            B hB hF hpr h01 A
    _ = (Fintype.card V : ℝ) * bound := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/--
All-character `p = 1` base slice of TR18-006 Lemma 3.20 with the coarser
displayed `2^(6r³)` numerator, with an extra factor `|V|` from summing over the fixed
character.
-/
theorem avg_sum_all_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_final
    {t q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (((t + q) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F ((t + q) + 1) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ A : V, ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (recastTupleFunction
              (by omega : t + (1 + q) = (t + q) + 1)
              (zoomLevel ((t + q) + 1) n F))
            (Fin.append (fun _ : Fin 1 => A) T) x) ^ 2) ≤
      (Fintype.card V : ℝ) *
        (((2 : ℝ) ^ (6 * ((t + q) + 1) * ((t + q) + 1) * ((t + q) + 1)) * eps) /
          (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))) := by
  have hbase :=
    avg_sum_all_prefixFourierCoefficientFunction_zoomLevel_p1_sq_le_j1_paper
      B hB hF hpr h01
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hconst :
      (2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) ≤
        (2 : ℝ) ^ (6 * ((t + q) + 1) * ((t + q) + 1) * ((t + q) + 1)) := by
    simpa [Nat.zero_mul, Nat.zero_add] using
      lemma320_constant_le_final 0 ((t + q) + 1) (Nat.zero_le ((t + q) + 1))
  have hnum :
      (2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps ≤
        (2 : ℝ) ^ (6 * ((t + q) + 1) * ((t + q) + 1) * ((t + q) + 1)) * eps := by
    exact mul_le_mul_of_nonneg_right hconst heps_nonneg
  have hratio :
      (((2 : ℝ) ^ (4 * ((t + q) + 1) * ((t + q) + 1)) * eps) /
          (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))) ≤
        (((2 : ℝ) ^ (6 * ((t + q) + 1) * ((t + q) + 1) * ((t + q) + 1)) * eps) /
          (2 : ℝ) ^ (((t + q) + 2) * (((t + q) + 1) + n))) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  exact hbase.trans
    (mul_le_mul_of_nonneg_left hratio (by exact_mod_cast Nat.zero_le (Fintype.card V)))


end Grassmann.Pseudorandom
