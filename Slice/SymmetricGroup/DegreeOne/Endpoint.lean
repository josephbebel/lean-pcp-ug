import Slice.SymmetricGroup.DegreeOne.Bridge
import Slice.SymmetricGroup.PBiased.DegreeOneMoment

/-!
# Theorem 2.9 of Braverman–Khot–Minzer in degree one

Hypercontractivity on `S_n` for functions of degree at most one: an `ε`-pseudo-random `F`
satisfies `E[F⁴] ≤ 2^40 ε²` (`hypercontractivity_symmetricGroup_degree_one`). This is the
degree-one case of Theorem 2.9 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC
TR19-141). The proof writes `F = c + ∑_i A_{i,π(i)}` with a doubly normalized matrix `A`
(`DegreeOneBridge.degreeOne_decomposition`), bounds `c` and the entries of `A` through
pseudo-randomness, bounds the fourth moment of the matrix part by its no-singleton sum
(`DegreeOneEndpoint.degreeOne_permFourthMoment_le_H`, evaluated by `degreeOne_carrier_scalar`),
and combines the two parts with `(x + y)⁴ ≤ 8(x⁴ + y⁴)`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

open UniqueGames.RichGames

/-- The no-singleton sum of the degree-one weights of a matrix `A` equals
`n⁻¹·∑_{i,j} A_{ij}⁴ + 3n⁻²·∑ A_{ij}²·A_{kl}²`, the last sum over the pairs of distinct
entries indexed by `degreeOnePairDistinct n`. -/
lemma degreeOne_carrier_scalar {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ c ∈ pairConfigNoSingleton 1 n,
      DegreeOneHCarrier.degreeOneHWeight A c) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, A i j ^ 4) +
        3 * ((n : ℝ)⁻¹)^2 *
          (∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
            A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) := by
  rw [← DegreeOneHCarrier.degreeOneHCarrier_sum_eq A,
    DegreeOneHCarrier.degreeOneHCarrier_sum_formula]
  have habs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    calc
      |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have hfirst :
      (∑ q : Fin n × Fin n, (n : ℝ)⁻¹ * |A q.1 q.2| ^ 4) =
        (∑ i : Fin n, ∑ j : Fin n, A i j ^ 4) * (n : ℝ)⁻¹ := by
    calc
      (∑ q : Fin n × Fin n, (n : ℝ)⁻¹ * |A q.1 q.2| ^ 4) =
          ∑ q : Fin n × Fin n, (n : ℝ)⁻¹ * A q.1 q.2 ^ 4 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [habs]
      _ = (n : ℝ)⁻¹ * ∑ q : Fin n × Fin n, A q.1 q.2 ^ 4 := by
        rw [Finset.mul_sum]
      _ = (∑ i : Fin n, ∑ j : Fin n, A i j ^ 4) * (n : ℝ)⁻¹ := by
        rw [Fintype.sum_prod_type]
        ring
  have hsecond :
      (∑ t0 : Fin 3, ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
          ((n : ℝ)⁻¹)^2 * |A z.1.1.1 z.1.1.2| ^ 2 *
            |A z.1.2.1 z.1.2.2| ^ 2) =
          3 * (∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
            A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) *
            (n : ℝ)⁻¹ ^ 2 := by
    simp only [sq_abs]
    rw [show (∑ t0 : Fin 3, ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
          ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
            A z.1.2.1 z.1.2.2 ^ 2) =
          3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
            ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
              A z.1.2.1 z.1.2.2 ^ 2 by
            simp]
    calc
      3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
            ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
              A z.1.2.1 z.1.2.2 ^ 2 =
        3 * ((n : ℝ)⁻¹)^2 *
              ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by
          calc
            3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
                  A z.1.2.1 z.1.2.2 ^ 2 =
                3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                  ((n : ℝ)⁻¹)^2 *
                    (A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) := by
              apply congrArg (fun u : ℝ => 3 * u)
              apply Finset.sum_congr rfl
              intro z hz
              ring
            _ = 3 * ((n : ℝ)⁻¹)^2 *
                ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                  A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by
              calc
                3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                    ((n : ℝ)⁻¹)^2 *
                      (A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) =
                    3 * (((n : ℝ)⁻¹)^2 *
                      ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                        A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) := by
                  congr 1
                  exact (Finset.mul_sum
                    (univ : Finset (DegreeOneHCarrier.degreeOnePairDistinct n))
                    (fun z : DegreeOneHCarrier.degreeOnePairDistinct n =>
                      A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2)
                    (((n : ℝ)⁻¹)^2)).symm
                _ = 3 * ((n : ℝ)⁻¹)^2 *
                    ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                      A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by ring
        _ = 3 * (∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
              A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) *
              (n : ℝ)⁻¹ ^ 2 := by ring
  rw [hfirst, hsecond]
  ring

lemma fourth_power_add_le (x y : ℝ) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have hsq : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (x - y)]
  have hsq2 : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
    simpa [pow_two] using
      (mul_self_le_mul_self (sq_nonneg (x + y)) hsq)
  have hsum : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  nlinarith [hsq2, hsum]

/-- Theorem 2.9 of Braverman–Khot–Minzer (ECCC TR19-141) in degree one: for `n ≥ 3`, an
`ε`-pseudo-random `F` of degree at most one on `S_n` has `E[F⁴] ≤ 2^40 ε²`. -/
theorem hypercontractivity_symmetricGroup_degree_one {n : ℕ} {ε : ℝ}
    (hn : 3 ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (hdeg : F ∈ Slice.SymmetricGroup.permDegreeLE n 1)
    (hpr : Slice.SymmetricGroup.IsPseudoRandomPerm 1 ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (2 : ℝ) ^ 40 * ε ^ 2 := by
  obtain ⟨a, hrep⟩ := exists_isLayeredNormalizedRepresentation 1 F hdeg
  obtain ⟨c, hdecomp⟩ := DegreeOneBridge.degreeOne_decomposition hrep
  let A : Fin n → Fin n → ℝ := DegreeOneBridge.degreeOneMatrix (a 1)
  have hdecompA : ∀ π : Equiv.Perm (Fin n),
      F π = c + ∑ i : Fin n, A i (π i) := by
    intro π
    simpa [A] using hdecomp π
  have ha1 : Slice.SymmetricGroup.IsNormalizedRepresentation (a 1) := hrep.1 1
  have hrow : ∀ i : Fin n, ∑ j : Fin n, A i j = 0 := by
    intro i
    dsimp [A]
    exact Slice.SymmetricGroup.target_sum_zero_degreeOne (a 1) ha1 i
  have hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = 0 := by
    intro j
    dsimp [A]
    exact Slice.SymmetricGroup.source_sum_zero_degreeOne (a 1) ha1 j
  have hglobal := DegreeOneBridge.degreeOne_global_sq_le_of_pseudoRandom
    (n := n) (by omega) F hpr
  have hglobal_nonneg :
      0 ≤ (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    positivity
  have hεnonneg : 0 ≤ ε := hglobal_nonneg.trans hglobal
  have hcardpos :
      (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    positivity
  have hGsum :
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) ≤
        ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    (div_le_iff₀ hcardpos).mp hglobal
  have hGcs :
      (∑ π : Equiv.Perm (Fin n), F π) ^ 2 ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ∑ π : Equiv.Perm (Fin n), F π ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hGmean_sq :
      ((∑ π : Equiv.Perm (Fin n), F π) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ^ 2 ≤ ε := by
    have hmul :
        (∑ π : Equiv.Perm (Fin n), F π) ^ 2 ≤
          ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 := by
      calc
        (∑ π : Equiv.Perm (Fin n), F π) ^ 2 ≤
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              ∑ π : Equiv.Perm (Fin n), F π ^ 2 := hGcs
        _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              (ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hGsum (le_of_lt hcardpos)
        _ = ε * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 := by ring
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hcardpos)).2 hmul
  have hc_sq : c ^ 2 ≤ ε := by
    have hmean := DegreeOneBridge.degreeOne_mean_eq_constant c F A hdecompA hrow
    rw [hmean] at hGmean_sq
    exact hGmean_sq
  have hentry : ∀ i j : Fin n, A i j ^ 2 ≤ 4 * ε :=
    DegreeOneBridge.degreeOne_entry_sq_le_of_pseudoRandom
      (n := n) (by omega) F A hdecompA hrow hcol hpr
  let V : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2
  let R : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j ^ 4
  let Q : ℝ := ∑ z : Slice.SymmetricGroup.DegreeOneHCarrier.degreeOnePairDistinct n,
    A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2
  let t : ℝ := (n : ℝ)⁻¹
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  have hVnonneg : 0 ≤ V := by
    dsimp [V]
    positivity
  have hformula := DegreeOneBridge.degreeOne_global_sq_formula
    (n := n) (by omega) F c A hdecompA hrow hcol
  have hformulaV :
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      c ^ 2 + (1 / ((n - 1 : ℕ) : ℝ)) * V := by
    simpa [V] using hformula
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hnm1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hcoef : (1 / (n : ℝ)) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ hnpos hnm1pos).2
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    linarith
  have hVnm1 : (1 / ((n - 1 : ℕ) : ℝ)) * V ≤ ε := by
    have hbound :
        c ^ 2 + (1 / ((n - 1 : ℕ) : ℝ)) * V ≤ ε := by
      rw [← hformulaV]
      exact hglobal
    nlinarith [sq_nonneg c]
  have hV : t * V ≤ ε := by
    have hscale : (1 / (n : ℝ)) * V ≤
        (1 / ((n - 1 : ℕ) : ℝ)) * V := by
      exact mul_le_mul_of_nonneg_right hcoef hVnonneg
    simpa [t, one_div] using hscale.trans hVnm1
  have hRpoint : ∀ i j : Fin n, A i j ^ 4 ≤
      (4 * ε) * A i j ^ 2 := by
    intro i j
    calc
      A i j ^ 4 = (A i j ^ 2) * (A i j ^ 2) := by ring
      _ ≤ (4 * ε) * A i j ^ 2 :=
        mul_le_mul_of_nonneg_right (hentry i j) (sq_nonneg (A i j))
  have hRbound : R ≤ (4 * ε) * V := by
    dsimp [R, V]
    calc
      (∑ i : Fin n, ∑ j : Fin n, A i j ^ 4) ≤
          ∑ i : Fin n, ∑ j : Fin n, (4 * ε) * A i j ^ 2 := by
        exact Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_sum (fun j _ => hRpoint i j))
      _ = (4 * ε) * (∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) := by
        simp_rw [Finset.mul_sum]
  have hR : t * R ≤ 4 * ε ^ 2 := by
    have hleft : t * R ≤ t * ((4 * ε) * V) :=
      mul_le_mul_of_nonneg_left hRbound ht
    have hright : (4 * ε) * (t * V) ≤ (4 * ε) * ε :=
      mul_le_mul_of_nonneg_left hV (by nlinarith)
    calc
      t * R ≤ t * ((4 * ε) * V) := hleft
      _ = (4 * ε) * (t * V) := by ring
      _ ≤ (4 * ε) * ε := hright
      _ = 4 * ε ^ 2 := by ring
  have hQbound : Q ≤ V ^ 2 := by
    dsimp [Q, V]
    simpa only [Fintype.sum_prod_type] using
      (Slice.SymmetricGroup.DegreeOneHCarrier.degreeOnePairDistinct_sq_sum_le A)
  have hTVnonneg : 0 ≤ t * V := mul_nonneg ht hVnonneg
  have hTVsq : (t * V) ^ 2 ≤ ε ^ 2 := by
    simpa [pow_two] using (mul_self_le_mul_self hTVnonneg hV)
  have hQ : Q * t ^ 2 ≤ ε ^ 2 := by
    have hscale : Q * t ^ 2 ≤ V ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_right hQbound (sq_nonneg t)
    calc
      Q * t ^ 2 ≤ V ^ 2 * t ^ 2 := hscale
      _ = (t * V) ^ 2 := by ring
      _ ≤ ε ^ 2 := hTVsq
  have hbase : t * R + 3 * Q * t ^ 2 ≤ 7 * ε ^ 2 := by
    nlinarith [hR, hQ]
  have hmat := Slice.SymmetricGroup.DegreeOneEndpoint.degreeOne_permFourthMoment_le_H
    (n := n) hn A hrow hcol
  have hscalar :
      (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        (1 + 1000000 / (n : ℝ)) * (t * R + 3 * Q * t ^ 2) := by
    calc
      (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
          (1 + 1000000 / (n : ℝ)) *
            ∑ c ∈ Slice.SymmetricGroup.pairConfigNoSingleton 1 n,
              Slice.SymmetricGroup.DegreeOneHCarrier.degreeOneHWeight A c := hmat
      _ = (1 + 1000000 / (n : ℝ)) * (t * R + 3 * Q * t ^ 2) := by
        rw [degreeOne_carrier_scalar]
        dsimp [R, Q, t]
        ring
  have hfac : 0 ≤ 1 + 1000000 / (n : ℝ) := by positivity
  have hfacupper : 1 + 1000000 / (n : ℝ) ≤ 1000001 := by
    have hnone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hfrac : 1000000 / (n : ℝ) ≤ (1000000 : ℝ) := by
      apply (div_le_iff₀ hnpos).2
      nlinarith
    linarith
  have hf1 :
      (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        7000007 * ε ^ 2 := by
    calc
      (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
          (1 + 1000000 / (n : ℝ)) * (7 * ε ^ 2) :=
        hscalar.trans (mul_le_mul_of_nonneg_left hbase hfac)
      _ ≤ 1000001 * (7 * ε ^ 2) :=
        mul_le_mul_of_nonneg_right hfacupper (by positivity)
      _ = 7000007 * ε ^ 2 := by ring
  have hc4 : c ^ 4 ≤ ε ^ 2 := by
    have hsq : (c ^ 2) ^ 2 ≤ ε ^ 2 := by
      simpa [pow_two] using (mul_self_le_mul_self (sq_nonneg c) hc_sq)
    calc
      c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ ≤ ε ^ 2 := hsq
  have hpoint : ∀ π : Equiv.Perm (Fin n), F π ^ 4 ≤
      8 * (c ^ 4 + (∑ i : Fin n, A i (π i)) ^ 4) := by
    intro π
    rw [hdecompA π]
    exact fourth_power_add_le c _
  have hsumF :
      (∑ π : Equiv.Perm (Fin n), F π ^ 4) ≤
        8 * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ 4 +
          ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) := by
    calc
      (∑ π : Equiv.Perm (Fin n), F π ^ 4) ≤
          ∑ π : Equiv.Perm (Fin n),
            8 * (c ^ 4 + (∑ i : Fin n, A i (π i)) ^ 4) :=
        Finset.sum_le_sum (fun π _ => hpoint π)
      _ = 8 * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ 4 +
          ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp
  have hfull :
      (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        56000064 * ε ^ 2 := by
    calc
      (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
          (8 * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * c ^ 4 +
            ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4)) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
        div_le_div_of_nonneg_right hsumF (le_of_lt hcardpos)
      _ = 8 * (c ^ 4 +
          (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
        field_simp [ne_of_gt hcardpos]
      _ ≤ 8 * (ε ^ 2 + 7000007 * ε ^ 2) := by
        gcongr
      _ = 56000064 * ε ^ 2 := by ring
  calc
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        56000064 * ε ^ 2 := hfull
    _ ≤ (2 : ℝ) ^ 40 * ε ^ 2 := by
      have hconstant : (56000064 : ℝ) ≤ (2 : ℝ) ^ 40 := by norm_num
      exact mul_le_mul_of_nonneg_right hconstant (sq_nonneg ε)

end

end Slice.SymmetricGroup
