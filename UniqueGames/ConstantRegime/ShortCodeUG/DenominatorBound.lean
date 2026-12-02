import UniqueGames.ConstantRegime.ShortCodeUG.Efficiency

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.DenominatorBound

Explicit denominator-size bounds for the rational shortcode verifier.

Each rational triple weight has denominator bounded by an explicit expression in the rational
parameter denominator and finite instance sizes.  A product over the triple point samples then
bounds the global common denominator.  This coarse product bound is not itself a polynomial-size
estimate.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- A coarse denominator bound for one rational triple weight. -/
def longCodeVerifierTripleWeightRatDenBound
    {q R D : ℕ} (G : LongCodeOuter R D) (ρ : ℚ) : ℕ :=
  (ρ.den * (ρ.den * q)) ^ R * Fintype.card G.U * q ^ R * D ^ 2

/-- A coarse denominator bound for the shortcode verifier's global common denominator. -/
def longCodeVerifierShortCodeCommonDenExplicitBound
    {q n D : ℕ} (G : LongCodeOuter (n + 1) D) (ρ : ℚ) : ℕ :=
  (longCodeVerifierTripleWeightRatDenBound (q := q) (R := n + 1) (D := D) G ρ) ^
    (q ^ (n + 1) * q ^ (n + 1))

theorem longCodeVerifierTripleWeightRatDenBound_pos
    {q R D : ℕ} [NeZero q] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℚ) :
    0 < longCodeVerifierTripleWeightRatDenBound (q := q) (R := R) (D := D) G ρ := by
  have hcoord : 0 < ρ.den * (ρ.den * q) :=
    Nat.mul_pos (Rat.den_pos ρ) (Nat.mul_pos (Rat.den_pos ρ) (NeZero.pos q))
  have hkernel : 0 < (ρ.den * (ρ.den * q)) ^ R := pow_pos hcoord R
  have hU : 0 < Fintype.card G.U := Fintype.card_pos
  have hqR : 0 < q ^ R := pow_pos (NeZero.pos q) R
  have hD2 : 0 < D ^ 2 := pow_pos (NeZero.pos D) 2
  unfold longCodeVerifierTripleWeightRatDenBound
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hkernel hU) hqR) hD2

theorem longCodeVerifierShortCodeCommonDenExplicitBound_pos
    {q n D : ℕ} [NeZero q] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    (ρ : ℚ) :
    0 < longCodeVerifierShortCodeCommonDenExplicitBound (q := q) (n := n) (D := D) G ρ := by
  unfold longCodeVerifierShortCodeCommonDenExplicitBound
  exact pow_pos
    (longCodeVerifierTripleWeightRatDenBound_pos (q := q) (R := n + 1) (D := D) G ρ)
    (q ^ (n + 1) * q ^ (n + 1))

theorem rat_den_mul_dvd_of_dvd {a b : ℚ} {A B : ℕ}
    (ha : a.den ∣ A) (hb : b.den ∣ B) :
    (a * b).den ∣ A * B := by
  exact (Rat.mul_den_dvd a b).trans (Nat.mul_dvd_mul ha hb)

theorem rat_den_prod_dvd_prod_den {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∏ a ∈ s, f a).den ∣ ∏ a ∈ s, (f a).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp [ha]
      exact (Rat.mul_den_dvd (f a) (∏ x ∈ s, f x)).trans
        (Nat.mul_dvd_mul_left (f a).den ih)

theorem longCodeCoordKernelRat_den_dvd_bound
    {q : ℕ} [NeZero q] (ρ : ℚ) (x y : LongCodeValue q) :
    (longCodeCoordKernelRat (q := q) ρ x y).den ∣ ρ.den * (ρ.den * q) := by
  have hsub : (1 - ρ).den ∣ ρ.den := by
    have hden : (1 - ρ).den = ρ.den := by
      calc
        (1 - ρ).den = (-(ρ - 1)).den := by ring_nf
        _ = (ρ - 1).den := by simp
        _ = ρ.den := by simp
    rw [hden]
  have hdiv0 : ((1 - ρ) / (q : ℚ)).den ∣ (1 - ρ).den * ((q : ℚ)⁻¹).den := by
    rw [div_eq_mul_inv]
    exact Rat.mul_den_dvd (1 - ρ) ((q : ℚ)⁻¹)
  have hinv : ((q : ℚ)⁻¹).den = q := by
    exact Rat.inv_natCast_den_of_pos (NeZero.pos q)
  have hdiv : ((1 - ρ) / (q : ℚ)).den ∣ ρ.den * q := by
    rw [hinv] at hdiv0
    exact hdiv0.trans (Nat.mul_dvd_mul_right hsub q)
  by_cases hxy : y = x
  · have hadd :
        (ρ + (1 - ρ) / (q : ℚ)).den ∣
          ρ.den * ((1 - ρ) / (q : ℚ)).den :=
      Rat.add_den_dvd ρ ((1 - ρ) / (q : ℚ))
    have hmul :
        ρ.den * ((1 - ρ) / (q : ℚ)).den ∣ ρ.den * (ρ.den * q) := by
      exact Nat.mul_dvd_mul_left ρ.den hdiv
    simp [longCodeCoordKernelRat, hxy]
    exact hadd.trans hmul
  · have hmul : ρ.den * q ∣ ρ.den * (ρ.den * q) := by
      exact Nat.dvd_mul_left (ρ.den * q) ρ.den
    simp [longCodeCoordKernelRat, hxy]
    exact hdiv.trans hmul

theorem longCodeKernelRat_den_dvd_bound
    {q R : ℕ} [NeZero q] (ρ : ℚ) (x y : LongCodePoint q R) :
    (longCodeKernelRat (q := q) (R := R) ρ x y).den ∣ (ρ.den * (ρ.den * q)) ^ R := by
  have hprod := rat_den_prod_dvd_prod_den (Finset.univ : Finset (Fin R))
    (fun i => longCodeCoordKernelRat (q := q) ρ (x i) (y i))
  have hcoords :
      (∏ i : Fin R, (longCodeCoordKernelRat (q := q) ρ (x i) (y i)).den) ∣
        (∏ _i : Fin R, ρ.den * (ρ.den * q)) := by
    exact Finset.prod_dvd_prod_of_dvd _ _
      (fun i _hi => longCodeCoordKernelRat_den_dvd_bound (q := q) ρ (x i) (y i))
  have hconst : (∏ _i : Fin R, ρ.den * (ρ.den * q)) = (ρ.den * (ρ.den * q)) ^ R := by
    simp
  rw [longCodeKernelRat]
  exact hprod.trans (by rw [hconst] at hcoords; exact hcoords)

theorem longCodeVerifierTripleWeightRat_den_dvd_bound
    {q R D : ℕ} [NeZero q] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℚ) (x y : LongCodePoint q R) :
    (longCodeVerifierTripleWeightRat (q := q) (R := R) G ρ x y).den ∣
      longCodeVerifierTripleWeightRatDenBound (q := q) (R := R) (D := D) G ρ := by
  let k : ℚ := longCodeKernelRat (q := q) (R := R) ρ x y
  let u : ℚ := (Fintype.card G.U : ℚ)⁻¹
  let xp : ℚ := (Fintype.card (LongCodePoint q R) : ℚ)⁻¹
  let kk : ℚ := (Fintype.card (Fin D × Fin D) : ℚ)⁻¹
  have hk : k.den ∣ (ρ.den * (ρ.den * q)) ^ R := by
    exact longCodeKernelRat_den_dvd_bound (q := q) (R := R) ρ x y
  have hu : u.den ∣ Fintype.card G.U := by
    change (((Fintype.card G.U : ℚ)⁻¹).den ∣ Fintype.card G.U)
    have hpos : 0 < Fintype.card G.U := Fintype.card_pos
    rw [Rat.inv_natCast_den_of_pos hpos]
  have hxden : xp.den ∣ q ^ R := by
    change (((Fintype.card (LongCodePoint q R) : ℚ)⁻¹).den ∣ q ^ R)
    have hcard : Fintype.card (LongCodePoint q R) = q ^ R := by
      simp
    have hpos : 0 < q ^ R := pow_pos (NeZero.pos q) R
    rw [hcard, Rat.inv_natCast_den_of_pos hpos]
  have hkk : kk.den ∣ D ^ 2 := by
    change (((Fintype.card (Fin D × Fin D) : ℚ)⁻¹).den ∣ D ^ 2)
    have hcard : Fintype.card (Fin D × Fin D) = D ^ 2 := by
      simp [pow_two]
    have hpos : 0 < D ^ 2 := pow_pos (NeZero.pos D) 2
    rw [hcard, Rat.inv_natCast_den_of_pos hpos]
  have hku : (k * u).den ∣ (ρ.den * (ρ.den * q)) ^ R * Fintype.card G.U :=
    rat_den_mul_dvd_of_dvd hk hu
  have hkux : (k * u * xp).den ∣
      ((ρ.den * (ρ.den * q)) ^ R * Fintype.card G.U) * q ^ R :=
    rat_den_mul_dvd_of_dvd hku hxden
  have hkuxk : (k * u * xp * kk).den ∣
      (((ρ.den * (ρ.den * q)) ^ R * Fintype.card G.U) * q ^ R) * D ^ 2 :=
    rat_den_mul_dvd_of_dvd hkux hkk
  unfold longCodeVerifierTripleWeightRat longCodeVerifierTripleWeightRatDenBound
  change (k * u * xp * kk).den ∣ (ρ.den * (ρ.den * q)) ^ R * Fintype.card G.U * q ^ R * D ^ 2
  exact hkuxk

theorem longCodeVerifierShortCodeCommonDen_dvd_explicitBound
    {q n D : ℕ} [NeZero q] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    (ρ : ℚ) :
    longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ ∣
      longCodeVerifierShortCodeCommonDenExplicitBound (q := q) (n := n) (D := D) G ρ := by
  classical
  let B : ℕ :=
    longCodeVerifierTripleWeightRatDenBound (q := q) (R := n + 1) (D := D) G ρ
  unfold longCodeVerifierShortCodeCommonDen longCodeVerifierShortCodeCommonDenExplicitBound
  change
    (∏ s : LongCodeVerifierTriplePointSample q n,
      (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ s.1 s.2).den) ∣
        B ^ (q ^ (n + 1) * q ^ (n + 1))
  have hprod :
      (∏ s : LongCodeVerifierTriplePointSample q n,
        (longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ s.1 s.2).den) ∣
          ∏ _s : LongCodeVerifierTriplePointSample q n, B := by
    exact Finset.prod_dvd_prod_of_dvd _ _
      (fun s _hs =>
        longCodeVerifierTripleWeightRat_den_dvd_bound
          (q := q) (R := n + 1) (D := D) G ρ s.1 s.2)
  have hconst :
      (∏ _s : LongCodeVerifierTriplePointSample q n, B) =
        B ^ (q ^ (n + 1) * q ^ (n + 1)) := by
    rw [Finset.prod_const, Finset.card_univ, fintype_card_longCodeVerifierTriplePointSample]
  rw [← hconst]
  exact hprod

theorem longCodeVerifierShortCodeCommonDen_le_explicitBound
    {q n D : ℕ} [NeZero q] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    (ρ : ℚ) :
    longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ ≤
      longCodeVerifierShortCodeCommonDenExplicitBound (q := q) (n := n) (D := D) G ρ := by
  exact Nat.le_of_dvd
    (longCodeVerifierShortCodeCommonDenExplicitBound_pos (q := q) (n := n) (D := D) G ρ)
    (longCodeVerifierShortCodeCommonDen_dvd_explicitBound
      (q := q) (n := n) (D := D) G ρ)

end

end UniqueGames.ConstantRegime
