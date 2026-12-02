import PCP.ABSSW.Section7.ConcreteVerifier
import PCP.DFKRS.Extensions.Linearization

/-!
# Resource bounds for corrected Section 7

Counting bounds for the corrected verifier of Section 7 of ABSSW (ECCC TR26-134). The
number of degree-Hadamard queries of degree at most `r` in `t` variables is bounded by a
stars-and-bars count; from this the file bounds the sample spaces of Algorithms 5--8, giving
`O(log n)` random bits, and the eight stored proof tables, giving polynomial proof length at the
concrete parameters of `PCP.ABSSW.Section7.Parameters`.
-/

namespace PCP.ABSSW
section

noncomputable section

/-- Total-degree monomials inject into coordinatewise exponent vectors. -/
theorem card_degreeHadamardMonomial_le (t r : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t r) :=
      degreeHadamardMonomialFintype t r
    Fintype.card (DegreeHadamardMonomial t r) ≤ (r + 1) ^ t := by
  let : Fintype (DegreeHadamardMonomial t r) :=
    degreeHadamardMonomialFintype t r
  calc
    Fintype.card (DegreeHadamardMonomial t r) ≤
        Fintype.card (Fin t → Fin (r + 1)) :=
      Fintype.card_le_of_injective (degreeHadamardMonomialCoordinates t r)
        (degreeHadamardMonomialCoordinates_injective t r)
    _ = (r + 1) ^ t := by simp

/-- The stars-and-bars count retains the fixed total-degree parameter: there
are at most `(t+r)^r` monomials of total degree at most `r` in `t` variables.
This is the resource bound used by the corrected verifier, unlike the looser
coordinatewise injection above. -/
theorem card_degreeHadamardMonomial_le_starsBars (t r : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t r) :=
      degreeHadamardMonomialFintype t r
    Fintype.card (DegreeHadamardMonomial t r) ≤ (t + r) ^ r := by
  let : Fintype (DegreeHadamardMonomial t r) :=
    degreeHadamardMonomialFintype t r
  let e : DegreeHadamardMonomial t r ≃
      {d : Fin t →₀ ℕ | d ∈ PCP.DFKRS.Extensions.monomialFinset t r} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro d
      change d.sum (fun _ e => e) ≤ r ↔
        d ∈ PCP.DFKRS.Extensions.monomialFinset t r
      rw [PCP.DFKRS.Extensions.mem_monomialFinset, Finsupp.degree_apply]
      rfl)
  calc
    Fintype.card (DegreeHadamardMonomial t r) =
        Fintype.card {d : Fin t →₀ ℕ |
          d ∈ PCP.DFKRS.Extensions.monomialFinset t r} :=
      Fintype.card_congr e
    _ = (PCP.DFKRS.Extensions.monomialFinset t r).card :=
      Fintype.card_coe _
    _ = PCP.DFKRS.Extensions.linDim r t :=
      PCP.DFKRS.Extensions.monomialFinset_card_eq_linDim t r
    _ = Nat.choose (t + r) r := by
      unfold PCP.DFKRS.Extensions.linDim
      rw [show r + t = t + r by omega, Nat.choose_symm_add]
    _ ≤ (t + r) ^ r := Nat.choose_le_pow _ _

/-- A degree-Hadamard query has one bit for each bounded monomial, hence has
the displayed finite cardinal upper bound. -/
theorem card_degreeHadamardQuery_le (t r : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t r) :=
      degreeHadamardMonomialFintype t r
    letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
    Fintype.card (DegreeHadamardQuery t r) ≤ 2 ^ ((r + 1) ^ t) := by
  let : Fintype (DegreeHadamardMonomial t r) :=
    degreeHadamardMonomialFintype t r
  let : Fintype (DegreeHadamardQuery t r) :=
    degreeHadamardQueryFintype t r
  rw [card_degreeHadamardQuery]
  exact Nat.pow_le_pow_right (by omega) (card_degreeHadamardMonomial_le t r)

/-- The corresponding degree-Hadamard query count with the fixed-degree
stars-and-bars bound retained. -/
theorem card_degreeHadamardQuery_le_starsBars (t r : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t r) :=
      degreeHadamardMonomialFintype t r
    letI : Fintype (DegreeHadamardQuery t r) :=
      degreeHadamardQueryFintype t r
    Fintype.card (DegreeHadamardQuery t r) ≤ 2 ^ ((t + r) ^ r) := by
  let : Fintype (DegreeHadamardMonomial t r) :=
    degreeHadamardMonomialFintype t r
  let : Fintype (DegreeHadamardQuery t r) :=
    degreeHadamardQueryFintype t r
  rw [card_degreeHadamardQuery]
  exact Nat.pow_le_pow_right (by omega) (card_degreeHadamardMonomial_le_starsBars t r)

/-- Every query degree used by the corrected Algorithm-8 sampler is at most
three, so its cardinality is bounded by one common fixed-degree factor. -/
theorem card_degreeHadamardQuery_le_common_starsBars (t r : ℕ) (hr : r ≤ 3) :
    letI : Fintype (DegreeHadamardMonomial t r) :=
      degreeHadamardMonomialFintype t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Fintype.card (DegreeHadamardQuery t r) ≤ 2 ^ ((t + 3) ^ 3) := by
  let : Fintype (DegreeHadamardMonomial t r) :=
    degreeHadamardMonomialFintype t r
  let : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  calc
    Fintype.card (DegreeHadamardQuery t r) ≤ 2 ^ ((t + r) ^ r) :=
      card_degreeHadamardQuery_le_starsBars t r
    _ ≤ 2 ^ ((t + 3) ^ 3) := by
      apply Nat.pow_le_pow_right (by omega)
      have hbase : t + r ≤ t + 3 := by omega
      have hpow : (t + r) ^ r ≤ (t + 3) ^ r :=
        Nat.pow_le_pow_left hbase r
      calc
        (t + r) ^ r ≤ (t + 3) ^ r := hpow
        _ ≤ (t + 3) ^ 3 := Nat.pow_le_pow_right (by omega) hr

/-- The degree-one Hadamard test uses three bounded degree-one queries. -/
theorem card_degreeHadamardTestSample_one_le_starsBars (t : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t 1) :=
      degreeHadamardMonomialFintype t 1
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Fintype.card (DegreeHadamardTestSample t 1) ≤ 2 ^ (3 * (t + 3) ^ 3) := by
  let : Fintype (DegreeHadamardMonomial t 1) :=
    degreeHadamardMonomialFintype t 1
  let : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  have hquery : Nat.card (DegreeHadamardQuery t 1) ≤ 2 ^ ((t + 3) ^ 3) := by
    rw [← Fintype.card_eq_nat_card]
    simpa using card_degreeHadamardQuery_le_common_starsBars t 1 (by omega)
  rw [Fintype.card_eq_nat_card]
  calc
    Nat.card (DegreeHadamardTestSample t 1) =
        Nat.card (DegreeHadamardQuery t 1) ^ 3 := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_pi]
      simp
      ring
    _ ≤ (2 ^ ((t + 3) ^ 3)) ^ 3 := Nat.pow_le_pow_left hquery 3
    _ = 2 ^ (3 * (t + 3) ^ 3) := by
      rw [← pow_mul]
      congr 1
      omega

/-- The degree-three Hadamard test uses five bounded queries of degrees at
most three. -/
theorem card_degreeHadamardTestSample_three_le_starsBars (t : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t 1) :=
      degreeHadamardMonomialFintype t 1
    letI : Fintype (DegreeHadamardMonomial t 2) :=
      degreeHadamardMonomialFintype t 2
    letI : Fintype (DegreeHadamardMonomial t 3) :=
      degreeHadamardMonomialFintype t 3
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    Fintype.card (DegreeHadamardTestSample t 3) ≤ 2 ^ (5 * (t + 3) ^ 3) := by
  let : Fintype (DegreeHadamardMonomial t 1) :=
    degreeHadamardMonomialFintype t 1
  let : Fintype (DegreeHadamardMonomial t 2) :=
    degreeHadamardMonomialFintype t 2
  let : Fintype (DegreeHadamardMonomial t 3) :=
    degreeHadamardMonomialFintype t 3
  let : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  let : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let : Fintype (DegreeHadamardTestSample t 1) :=
    degreeHadamardTestSampleFintype t 1
  let : Fintype (DegreeHadamardTestSample t 3) :=
    degreeHadamardTestSampleFintype t 3
  have h1 : Nat.card (DegreeHadamardQuery t 1) ≤ 2 ^ ((t + 3) ^ 3) := by
    rw [← Fintype.card_eq_nat_card]
    simpa using card_degreeHadamardQuery_le_common_starsBars t 1 (by omega)
  have h2 : Nat.card (DegreeHadamardQuery t 2) ≤ 2 ^ ((t + 3) ^ 3) := by
    rw [← Fintype.card_eq_nat_card]
    simpa using card_degreeHadamardQuery_le_common_starsBars t 2 (by omega)
  have h3 : Nat.card (DegreeHadamardQuery t 3) ≤ 2 ^ ((t + 3) ^ 3) := by
    rw [← Fintype.card_eq_nat_card]
    simpa using card_degreeHadamardQuery_le_common_starsBars t 3 (by omega)
  rw [Fintype.card_eq_nat_card]
  calc
    Nat.card (DegreeHadamardTestSample t 3) =
        Nat.card (DegreeHadamardQuery t 3) *
          Nat.card (DegreeHadamardQuery t 3) *
          Nat.card (DegreeHadamardQuery t 1) *
      (Nat.card (DegreeHadamardQuery t 1) *
            Nat.card (DegreeHadamardQuery t 2)) := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_pi]
      simp [Fin.prod_univ_two]
      ring
    _ ≤ 2 ^ ((t + 3) ^ 3) * 2 ^ ((t + 3) ^ 3) *
        2 ^ ((t + 3) ^ 3) *
        (2 ^ ((t + 3) ^ 3) * 2 ^ ((t + 3) ^ 3)) := by
      gcongr
    _ = (2 ^ ((t + 3) ^ 3)) ^ 5 := by ring
    _ = 2 ^ (5 * (t + 3) ^ 3) := by
      rw [← pow_mul]
      congr 1
      omega

/-- One Algorithm-5 sample space is bounded by its field coordinates,
one homogeneous character, and its two Algorithm-3 test samples. -/
theorem natCard_newLDTTestSample_le
    {F : Type*} [Field F] [Fintype F] (d m1 c t k B : ℕ)
    (htest : Nat.card (DegreeHadamardTestSample t k) ≤ B) :
    Nat.card (NewLDTTestSample (F := F) d m1 c t k) ≤
      Nat.card F ^ (2 * d + 2 * c * m1 + c + 3) * 2 ^ t * B ^ 2 := by
  let e : NewLDTTestSample (F := F) d m1 c t k ≃
      (Fin d → F) × ((Fin d → F) × ((Fin c × Fin m1 → F) ×
        ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
          (Fˣ × (HomogeneousHadamardQuery t ×
            (DegreeHadamardTestSample t k × DegreeHadamardTestSample t k))))))) :=
    {
      toFun := fun s => ⟨s.a, s.b, s.u, s.v, s.alpha, s.lambda, s.L,
        s.baseHadamardSample, s.lineHadamardSample⟩
      invFun := fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
        s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.2⟩
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        intro s
        rcases s with ⟨a, b, u, v, alpha, lambda, L, base, line⟩
        rfl
    }
  have hemb : Nat.card (Fin (c + 2) ↪ F) ≤ Nat.card F ^ (c + 2) := by
    calc
      Nat.card (Fin (c + 2) ↪ F) ≤ Nat.card (Fin (c + 2) → F) :=
        Nat.card_le_card_of_injective (fun a i => a i) (by
          intro a b hab
          ext i
          exact congrFun hab i)
      _ = Nat.card F ^ (c + 2) := by simp
  have hunits : Nat.card Fˣ ≤ Nat.card F :=
    Nat.card_le_card_of_injective (fun x : Fˣ => (x : F)) (by
      intro x y hxy
      exact Units.ext hxy)
  have hcardD : Nat.card (Fin d) = d := by simp
  have hcardCM : Nat.card (Fin c × Fin m1) = c * m1 := by simp
  have hhom : Nat.card (HomogeneousHadamardQuery t) = 2 ^ t := by
    simp [HomogeneousHadamardQuery]
  calc
    Nat.card (NewLDTTestSample (F := F) d m1 c t k) =
        Nat.card ((Fin d → F) × ((Fin d → F) × ((Fin c × Fin m1 → F) ×
          ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
            (Fˣ × (HomogeneousHadamardQuery t ×
              (DegreeHadamardTestSample t k × DegreeHadamardTestSample t k)))))))) :=
      Nat.card_congr e
    _ ≤ Nat.card F ^ (2 * d + 2 * c * m1 + c + 3) * 2 ^ t * B ^ 2 := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
        Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
        Nat.card_fun, Nat.card_fun (α := Fin c × Fin m1)]
      rw [hcardD, hcardCM, hhom]
      calc
        _ ≤ Nat.card F ^ d * (Nat.card F ^ d *
            (Nat.card F ^ (c * m1) * (Nat.card F ^ (c * m1) *
              (Nat.card F ^ (c + 2) * (Nat.card F *
                (2 ^ t * (B * B))))))) := by
          gcongr
        _ = Nat.card F ^ (2 * d + 2 * c * m1 + c + 3) * 2 ^ t * B ^ 2 := by
          rw [show B * B = B ^ 2 by ring]
          conv_rhs =>
            rw [show 2 * d + 2 * c * m1 + c + 3 =
              ((d + d) + (c * m1 + c * m1)) + ((c + 2) + 1) by ring]
            rw [Nat.pow_add]
            rw [Nat.pow_add]
            rw [Nat.pow_add]
            rw [Nat.pow_add]
            rw [Nat.pow_add]
            rw [Nat.pow_one]
          ring

/-- One corrected Algorithm-6 sampler is bounded by its field
coordinates and its single Algorithm-3 line test. -/
theorem natCard_weightedNewLCTestSample_le
    {F : Type*} [Field F] [Fintype F] (d m1 c t k B : ℕ)
    (htest : Nat.card (DegreeHadamardTestSample t k) ≤ B) :
    Nat.card (WeightedNewLCTestSample (F := F) d m1 c t k) ≤
      Nat.card F ^ (d + 2 * c * m1 + c + 3) * B := by
  let e : WeightedNewLCTestSample (F := F) d m1 c t k ≃
      (Fin d → F) × ((Fin c × Fin m1 → F) × ((Fin c × Fin m1 → F) ×
        ((Fin (c + 2) ↪ F) × (Fˣ × DegreeHadamardTestSample t k)))) :=
    {
      toFun := fun s => ⟨s.b, s.u, s.v, s.alpha, s.lambda, s.lineHadamardSample⟩
      invFun := fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1,
        s.2.2.2.2.1, s.2.2.2.2.2⟩
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        intro s
        rcases s with ⟨b, u, v, alpha, lambda, line⟩
        rfl
    }
  have hemb : Nat.card (Fin (c + 2) ↪ F) ≤ Nat.card F ^ (c + 2) := by
    calc
      Nat.card (Fin (c + 2) ↪ F) ≤ Nat.card (Fin (c + 2) → F) :=
        Nat.card_le_card_of_injective (fun a i => a i) (by
          intro a b hab
          ext i
          exact congrFun hab i)
      _ = Nat.card F ^ (c + 2) := by simp
  have hunits : Nat.card Fˣ ≤ Nat.card F :=
    Nat.card_le_card_of_injective (fun x : Fˣ => (x : F)) (by
      intro x y hxy
      exact Units.ext hxy)
  have hcardD : Nat.card (Fin d) = d := by simp
  have hcardCM : Nat.card (Fin c × Fin m1) = c * m1 := by simp
  calc
    Nat.card (WeightedNewLCTestSample (F := F) d m1 c t k) =
        Nat.card ((Fin d → F) × ((Fin c × Fin m1 → F) ×
          ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
            (Fˣ × DegreeHadamardTestSample t k))))) := Nat.card_congr e
    _ ≤ Nat.card F ^ (d + 2 * c * m1 + c + 3) * B := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
        Nat.card_prod, Nat.card_fun, Nat.card_fun (α := Fin c × Fin m1)]
      rw [hcardD, hcardCM]
      calc
        _ ≤ Nat.card F ^ d * (Nat.card F ^ (c * m1) *
            (Nat.card F ^ (c * m1) * (Nat.card F ^ (c + 2) *
              (Nat.card F * B)))) := by
          gcongr
        _ = Nat.card F ^ (d + 2 * c * m1 + c + 3) * B := by
          conv_rhs =>
            rw [show d + 2 * c * m1 + c + 3 =
              (d + (c * m1 + c * m1)) + ((c + 2) + 1) by ring]
            rw [Nat.pow_add]
            rw [Nat.pow_add]
            rw [Nat.pow_add]
            rw [Nat.pow_add]
            rw [Nat.pow_one]
          ring

/-- An Algorithm-7 sample consists of one base point, one homogeneous
character, and one corrected Algorithm-6 sample. -/
theorem natCard_zeroGridSample_le
    {F : Type*} [Field F] [Fintype F] (m m1 c t k B : ℕ)
    (htest : Nat.card (DegreeHadamardTestSample t k) ≤ B) :
    Nat.card (zeroGridSample (F := F) m m1 c t k) ≤
      Nat.card F ^ (3 * m + 2 * c * m1 + c + 3) * 2 ^ t * B := by
  have hweighted := natCard_weightedNewLCTestSample_le
    (F := F) (m + m) m1 c t k B htest
  have hbase : Nat.card (Fin m → F) = Nat.card F ^ m := by
    simp
  have hhom : Nat.card (HomogeneousHadamardQuery t) = 2 ^ t := by
    simp [HomogeneousHadamardQuery]
  calc
    Nat.card (zeroGridSample (F := F) m m1 c t k) =
        Nat.card (Fin m → F) *
          (Nat.card (HomogeneousHadamardQuery t) *
            Nat.card (WeightedNewLCTestSample (F := F) (m + m) m1 c t k)) := by
      rw [Nat.card_prod, Nat.card_prod]
    _ ≤ Nat.card F ^ m *
        (2 ^ t * (Nat.card F ^ ((m + m) + 2 * c * m1 + c + 3) * B)) := by
      rw [hbase, hhom]
      gcongr
    _ = Nat.card F ^ (3 * m + 2 * c * m1 + c + 3) * 2 ^ t * B := by
      rw [show 3 * m + 2 * c * m1 + c + 3 =
        m + ((m + m) + 2 * c * m1 + c + 3) by ring, Nat.pow_add]
      ring

/-- Counting every coordinate of Algorithm 8's product sampler gives
the stated finite bound.  The three Hadamard-test exponents are retained here
so their fixed-degree specializations can be substituted only afterwards. -/
theorem natCard_algorithm8Sample_le
    {F : Type*} [Field F] [Fintype F] (m m1 c t B : ℕ)
    (hquery : Nat.card (DegreeHadamardQuery t 3) ≤ B)
    (hone : Nat.card (DegreeHadamardTestSample t 1) ≤ B ^ 3)
    (hthree : Nat.card (DegreeHadamardTestSample t 3) ≤ B ^ 5) :
    Nat.card (Algorithm8Sample (F := F) m m1 c t) ≤
      Nat.card F ^ (29 * m + 12 * c * m1 + 6 * c + 18) *
        2 ^ (7 * t) * B ^ 39 := by
  let q := Nat.card F
  have hnewMThree := natCard_newLDTTestSample_le
    (F := F) m m1 c t 3 (B ^ 5) hthree
  have hnewTwoOne := natCard_newLDTTestSample_le
    (F := F) (m + m) m1 c t 1 (B ^ 3) hone
  have hnewTwoThree := natCard_newLDTTestSample_le
    (F := F) (m + m) m1 c t 3 (B ^ 5) hthree
  have hnewFourOne := natCard_newLDTTestSample_le
    (F := F) ((m + m) + (m + m)) m1 c t 1 (B ^ 3) hone
  have hzeroM := natCard_zeroGridSample_le
    (F := F) m m1 c t 1 (B ^ 3) hone
  have hzeroTwo := natCard_zeroGridSample_le
    (F := F) (m + m) m1 c t 1 (B ^ 3) hone
  have hfunction : Nat.card (Fin m → F) = q ^ m := by
    simp [q]
  have hhom : Nat.card (HomogeneousHadamardQuery t) = 2 ^ t := by
    simp [HomogeneousHadamardQuery]
  calc
    Nat.card (Algorithm8Sample (F := F) m m1 c t) =
        Nat.card (DegreeHadamardQuery t 3) *
          (Nat.card (zeroGridSample (F := F) m m1 c t 1) *
            (Nat.card (NewLDTTestSample (F := F) m m1 c t 3) *
              (Nat.card (NewLDTTestSample (F := F) (m + m) m1 c t 1) *
                (Nat.card (NewLDTTestSample (F := F) (m + m) m1 c t 3) *
                  (Nat.card (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) *
                    (Nat.card (Fin m → F) *
                      (Nat.card (Fin m → F) *
                        (Nat.card (HomogeneousHadamardQuery t) *
                          Nat.card (zeroGridSample (F := F) (m + m) m1 c t 1))))))))) := by
      simp only [Algorithm8Sample, Algorithm8OtherSample, Nat.card_prod]
    _ ≤ B *
        ((q ^ (3 * m + 2 * c * m1 + c + 3) * 2 ^ t * B ^ 3) *
          ((q ^ (2 * m + 2 * c * m1 + c + 3) * 2 ^ t * (B ^ 5) ^ 2) *
            ((q ^ (2 * (m + m) + 2 * c * m1 + c + 3) * 2 ^ t * (B ^ 3) ^ 2) *
              ((q ^ (2 * (m + m) + 2 * c * m1 + c + 3) * 2 ^ t * (B ^ 5) ^ 2) *
                ((q ^ (2 * ((m + m) + (m + m)) + 2 * c * m1 + c + 3) *
                    2 ^ t * (B ^ 3) ^ 2) *
                  (q ^ m * (q ^ m *
                    (2 ^ t * (q ^ (3 * (m + m) + 2 * c * m1 + c + 3) *
                      2 ^ t * B ^ 3))))))))) := by
      rw [hfunction, hhom]
      gcongr
    _ = q ^ (29 * m + 12 * c * m1 + 6 * c + 18) *
        2 ^ (7 * t) * B ^ 39 := by
      rw [show (B ^ 5) ^ 2 = B ^ 10 by rw [← pow_mul],
        show (B ^ 3) ^ 2 = B ^ 6 by rw [← pow_mul]]
      conv_rhs =>
        rw [show 29 * m + 12 * c * m1 + 6 * c + 18 =
          (3 * m + 2 * c * m1 + c + 3) +
            (2 * m + 2 * c * m1 + c + 3) +
            (2 * (m + m) + 2 * c * m1 + c + 3) +
            (2 * (m + m) + 2 * c * m1 + c + 3) +
            (2 * ((m + m) + (m + m)) + 2 * c * m1 + c + 3) +
            m + m + (3 * (m + m) + 2 * c * m1 + c + 3) by ring]
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add,
          Nat.pow_add, Nat.pow_add, Nat.pow_add]
        rw [show 7 * t = t + (t + (t + (t + (t + (t + t))))) by ring]
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add,
          Nat.pow_add, Nat.pow_add]
        rw [show 39 = 1 + (3 + (10 + (6 + (10 + (6 + 3))))) by norm_num]
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add,
          Nat.pow_add, Nat.pow_add]
      ring
    _ = Nat.card F ^ (29 * m + 12 * c * m1 + 6 * c + 18) *
        2 ^ (7 * t) * B ^ 39 := by rfl

/-- The concrete corrected Algorithm-8 sampler has at most exponentially
many tapes in the dyadic input height, hence needs only logarithmically many
random bits. -/
theorem section7ConcreteRandomTape_card_le_twoPow_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
      Fintype.ofFinite _
    Nat.card (Algorithm8Sample
        (F := GaloisField 2 (section7FieldExponent 100000 n))
        (section7Dimension n)
        (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
        (section7FieldExponent 100000 n)) ≤
      2 ^ (666938 * section7Height n) := by
  let : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
    Fintype.ofFinite _
  let F := GaloisField 2 (section7FieldExponent 100000 n)
  let L := section7Height n
  let t := section7FieldExponent 100000 n
  let m := section7Dimension n
  let m1 := section7M1 (5 * section7GridCard n * section7Dimension n)
  let Q := (t + 3) ^ 3
  let B := 2 ^ Q
  let : Fintype (DegreeHadamardMonomial t 1) :=
    degreeHadamardMonomialFintype t 1
  let : Fintype (DegreeHadamardMonomial t 2) :=
    degreeHadamardMonomialFintype t 2
  let : Fintype (DegreeHadamardMonomial t 3) :=
    degreeHadamardMonomialFintype t 3
  let : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let : Fintype (DegreeHadamardQuery t 2) := degreeHadamardQueryFintype t 2
  let : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  have hquery : Nat.card (DegreeHadamardQuery t 3) ≤ B := by
    rw [← Fintype.card_eq_nat_card]
    simpa only [B, Q] using
      card_degreeHadamardQuery_le_common_starsBars t 3 (by omega)
  have hone : Nat.card (DegreeHadamardTestSample t 1) ≤ B ^ 3 := by
    have htest : Nat.card (DegreeHadamardTestSample t 1) ≤ 2 ^ (3 * Q) := by
      rw [← Fintype.card_eq_nat_card]
      simpa only [Q] using card_degreeHadamardTestSample_one_le_starsBars t
    calc
      Nat.card (DegreeHadamardTestSample t 1) ≤ 2 ^ (3 * Q) := htest
      _ = B ^ 3 := by
        dsimp only [B]
        rw [show 3 * Q = Q * 3 by ring, pow_mul]
  have hthree : Nat.card (DegreeHadamardTestSample t 3) ≤ B ^ 5 := by
    have htest : Nat.card (DegreeHadamardTestSample t 3) ≤ 2 ^ (5 * Q) := by
      rw [← Fintype.card_eq_nat_card]
      simpa only [Q] using card_degreeHadamardTestSample_three_le_starsBars t
    calc
      Nat.card (DegreeHadamardTestSample t 3) ≤ 2 ^ (5 * Q) := htest
      _ = B ^ 5 := by
        dsimp only [B]
        rw [show 5 * Q = Q * 5 by ring, pow_mul]
  have hraw := natCard_algorithm8Sample_le (F := F) m m1 6 t B
    hquery hone hthree
  have hcard : Nat.card F = 2 ^ t := by
    calc
      Nat.card F = Fintype.card F := Fintype.card_eq_nat_card.symm
      _ = 2 ^ t := by
        simpa only [F, t] using section7_concreteField_card n
  have htm : t * m ≤ 44 * L := by
    simpa only [t, m, L] using
      section7_fieldExponent_mul_dimension_le_height_of_inputLarge n hn
  have htm1 : t * m1 ≤ 352 * L := by
    simpa only [t, m1, L] using
      section7_fieldExponent_mul_selectedM1_le_height_of_inputLarge n hn
  have ht : t ≤ 22 * L := by
    simpa only [t, L] using section7_fieldExponent_le_height_of_inputLarge n hn
  have hQ : Q ≤ 16384 * L := by
    simpa only [t, Q, L] using
      (section7_queryExponent_le_height_of_inputLarge n hn).2
  calc
    Nat.card (Algorithm8Sample (F := F) m m1 6 t) ≤
        Nat.card F ^ (29 * m + 12 * 6 * m1 + 6 * 6 + 18) *
          2 ^ (7 * t) * B ^ 39 := hraw
    _ = 2 ^ (t * (29 * m + 72 * m1 + 54) + 7 * t + 39 * Q) := by
      rw [hcard, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (666938 * L) := by
      apply Nat.pow_le_pow_right (by omega)
      calc
        t * (29 * m + 72 * m1 + 54) + 7 * t + 39 * Q =
            29 * (t * m) + 72 * (t * m1) + 61 * t + 39 * Q := by ring
        _ ≤ 29 * (44 * L) + 72 * (352 * L) + 61 * (22 * L) +
            39 * (16384 * L) := by gcongr
        _ = 666938 * L := by ring
    _ = 2 ^ (666938 * section7Height n) := by rfl

/-- Measuring the finite sample space by binary ceiling logarithm
gives the corrected verifier's explicit `O(log n)` randomness bound. -/
theorem section7ConcreteRandomTape_clog_le_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
      Fintype.ofFinite _
    Nat.clog 2 (Nat.card (Algorithm8Sample
        (F := GaloisField 2 (section7FieldExponent 100000 n))
        (section7Dimension n)
        (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
        (section7FieldExponent 100000 n))) ≤
      666938 * section7Height n := by
  let : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
    Fintype.ofFinite _
  exact Nat.clog_le_of_le_pow
    (section7ConcreteRandomTape_card_le_twoPow_height_of_inputLarge n hn)

/-- Substituting the degree-Hadamard coordinate bounds into the eight
stored tables bounds the corrected proof length without omitting its
line-table coordinates. -/
theorem algorithm8CorrectedProofSize_le_queryBounds
    {F : Type*} [Field F] [Fintype F] (m m1 c t : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t 1) :=
      degreeHadamardMonomialFintype t 1
    letI : Fintype (DegreeHadamardMonomial t 3) :=
      degreeHadamardMonomialFintype t 3
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    ∀ B : ℕ, Fintype.card (DegreeHadamardQuery t 1) ≤ B →
      Fintype.card (DegreeHadamardQuery t 3) ≤ B →
    algorithm8CorrectedProofSize (F := F) m m1 c t ≤
      Fintype.card F ^ m * B +
        (Fintype.card F ^ m * Fintype.card F ^ m) *
          (Fintype.card F ^ (c * m1) * B) +
        Fintype.card F ^ (m + m) * B +
        (Fintype.card F ^ (m + m) * Fintype.card F ^ (m + m)) *
          (Fintype.card F ^ (c * m1) * B) +
        Fintype.card F ^ (m + m) * B +
        (Fintype.card F ^ (m + m) * Fintype.card F ^ (m + m)) *
          (Fintype.card F ^ (c * m1) * B) +
        Fintype.card F ^ ((m + m) + (m + m)) * B +
        (Fintype.card F ^ ((m + m) + (m + m)) *
            Fintype.card F ^ ((m + m) + (m + m))) *
          (Fintype.card F ^ (c * m1) * B) := by
  let : Fintype (DegreeHadamardMonomial t 1) :=
    degreeHadamardMonomialFintype t 1
  let : Fintype (DegreeHadamardMonomial t 3) :=
    degreeHadamardMonomialFintype t 3
  let : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let : Fintype (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    algorithm8CorrectedProofIndexFintype m m1 c t
  intro B hqueryOne hqueryThree
  unfold algorithm8CorrectedProofSize
  rw [card_algorithm8CorrectedProofIndex]
  gcongr

/-- The eight stored tables are bounded by eight copies of the largest
field-coordinate block.  This keeps the line-table exponent `c*m1`
visible for the Section-7 radix substitution. -/
theorem algorithm8CorrectedProofSize_le_eight_dominant
    {F : Type*} [Field F] [Fintype F] (m m1 c t : ℕ) :
    letI : Fintype (DegreeHadamardMonomial t 1) :=
      degreeHadamardMonomialFintype t 1
    letI : Fintype (DegreeHadamardMonomial t 3) :=
      degreeHadamardMonomialFintype t 3
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    ∀ B : ℕ, Fintype.card (DegreeHadamardQuery t 1) ≤ B →
      Fintype.card (DegreeHadamardQuery t 3) ≤ B →
    algorithm8CorrectedProofSize (F := F) m m1 c t ≤
      8 * Fintype.card F ^ (8 * m + c * m1) * B := by
  let q := Fintype.card F
  let E := 8 * m + c * m1
  intro B hqueryOne hqueryThree
  have hq : 1 ≤ q := Nat.succ_le_iff.mpr Fintype.card_pos
  have hpow {e : ℕ} (he : e ≤ E) : q ^ e ≤ q ^ E :=
    Nat.pow_le_pow_right hq he
  have h1 : q ^ m * B ≤ q ^ E * B :=
    Nat.mul_le_mul_right B (hpow (by dsimp only [E]; omega))
  have h2 : (q ^ m * q ^ m) * (q ^ (c * m1) * B) ≤ q ^ E * B := by
    calc
      (q ^ m * q ^ m) * (q ^ (c * m1) * B) =
          q ^ (m + m + c * m1) * B := by
        rw [← Nat.pow_add, ← mul_assoc, ← Nat.pow_add]
      _ ≤ q ^ E * B :=
        Nat.mul_le_mul_right B (hpow (by dsimp only [E]; omega))
  have h3 : q ^ (m + m) * B ≤ q ^ E * B :=
    Nat.mul_le_mul_right B (hpow (by dsimp only [E]; omega))
  have h4 : (q ^ (m + m) * q ^ (m + m)) *
      (q ^ (c * m1) * B) ≤ q ^ E * B := by
    calc
      (q ^ (m + m) * q ^ (m + m)) * (q ^ (c * m1) * B) =
          q ^ ((m + m) + (m + m) + c * m1) * B := by
        rw [← Nat.pow_add, ← mul_assoc, ← Nat.pow_add]
      _ ≤ q ^ E * B :=
        Nat.mul_le_mul_right B (hpow (by dsimp only [E]; omega))
  have h7 : q ^ ((m + m) + (m + m)) * B ≤ q ^ E * B :=
    Nat.mul_le_mul_right B (hpow (by dsimp only [E]; omega))
  have h8 : (q ^ ((m + m) + (m + m)) *
      q ^ ((m + m) + (m + m))) * (q ^ (c * m1) * B) ≤ q ^ E * B := by
    calc
      (q ^ ((m + m) + (m + m)) * q ^ ((m + m) + (m + m))) *
          (q ^ (c * m1) * B) =
          q ^ (((m + m) + (m + m)) + ((m + m) + (m + m)) + c * m1) * B := by
        rw [← Nat.pow_add, ← mul_assoc, ← Nat.pow_add]
      _ ≤ q ^ E * B :=
        Nat.mul_le_mul_right B (hpow (by dsimp only [E]; omega))
  calc
    algorithm8CorrectedProofSize (F := F) m m1 c t ≤
        q ^ m * B + (q ^ m * q ^ m) * (q ^ (c * m1) * B) +
          q ^ (m + m) * B +
          (q ^ (m + m) * q ^ (m + m)) * (q ^ (c * m1) * B) +
          q ^ (m + m) * B +
          (q ^ (m + m) * q ^ (m + m)) * (q ^ (c * m1) * B) +
          q ^ ((m + m) + (m + m)) * B +
          (q ^ ((m + m) + (m + m)) * q ^ ((m + m) + (m + m))) *
            (q ^ (c * m1) * B) := by
      simpa only [q] using
        algorithm8CorrectedProofSize_le_queryBounds m m1 c t B hqueryOne hqueryThree
    _ ≤ 8 * q ^ E * B := by
      rw [show 8 * q ^ E * B = 8 * (q ^ E * B) by ring]
      omega
    _ = 8 * Fintype.card F ^ (8 * m + c * m1) * B := by
      rfl

/-- The corrected proof size has a fixed-degree query factor
`2^((t+3)^3)`, rather than an exponential-in-`t` monomial overestimate. -/
theorem algorithm8CorrectedProofSize_le_starsBars
    {F : Type*} [Field F] [Fintype F] (m m1 c t : ℕ) :
    algorithm8CorrectedProofSize (F := F) m m1 c t ≤
      8 * Fintype.card F ^ (8 * m + c * m1) * 2 ^ ((t + 3) ^ 3) := by
  let : Fintype (DegreeHadamardMonomial t 1) :=
    degreeHadamardMonomialFintype t 1
  let : Fintype (DegreeHadamardMonomial t 3) :=
    degreeHadamardMonomialFintype t 3
  let : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  have hqueryOne : Fintype.card (DegreeHadamardQuery t 1) ≤ 2 ^ ((t + 3) ^ 3) := by
    calc
      Fintype.card (DegreeHadamardQuery t 1) ≤ 2 ^ ((t + 1) ^ 1) :=
        card_degreeHadamardQuery_le_starsBars t 1
      _ ≤ 2 ^ ((t + 3) ^ 3) := by
        apply Nat.pow_le_pow_right (by omega)
        have hbase : 1 ≤ t + 3 := by omega
        calc
          (t + 1) ^ 1 = t + 1 := by ring
          _ ≤ t + 3 := by omega
          _ = (t + 3) * 1 := by ring
          _ ≤ (t + 3) * (t + 3) := Nat.mul_le_mul_left _ hbase
          _ = (t + 3) ^ 2 := by ring
          _ = (t + 3) ^ 2 * 1 := by ring
          _ ≤ (t + 3) ^ 2 * (t + 3) := Nat.mul_le_mul_left _ hbase
          _ = (t + 3) ^ 3 := by ring
  have hqueryThree : Fintype.card (DegreeHadamardQuery t 3) ≤
      2 ^ ((t + 3) ^ 3) := by
    simpa using card_degreeHadamardQuery_le_starsBars t 3
  exact algorithm8CorrectedProofSize_le_eight_dominant m m1 c t
    (2 ^ ((t + 3) ^ 3)) hqueryOne hqueryThree

/-- The space of corrected proofs at the concrete Section-7 parameters
has size at most an explicit power of two in the input height. -/
theorem section7ConcreteProofSize_le_twoPow_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
      Fintype.ofFinite _
    algorithm8CorrectedProofSize
        (F := GaloisField 2 (section7FieldExponent 100000 n))
        (section7Dimension n)
        (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
        (section7FieldExponent 100000 n) ≤
      2 ^ (18851 * section7Height n) := by
  let : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
    Fintype.ofFinite _
  let F := GaloisField 2 (section7FieldExponent 100000 n)
  let L := section7Height n
  let t := section7FieldExponent 100000 n
  let m := section7Dimension n
  let m1 := section7M1 (5 * section7GridCard n * section7Dimension n)
  let E := 8 * m + 6 * m1
  let Q := (t + 3) ^ 3
  have hcard : Fintype.card F = 2 ^ t := by
    simpa only [F, t] using section7_concreteField_card n
  have htable : t * E ≤ 2464 * L := by
    simpa only [t, E, m, m1, L] using
      section7_fieldTableExponent_le_height_of_inputLarge n hn
  have hquery : Q ≤ 16384 * L := by
    simpa only [t, Q, L] using
      (section7_queryExponent_le_height_of_inputLarge n hn).2
  have hL : 1 ≤ L := by
    dsimp only [L, section7Height]
    omega
  calc
    algorithm8CorrectedProofSize (F := F) m m1 6 t ≤
        8 * Fintype.card F ^ E * 2 ^ Q := by
      simpa only [E, Q] using
        algorithm8CorrectedProofSize_le_starsBars (F := F) m m1 6 t
    _ = 2 ^ (3 + t * E + Q) := by
      rw [hcard, show 8 = 2 ^ 3 by norm_num, ← pow_mul,
        ← pow_add, ← pow_add]
    _ ≤ 2 ^ (18851 * L) := by
      apply Nat.pow_le_pow_right (by omega)
      omega

/-- The dyadic Section-7 height is logarithmic in the input size. -/
theorem section7_twoPow_height_le_two_mul (n : ℕ) (hn : 0 < n) :
    2 ^ section7Height n ≤ 2 * n := by
  unfold section7Height
  rw [show Nat.log 2 n + 1 = Nat.succ (Nat.log 2 n) by omega, pow_succ]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn))

/-- The corrected proof at the concrete Section-7 parameters has
polynomial length in the input size. -/
theorem section7ConcreteProofSize_le_polynomial_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
      Fintype.ofFinite _
    algorithm8CorrectedProofSize
        (F := GaloisField 2 (section7FieldExponent 100000 n))
        (section7Dimension n)
        (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
        (section7FieldExponent 100000 n) ≤
      (2 * n) ^ 18851 := by
  let : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
    Fintype.ofFinite _
  have hproof := section7ConcreteProofSize_le_twoPow_height_of_inputLarge n hn
  have hheight := section7_twoPow_height_le_two_mul n (by omega)
  calc
    algorithm8CorrectedProofSize
        (F := GaloisField 2 (section7FieldExponent 100000 n))
        (section7Dimension n)
        (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
        (section7FieldExponent 100000 n) ≤
        2 ^ (18851 * section7Height n) := hproof
    _ = (2 ^ section7Height n) ^ 18851 := by
      rw [show 18851 * section7Height n = section7Height n * 18851 by omega,
        pow_mul]
    _ ≤ (2 * n) ^ 18851 := Nat.pow_le_pow_left hheight 18851

end

end
end PCP.ABSSW
