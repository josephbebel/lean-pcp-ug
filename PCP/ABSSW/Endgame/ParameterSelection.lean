import PCP.ABSSW.Endgame.FiniteParameters

/-!
# Corrected Algorithm 8: finite parameter selection

Section 7 of ABSSW (ECCC TR26-134) first makes every Schwartz--Zippel margin strict at global
rejection rate zero, and only then chooses one sufficiently small positive rejection rate. This
file formalizes those two finite steps for the corrected barycentric verifier, and derives the
field-size condition from the paper's asymptotic choice `q = ω(h²m)`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

open Filter Asymptotics

/-- A simple field-versus-grid inequality implies each of the strict
zero-rate margins used in the last step of the corrected Section 7 soundness argument. The factor
`4 * p * h` controls the graph Schwartz--Zippel loss and `8 * b` controls
the fixed-point loss `2b / (q - 1)`. -/
theorem algorithm8Corrected_zeroMargin_of_card_ge
    (q b p h : ℕ) (hq : 8 * b + 4 * p * h + 2 ≤ q) :
    2 * (b : ℝ) / ((q - 1 : ℕ) : ℝ) <
      1 - ((p * h : ℕ) : ℝ) / (q : ℝ) := by
  have hq4ph : 4 * p * h < q := by omega
  have hqpos : 0 < q := by omega
  have hqm1pos : 0 < q - 1 := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have hqm1R : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hqm1pos
  have hleft : 2 * (b : ℝ) / ((q - 1 : ℕ) : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ hqm1R]
    have hnat : (8 * b : ℕ) < q - 1 := by omega
    have hreal : ((8 * b : ℕ) : ℝ) < ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    norm_num at hreal ⊢
    linarith
  have hright : ((p * h : ℕ) : ℝ) / (q : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ hqR]
    have hreal : ((4 * p * h : ℕ) : ℝ) < (q : ℝ) := by
      exact_mod_cast hq4ph
    norm_num at hreal ⊢
    linarith
  linarith

omit [Field F] in
/-- The Section-7 field/grid bound gives all four zero-rate strict margins.
The maximum bounds both the validity and properness graph degrees; the bound on `|F|` depends on
`|H|`, a dependence the paper leaves implicit. -/
theorem algorithm8Corrected_zeroMargins_of_fieldGridBound [Fintype F]
    (c d edgeDegree : ℕ) (H : Finset F)
    (hcard :
      12 * (4 * c * d) +
          4 * max (max (4 * c * d) (12 * c * d))
            (max (4 * c * d) (edgeDegree + 12 * c * d)) * H.card + 2 ≤
        Fintype.card F) :
    0 < 1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      2 * ((4 * c * d : ℕ) : ℝ) /
          ((Fintype.card F - 1 : ℕ) : ℝ) <
        1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      2 * ((4 * c * d : ℕ) : ℝ) /
          ((Fintype.card F - 1 : ℕ) : ℝ) <
        1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ∧
      2 * ((4 * c * d : ℕ) : ℝ) /
          ((Fintype.card F - 1 : ℕ) : ℝ) <
        1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ) := by
  let b := 4 * c * d
  let pVal := max b (12 * c * d)
  let pProp := max b (edgeDegree + 12 * c * d)
  let p := max pVal pProp
  have hpVal : pVal ≤ p := le_max_left _ _
  have hpProp : pProp ≤ p := le_max_right _ _
  have hcard' : 12 * b + 4 * p * H.card + 2 ≤ Fintype.card F := by
    simpa only [b, pVal, pProp, p] using hcard
  have hvalidCard : 8 * b + 4 * pVal * H.card + 2 ≤ Fintype.card F := by
    have hmul : 4 * pVal * H.card ≤ 4 * p * H.card := by
      gcongr
    omega
  have hproperCard : 8 * b + 4 * pProp * H.card + 2 ≤ Fintype.card F := by
    have hmul : 4 * pProp * H.card ≤ 4 * p * H.card := by
      gcongr
    omega
  have horiginCard : 8 * b + 4 * b * 1 + 2 ≤ Fintype.card F := by
    omega
  have horigin := algorithm8Corrected_zeroMargin_of_card_ge
    (Fintype.card F) b b 1 horiginCard
  have horigin' :
      2 * (b : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) <
        1 - (b : ℝ) / (Fintype.card F : ℝ) := by
    simpa using horigin
  have hvalid := algorithm8Corrected_zeroMargin_of_card_ge
    (Fintype.card F) b pVal H.card hvalidCard
  have hproper := algorithm8Corrected_zeroMargin_of_card_ge
    (Fintype.card F) b pProp H.card hproperCard
  have hclaim : 0 < 1 - (b : ℝ) / (Fintype.card F : ℝ) := by
    have hqpos : 0 < Fintype.card F := by omega
    have hqR : 0 < (Fintype.card F : ℝ) := by exact_mod_cast hqpos
    rw [sub_pos, div_lt_one hqR]
    have hbq : b < Fintype.card F := by
      omega
    exact_mod_cast hbq
  simpa only [b, pVal, pProp] using ⟨hclaim, horigin', hvalid, hproper⟩

/-- Substituting Section 7's `D = c₂*h*m` and an edge degree at most `D`
reduces the field/grid requirement to an explicit `O_c(c₂*h^2*m)` lower
bound. The paper's choice `q = omega(h^2*m)` eventually supplies this inequality. -/
theorem algorithm8Corrected_fieldGridBound_of_section7DegreeScale
    (c d edgeDegree h m c2 q : ℕ)
    (hd : d ≤ c2 * h * m) (hedge : edgeDegree ≤ d)
    (hq : 48 * c * c2 * h * m +
        4 * (12 * c + 1) * c2 * h * m * h + 2 ≤ q) :
    12 * (4 * c * d) +
        4 * max (max (4 * c * d) (12 * c * d))
          (max (4 * c * d) (edgeDegree + 12 * c * d)) * h + 2 ≤ q := by
  let D := c2 * h * m
  have hb : 4 * c * d ≤ 4 * c * D := by
    gcongr
  have h12 : 12 * c * d ≤ 12 * c * D := by
    gcongr
  have h4le : 4 * c * D ≤ (12 * c + 1) * D := by
    gcongr
    omega
  have h12le : 12 * c * D ≤ (12 * c + 1) * D := by
    gcongr
    omega
  have hedge12 : edgeDegree + 12 * c * d ≤ (12 * c + 1) * D := by
    calc
      edgeDegree + 12 * c * d ≤ d + 12 * c * d := by omega
      _ ≤ D + 12 * c * D := by gcongr
      _ = (12 * c + 1) * D := by ring
  have hp : max (max (4 * c * d) (12 * c * d))
      (max (4 * c * d) (edgeDegree + 12 * c * d)) ≤ (12 * c + 1) * D := by
    apply max_le
    · exact max_le (hb.trans h4le) (h12.trans h12le)
    · exact max_le (hb.trans h4le) hedge12
  have hfirst : 12 * (4 * c * d) ≤ 48 * c * c2 * h * m := by
    calc
      12 * (4 * c * d) = 48 * c * d := by ring
      _ ≤ 48 * c * D := by gcongr
      _ = 48 * c * c2 * h * m := by dsimp [D]; ring
  have hsecond :
      4 * max (max (4 * c * d) (12 * c * d))
        (max (4 * c * d) (edgeDegree + 12 * c * d)) * h ≤
        4 * (12 * c + 1) * c2 * h * m * h := by
    calc
      _ ≤ 4 * ((12 * c + 1) * D) * h := by gcongr
      _ = 4 * (12 * c + 1) * c2 * h * m * h := by dsimp [D]; ring
  omega

/-- The asymptotic statement `q = omega(h^2*m)`, written as the reciprocal
little-o relation, eventually supplies the explicit finite Section-7 field
bound. The hypotheses that `h` and `m` are eventually positive hold for the
paper's ceiling-log parameter functions. -/
theorem eventually_algorithm8Corrected_section7FieldBound_of_isLittleO
    (c c2 : ℕ) {h m q : ℕ → ℕ}
    (hscale : (fun n => (((h n) ^ 2 * m n : ℕ) : ℝ)) =o[atTop]
      (fun n => (q n : ℝ)))
    (hh : ∀ᶠ n in atTop, 1 ≤ h n)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n) :
    ∀ᶠ n in atTop,
      48 * c * c2 * h n * m n +
        4 * (12 * c + 1) * c2 * h n * m n * h n + 2 ≤ q n := by
  let K := 48 * c * c2 + 4 * (12 * c + 1) * c2
  have hsmall := hscale.def (show 0 < (1 : ℝ) / (K + 2) by positivity)
  filter_upwards [hsmall, hh, hm] with n hs hhn hmn
  have hspos : 1 ≤ (h n) ^ 2 * m n := by
    nlinarith
  have hhm : h n * m n ≤ (h n) ^ 2 * m n := by
    calc
      h n * m n ≤ (h n * h n) * m n :=
        Nat.mul_le_mul_right (m n) (Nat.le_mul_self (h n))
      _ = (h n) ^ 2 * m n := by ring
  let A := 48 * c * c2
  let B := 4 * (12 * c + 1) * c2
  have hfirst : A * (h n * m n) ≤ A * ((h n) ^ 2 * m n) :=
    Nat.mul_le_mul_left A hhm
  have hsecond : B * h n * m n * h n = B * ((h n) ^ 2 * m n) := by
    ring
  have hthird : 2 ≤ 2 * ((h n) ^ 2 * m n) := by omega
  have htotal :
      48 * c * c2 * h n * m n +
        4 * (12 * c + 1) * c2 * h n * m n * h n + 2 ≤
        (K + 2) * ((h n) ^ 2 * m n) := by
    calc
      _ = A * (h n * m n) + B * h n * m n * h n + 2 := by
        dsimp [A, B]
        ring
      _ ≤ A * ((h n) ^ 2 * m n) + B * ((h n) ^ 2 * m n) +
          2 * ((h n) ^ 2 * m n) := by omega
      _ = (K + 2) * ((h n) ^ 2 * m n) := by
        dsimp [A, B, K]
        ring
  have hsreal :
      (((h n) ^ 2 * m n : ℕ) : ℝ) ≤
        (1 : ℝ) / (K + 2) * (q n : ℝ) := by
    simpa only [norm_natCast] using hs
  have hrealBound : ((K + 2 : ℕ) : ℝ) *
      (((h n) ^ 2 * m n : ℕ) : ℝ) ≤ (q n : ℝ) := by
    calc
      ((K + 2 : ℕ) : ℝ) * (((h n) ^ 2 * m n : ℕ) : ℝ) =
          (K + 2 : ℝ) * (((h n) ^ 2 * m n : ℕ) : ℝ) := by norm_num
      _ ≤ (K + 2 : ℝ) * ((1 : ℝ) / (K + 2) * (q n : ℝ)) := by
        gcongr
      _ = (q n : ℝ) := by
        field_simp
  have hnatBound : (K + 2) * ((h n) ^ 2 * m n) ≤ q n := by
    exact_mod_cast hrealBound
  exact htotal.trans hnatBound

/-- Once the four zero-rate endpoints are strict, the explicit corrected
Theorem-4.1 and Theorem-5.1 bounds yield one positive common rate interval.
This is the finite form of Section 7's instruction to choose `gamma`
sufficiently small after the field and grid are fixed. -/
theorem exists_pos_algorithm8CorrectedFiniteExactMargins_of_zeroMargins
    [Fintype F] (c d edgeDegree : ℕ) (H : Finset F)
    (hclaim0 :
      0 < 1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (horigin0 :
      2 * ((4 * c * d : ℕ) : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) <
        1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hvalid0 :
      2 * ((4 * c * d : ℕ) : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) <
        1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ))
    (hproper0 :
      2 * ((4 * c * d : ℕ) : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) <
        1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ G : ℝ, 0 ≤ G → G ≤ gamma →
      algorithm8CorrectedFiniteExactMargins (F := F) c d edgeDegree H G := by
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) /
    (Fintype.card F : ℝ)
  let K := newLDTTheorem41Budget c rho 1
  let S := 2 * (1 + 1 / (1 / 20 : ℝ) + 4 * K) + 1
  let base := ((4 * c * d : ℕ) : ℝ) /
    ((Fintype.card F - 1 : ℕ) : ℝ)
  let L := newLCFixedPointFailureBound (F := F) c (4 * c * d) S (2 * S) - base
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K, newLDTTheorem41Budget]
    positivity
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hbase : base = newLCFixedPointFailureBound (F := F) c (4 * c * d) 0 0 := by
    dsimp [base]
    exact (newLCFixedPointFailureBound_zero_zero c (4 * c * d)).symm
  have hL : 0 ≤ L := by
    dsimp [L]
    have hleR := newLCFixedPointFailureBound_mono (F := F) c (4 * c * d) 0 hS
    have hleD := newLCFixedPointFailureBound_mono_delta (F := F) c (4 * c * d) S
      (show 0 ≤ 2 * S by linarith)
    rw [hbase]
    linarith
  have hMform (G : ℝ) : newLDTTheorem41Budget c rho G = G * K := by
    dsimp [K]
    unfold newLDTTheorem41Budget
    ring
  have hSform (G : ℝ) :
      algorithm8CorrectedFiniteEndgameBudget (F := F) c G = G * S := by
    unfold algorithm8CorrectedFiniteEndgameBudget
    dsimp only
    rw [show newLDTTheorem41Budget c
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) G = G * K by
      simpa only [rho] using hMform G]
    dsimp [S]
    ring
  have hLform (G : ℝ) :
      newLCFixedPointFailureBound (F := F) c (4 * c * d) (G * S) (2 * (G * S)) =
        G * L + base := by
    dsimp [L, base]
    unfold newLCFixedPointFailureBound
    ring
  let Cclaim := 2 * (1 + 6 * (3 + 1 / (1 / 20 : ℝ) + 4 * K))
  let Corigin := 2 * (S + L)
  let Cgraph := 2 * (3 * S + L)
  have hCclaim : 0 ≤ Cclaim := by
    dsimp [Cclaim]
    positivity
  have hCorigin : 0 ≤ Corigin := by
    dsimp [Corigin]
    positivity
  have hCgraph : 0 ≤ Cgraph := by
    dsimp [Cgraph]
    positivity
  obtain ⟨g0, hg0, hg0small⟩ :=
    exists_pos_newLDTTheorem41Budget_small c hrho
      (by norm_num : (0 : ℝ) < 1 / 100000)
  obtain ⟨g1, hg1, hg1claim⟩ :=
    exists_pos_affine_lt_of_zero_lt hCclaim
      (by simpa only [zero_mul, zero_add] using hclaim0)
  obtain ⟨g2, hg2, hg2origin⟩ :=
    exists_pos_affine_lt_of_zero_lt hCorigin
      (by simpa only [zero_mul, zero_add] using horigin0)
  obtain ⟨g3, hg3, hg3valid⟩ :=
    exists_pos_affine_lt_of_zero_lt hCgraph
      (by simpa only [zero_mul, zero_add] using hvalid0)
  obtain ⟨g4, hg4, hg4proper⟩ :=
    exists_pos_affine_lt_of_zero_lt hCgraph
      (by simpa only [zero_mul, zero_add] using hproper0)
  let gamma := min g0 (min g1 (min g2 (min g3 g4)))
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    exact lt_min hg0 (lt_min hg1 (lt_min hg2 (lt_min hg3 hg4)))
  refine ⟨gamma, hgamma, ?_⟩
  intro G hG hGgamma
  have hG0 : G ≤ g0 := hGgamma.trans (by
    dsimp [gamma]
    exact min_le_left _ _)
  have hG1 : G ≤ g1 := hGgamma.trans (by
    dsimp [gamma]
    exact (min_le_right _ _).trans (min_le_left _ _))
  have hG2 : G ≤ g2 := hGgamma.trans (by
    dsimp [gamma]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hG3 : G ≤ g3 := hGgamma.trans (by
    dsimp [gamma]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hG4 : G ≤ g4 := hGgamma.trans (by
    dsimp [gamma]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  rw [algorithm8CorrectedFiniteExactMargins]
  change
    4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000 ∧
      2 * (G + 6 * (3 * G + G / (1 / 20 : ℝ) +
        4 * newLDTTheorem41Budget c rho G)) <
        1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      2 * (algorithm8CorrectedFiniteEndgameBudget (F := F) c G +
        newLCFixedPointFailureBound (F := F) c (4 * c * d)
          (algorithm8CorrectedFiniteEndgameBudget (F := F) c G)
          (2 * algorithm8CorrectedFiniteEndgameBudget (F := F) c G)) <
        1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      2 * (algorithm8CorrectedFiniteEndgameBudget (F := F) c G +
        newLCFixedPointFailureBound (F := F) c (4 * c * d)
          (algorithm8CorrectedFiniteEndgameBudget (F := F) c G)
          (2 * algorithm8CorrectedFiniteEndgameBudget (F := F) c G) +
          2 * algorithm8CorrectedFiniteEndgameBudget (F := F) c G) <
        1 - ((max (4 * c * d) (12 * c * d) * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ∧
      2 * (algorithm8CorrectedFiniteEndgameBudget (F := F) c G +
        newLCFixedPointFailureBound (F := F) c (4 * c * d)
          (algorithm8CorrectedFiniteEndgameBudget (F := F) c G)
          (2 * algorithm8CorrectedFiniteEndgameBudget (F := F) c G) +
          2 * algorithm8CorrectedFiniteEndgameBudget (F := F) c G) <
        1 - ((max (4 * c * d) (edgeDegree + 12 * c * d) * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ)
  refine ⟨hg0small G hG hG0, ?_, ?_, ?_, ?_⟩
  · rw [hMform]
    convert hg1claim G hG hG1 using 1; (dsimp [Cclaim]; ring)
  · rw [hSform, hLform]
    convert hg2origin G hG hG2 using 1; (dsimp [Corigin]; ring)
  · rw [hSform, hLform]
    convert hg3valid G hG hG3 using 1; (dsimp [Cgraph]; ring)
  · rw [hSform, hLform]
    convert hg4proper G hG hG4 using 1; (dsimp [Cgraph]; ring)

/-- The explicit field/grid condition and the common small-rate selection
together give `gamma > 0` such that every rate `G` in `[0, gamma]` satisfies the finite
margins `algorithm8CorrectedFiniteExactMargins` of corrected Algorithm 8. -/
theorem exists_pos_algorithm8CorrectedFiniteExactMargins_of_fieldGridBound
    [Fintype F] (c d edgeDegree : ℕ) (H : Finset F)
    (hcard :
      12 * (4 * c * d) +
          4 * max (max (4 * c * d) (12 * c * d))
            (max (4 * c * d) (edgeDegree + 12 * c * d)) * H.card + 2 ≤
        Fintype.card F) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ G : ℝ, 0 ≤ G → G ≤ gamma →
      algorithm8CorrectedFiniteExactMargins (F := F) c d edgeDegree H G := by
  rcases algorithm8Corrected_zeroMargins_of_fieldGridBound c d edgeDegree H hcard with
    ⟨hclaim, horigin, hvalid, hproper⟩
  exact exists_pos_algorithm8CorrectedFiniteExactMargins_of_zeroMargins c d edgeDegree H
    hclaim horigin hvalid hproper

/-- The Section-7 degree scale and its explicit finite `q` lower bound imply
the common positive corrected rejection threshold. -/
theorem exists_pos_algorithm8CorrectedFiniteExactMargins_of_section7DegreeScale
    [Fintype F] (c d edgeDegree m c2 : ℕ) (H : Finset F)
    (hd : d ≤ c2 * H.card * m) (hedge : edgeDegree ≤ d)
    (hq : 48 * c * c2 * H.card * m +
        4 * (12 * c + 1) * c2 * H.card * m * H.card + 2 ≤ Fintype.card F) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ G : ℝ, 0 ≤ G → G ≤ gamma →
      algorithm8CorrectedFiniteExactMargins (F := F) c d edgeDegree H G := by
  apply exists_pos_algorithm8CorrectedFiniteExactMargins_of_fieldGridBound
  exact algorithm8Corrected_fieldGridBound_of_section7DegreeScale c d edgeDegree
    H.card m c2 (Fintype.card F) hd hedge hq

/-- The paper's asymptotic field choice supplies the exact corrected
finite-margin interval at every sufficiently large parameter value. The
field and grid remain explicit, so the necessary `|F|` versus `|H|` relation
is visible in the statement. -/
theorem eventually_exists_pos_algorithm8CorrectedFiniteExactMargins_of_reportScale
    (c c2 : ℕ) {h m q : ℕ → ℕ}
    (hscale : (fun n => (((h n) ^ 2 * m n : ℕ) : ℝ)) =o[atTop]
      (fun n => (q n : ℝ)))
    (hh : ∀ᶠ n in atTop, 1 ≤ h n)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n) :
    ∀ᶠ n in atTop, ∀ (F : Type*) [Field F] [Fintype F]
      (H : Finset F) (d edgeDegree : ℕ),
      H.card = h n → Fintype.card F = q n →
      d ≤ c2 * H.card * m n → edgeDegree ≤ d →
      ∃ gamma : ℝ, 0 < gamma ∧ ∀ G : ℝ, 0 ≤ G → G ≤ gamma →
        algorithm8CorrectedFiniteExactMargins (F := F) c d edgeDegree H G := by
  filter_upwards [eventually_algorithm8Corrected_section7FieldBound_of_isLittleO
    c c2 hscale hh hm] with n hn F _ _ H d edgeDegree hH hF hd hedge
  apply exists_pos_algorithm8CorrectedFiniteExactMargins_of_section7DegreeScale
    c d edgeDegree (m n) c2 H
  · simpa only [hH] using hd
  · exact hedge
  · simpa only [hH, hF] using hn

end

end
end PCP.ABSSW
