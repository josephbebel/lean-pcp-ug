import UniqueGames.AKKSTV.Coordinates

/-!
# The orthogonalizing correction in AKKSTV Lemma 4.2

Appendix A.2 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding
Constraint Graphs are Easy*, makes the label vectors at one vertex orthogonal by appending
correction coordinates indexed by `Lab × Lab`: for each off-diagonal Gram entry `g = ⟪b i, b j⟫`,
the coordinates `(i, j)` and `(j, i)` carry `√|g|/√2` and `−g/(√2 √|g|)`, which cancel `g` in the
inner product and add `|g|` to the squared norm, and a diagonal coordinate `(i, i)` absorbs the
slack.  In the total-norm-one convention used here (`∑ᵢ ‖bᵢ‖² = 1` at each vertex)
the diagonal slack coordinate is `√(s / card Lab)`, not `√s`.
-/

namespace UniqueGames.AKKSTV

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The correction coordinate `√|g| / √2` placed at the ordered pair `(i, j)` (Appendix A.2). -/
def correctionPositive (g : ℝ) : ℝ := Real.sqrt |g| / Real.sqrt 2

/-- The correction coordinate `−g / (√2 √|g|)` placed at the reversed pair `(j, i)`; it is `0`
when `g = 0` (division by zero). -/
def correctionSigned (g : ℝ) : ℝ := -g / (Real.sqrt 2 * Real.sqrt |g|)

/-- The two correction coordinates of a Gram entry `g` have product `−g/2` and squares summing to
`|g|`, including at `g = 0`. -/
theorem correctionPair_products (g : ℝ) :
    correctionPositive g * correctionSigned g = -g / 2 ∧
      correctionPositive g ^ 2 + correctionSigned g ^ 2 = |g| := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg : Real.sqrt |g| ^ 2 = |g| := Real.sq_sqrt (abs_nonneg g)
  have ht : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  by_cases hz : g = 0
  · subst g
    norm_num [correctionPositive, correctionSigned]
  · have hs : Real.sqrt |g| ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hz))
    constructor
    · unfold correctionPositive correctionSigned
      field_simp
      nlinarith only [h2]
    · unfold correctionPositive correctionSigned
      rw [div_pow, div_pow, mul_pow, h2, hg]
      have ha : |g| ≠ 0 := abs_ne_zero.mpr hz
      field_simp
      nlinarith only [sq_abs g]

variable {Lab H : Type*} [Fintype Lab] [DecidableEq Lab]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The correction coordinates of label `i` at one vertex, indexed by `p : Lab × Lab`: the slack
`√(s / card Lab)` at `(i, i)`, `correctionPositive ⟪b i, b j⟫` at `(i, j)`,
`correctionSigned ⟪b i, b j⟫` at `(j, i)`, and `0` elsewhere. -/
def orthogonalizingCorrection (b : Lab → H) (s : ℝ) (i : Lab) (p : Lab × Lab) : ℝ :=
  if p.1 = i then
    if p.2 = i then Real.sqrt (s / Fintype.card Lab)
    else correctionPositive ⟪b i, b p.2⟫_ℝ
  else if p.2 = i then correctionSigned ⟪b i, b p.1⟫_ℝ else 0

/-- For `i ≠ j` the correction vectors of `i` and `j` have inner product `−⟪b i, b j⟫`: they meet
only at the coordinates `(i, j)` and `(j, i)`. -/
theorem orthogonalizingCorrection_offDiagonal (b : Lab → H) (s : ℝ) (i j : Lab)
    (hij : i ≠ j) :
    ip (orthogonalizingCorrection b s i) (orthogonalizingCorrection b s j) =
      -⟪b i, b j⟫_ℝ := by
  have hji : j ≠ i := Ne.symm hij
  have hpoint (p : Lab × Lab) :
      orthogonalizingCorrection b s i p * orthogonalizingCorrection b s j p =
        (if p = (i,j) then -⟪b i,b j⟫_ℝ / 2 else 0) +
        (if p = (j,i) then -⟪b i,b j⟫_ℝ / 2 else 0) := by
    rcases p with ⟨a,c⟩
    by_cases hai : a = i
    · subst a
      by_cases hcj : c = j
      · subst c
        simp only [orthogonalizingCorrection, hij, hji, ↓reduceIte,
          real_inner_comm (b j) (b i)]
        simp [correctionPair_products, hij, hji]
      · by_cases hci : c = i
        · subst c
          simp [orthogonalizingCorrection, hij]
        · simp [orthogonalizingCorrection, hij, hci, hcj]
    · by_cases haj : a = j
      · subst a
        by_cases hci : c = i
        · subst c
          simp only [orthogonalizingCorrection, hij, hji, ↓reduceIte,
            real_inner_comm (b j) (b i)]
          rw [mul_comm, (correctionPair_products _).1]
          simp [hij, hji]
        · simp [orthogonalizingCorrection, hji, hci]
      · by_cases hci : c = i
        · subst c
          simp [orthogonalizingCorrection, hai, haj, hij]
        · simp [orthogonalizingCorrection, hai, haj, hci]
  unfold ip
  simp only [hpoint, Finset.sum_add_distrib]
  simp
/-- The squared norm of the correction vector of `i` is `s / card Lab + ∑_{j ≠ i} |⟪b i, b j⟫|`. -/
theorem orthogonalizingCorrection_diagonal (b : Lab → H) {s : ℝ} (hs : 0 ≤ s) (i : Lab) :
    ip (orthogonalizingCorrection b s i) (orthogonalizingCorrection b s i) =
      s / Fintype.card Lab + ∑ j : Lab, if j = i then 0 else |⟪b i, b j⟫_ℝ| := by
  have hrow (a : Lab) :
      (∑ c : Lab, orthogonalizingCorrection b s i (a,c) ^ 2) =
        (if a = i then
          s / Fintype.card Lab + ∑ c : Lab, if c = i then 0 else correctionPositive ⟪b i,b c⟫_ℝ ^ 2
        else correctionSigned ⟪b i,b a⟫_ℝ ^ 2) := by
    by_cases ha : a = i
    · subst a
      simp only [orthogonalizingCorrection, ↓reduceIte]
      have hpoint (c : Lab) :
          (if c = i then Real.sqrt (s / Fintype.card Lab)
            else correctionPositive ⟪b i,b c⟫_ℝ) ^ 2 =
          (if c = i then s / Fintype.card Lab else 0) +
            (if c = i then 0 else correctionPositive ⟪b i,b c⟫_ℝ ^ 2) := by
        by_cases hc : c = i
        · simp only [hc, ↓reduceIte, add_zero]
          exact Real.sq_sqrt (div_nonneg hs (Nat.cast_nonneg _))
        · simp [hc]
      simp only [hpoint, Finset.sum_add_distrib]
      simp
    · simp [orthogonalizingCorrection, ha]
  unfold ip
  simp only [Fintype.sum_prod_type, ← sq, hrow]
  have hpoint (a : Lab) :
      (if a = i then
        s / Fintype.card Lab + ∑ c : Lab, if c = i then 0 else correctionPositive ⟪b i,b c⟫_ℝ ^ 2
      else correctionSigned ⟪b i,b a⟫_ℝ ^ 2) =
      (if a = i then s / Fintype.card Lab +
        ∑ c : Lab, if c = i then 0 else correctionPositive ⟪b i,b c⟫_ℝ ^ 2 else 0) +
      (if a = i then 0 else correctionSigned ⟪b i,b a⟫_ℝ ^ 2) := by
    split_ifs <;> ring
  simp only [hpoint, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    exact (correctionPair_products _).2

/-- If `∑ᵢ ∑ⱼ |⟪b i, b j⟫| ≤ 1`, then with slack `s = 1 − ∑ᵢ ∑ⱼ |⟪b i, b j⟫|` the original and
correction squared norms sum to `1` over the labels. -/
theorem orthogonalizingCorrection_unit [Nonempty Lab] (b : Lab → H)
    (hbudget : (∑ i : Lab, ∑ j : Lab, |⟪b i, b j⟫_ℝ|) ≤ 1) :
    (∑ i : Lab, (‖b i‖ ^ 2 +
      ip (orthogonalizingCorrection b (1 - ∑ a : Lab, ∑ c : Lab, |⟪b a,b c⟫_ℝ|) i)
        (orthogonalizingCorrection b (1 - ∑ a : Lab, ∑ c : Lab, |⟪b a,b c⟫_ℝ|) i))) = 1 := by
  let s := 1 - ∑ a : Lab, ∑ c : Lab, |⟪b a,b c⟫_ℝ|
  have hs : 0 ≤ s := sub_nonneg.mpr hbudget
  change (∑ i : Lab, (‖b i‖ ^ 2 +
    ip (orthogonalizingCorrection b s i) (orthogonalizingCorrection b s i))) = 1
  have hrow (i : Lab) : ‖b i‖ ^ 2 +
      ip (orthogonalizingCorrection b s i) (orthogonalizingCorrection b s i) =
      s / Fintype.card Lab + ∑ j : Lab, |⟪b i,b j⟫_ℝ| := by
    rw [orthogonalizingCorrection_diagonal b hs]
    have hdiag : ‖b i‖ ^ 2 + (∑ j : Lab, if j = i then 0 else |⟪b i,b j⟫_ℝ|) =
        ∑ j : Lab, |⟪b i,b j⟫_ℝ| := by
      have heq (j : Lab) :
          (if j = i then ‖b i‖ ^ 2 else 0) + (if j = i then 0 else |⟪b i,b j⟫_ℝ|) =
            |⟪b i,b j⟫_ℝ| := by
        by_cases hji : j = i
        · simp [hji]
        · simp [hji]
      have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => heq j)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact h
    linarith only [hdiag]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ s (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  dsimp [s]
  ring

end
end UniqueGames.AKKSTV
