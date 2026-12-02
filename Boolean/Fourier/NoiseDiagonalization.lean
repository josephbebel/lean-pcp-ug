import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Boolean.Noise.ConditionalExpectation
import Probability.Average.Basic
import Boolean.Fourier.Walsh

namespace Boolean.Cube

open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-! # The noise operator is diagonal in the Walsh basis

The noise operator `Tρ`, the composition of the one-coordinate operators `Tρ_coord`, acts on
`χ_A` by the eigenvalue `ρ^{|A|}` (`Tρ_on_χ`), so `f̂(Tρ f)(A) = ρ^{|A|} f̂(A)` (`fhat_Tρ`).
The file ends with two one-bit fourth-moment inequalities, `khintchine_L4` and `bonami_q4`
(the latter for `3ρ² ≤ 1`). -/

/-- `sgn` changes sign when its Boolean argument is negated. -/
lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

omit [Fintype ι] in
/-- `χ_A` changes sign when coordinate `i ∈ A` is flipped. -/
lemma χ_flipAt_mem (A : Finset ι) (i : ι) (x : Ω ι) (hi : i ∈ A) :
  χ A (flipAt i x) = -χ A x := by
  unfold χ flipAt
  have : A = insert i (A.erase i) := (Finset.insert_erase hi).symm
  conv_lhs => rw [this]
  rw [Finset.prod_insert (Finset.notMem_erase i A)]
  conv_rhs => rw [this]; rw [Finset.prod_insert (Finset.notMem_erase i A)]
  simp only [Function.update_self, sgn_not]
  have : ∏ x_1 ∈ A.erase i, sgn (Function.update x i (!x i) x_1) =
          ∏ x_1 ∈ A.erase i, sgn (x x_1) := by
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne this]
  rw [this]
  ring

omit [Fintype ι] in
/-- `χ_A` is unchanged when a coordinate `i ∉ A` is flipped. -/
lemma χ_flipAt_not_mem (A : Finset ι) (i : ι) (x : Ω ι) (hi : i ∉ A) :
  χ A (flipAt i x) = χ A x := by
  unfold χ flipAt
  apply Finset.prod_congr rfl
  intro j hj
  have : j ≠ i := ne_of_mem_of_not_mem hj hi
  rw [Function.update_of_ne this]

omit [Fintype ι] in
/-- The one-coordinate noise operator at `i` multiplies `χ_A` by `ρ` if `i ∈ A` and fixes it
otherwise. -/
lemma Tρ_coord_on_χ (ρ : ℝ) (i : ι) (A : Finset ι) :
  Tρ_coord ρ i (χ A) = (fun x => (if i ∈ A then ρ else 1) * χ A x) := by
  funext x
  unfold Tρ_coord
  by_cases hi : i ∈ A
  · rw [χ_flipAt_mem A i x hi]
    simp [hi]
    ring
  · rw [χ_flipAt_not_mem A i x hi]
    simp [hi]
    ring

omit [Fintype ι] in
/-- `Tρ_coord` commutes with multiplication by a constant. -/
lemma Tρ_coord_linear (ρ : ℝ) (i : ι) (c : ℝ) (f : Ω ι → ℝ) :
  Tρ_coord ρ i (fun x => c * f x) = (fun x => c * Tρ_coord ρ i f x) := by
  ext x
  unfold Tρ_coord
  ring

omit [Fintype ι] in
/-- Applying `Tρ_coord` along a list of coordinates commutes with multiplication by a
constant. -/
lemma Tρ_foldl_scaled (ρ : ℝ) (c : ℝ) (f : Ω ι → ℝ) (L : List ι) :
  L.foldl (fun g i => Tρ_coord ρ i g) (fun x => c * f x)
    = (fun x => c * L.foldl (fun g i => Tρ_coord ρ i g) f x) := by
  induction L generalizing f with
  | nil => rfl
  | cons i L ih =>
      ext x
      simp only [List.foldl]
      show List.foldl (fun g i => Tρ_coord ρ i g) (Tρ_coord ρ i (fun x => c * f x)) L x =
        c * List.foldl (fun g i => Tρ_coord ρ i g) (Tρ_coord ρ i f) L x
      have : Tρ_coord ρ i (fun x => c * f x) = fun x => c * Tρ_coord ρ i f x := by
        ext y; unfold Tρ_coord; ring
      rw [this, ih]

omit [Fintype ι] in
/-- Applying `Tρ_coord` along a list `L` of coordinates multiplies `χ_A` by `ρ^k`, where `k`
is the number of entries of `L` lying in `A`. -/
lemma Tρ_foldl_on_χ_aux (ρ : ℝ) (A : Finset ι) (L : List ι) :
  L.foldl (fun g i => Tρ_coord ρ i g) (χ A)
    = (fun x => (ρ ^ (L.filter (· ∈ A)).length) * χ A x) := by
  induction L with
  | nil => simp [List.foldl]
  | cons i L ih =>
      ext x
      simp only [List.foldl]
      rw [Tρ_coord_on_χ, Tρ_foldl_scaled, ih]
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        have : (i :: L).filter (· ∈ A) = i :: L.filter (· ∈ A) := by
          simp [hi]
        simp only [this, List.length_cons]
        rw [pow_succ]
        ring
      · rw [ite_eq_right hi]
        have : (i :: L).filter (· ∈ A) = L.filter (· ∈ A) := by
          simp [hi]
        simp only [this, one_mul]

/-- The noise operator acts diagonally on characters: `Tρ χ_A = ρ^{|A|} χ_A`. -/
lemma Tρ_on_χ (ρ : ℝ) (A : Finset ι) :
  Tρ ρ (χ A) = (fun x => (ρ : ℝ) ^ A.card * χ A x) := by
  unfold Tρ
  rw [Tρ_foldl_on_χ_aux]
  ext x
  congr 1
  congr 1
  calc (Finset.univ.toList.filter (· ∈ A)).length
      = (Finset.univ.toList.filter (· ∈ A)).toFinset.card := by
          rw [← List.toFinset_card_of_nodup]
          apply List.Nodup.filter
          exact Finset.nodup_toList _
    _ = A.card := by
          congr 1
          ext i
          simp

/-- `Tρ` commutes with multiplication by a constant. -/
lemma Tρ_const_mul (ρ : ℝ) (c : ℝ) (f : Ω ι → ℝ) :
  Tρ ρ (fun x => c * f x) = (fun x => c * Tρ ρ f x) := by
  unfold Tρ
  exact Tρ_foldl_scaled ρ c f Finset.univ.toList

omit [Fintype ι] in
/-- Tρ_coord distributes over finite sums. -/
lemma Tρ_coord_sum {β : Type*} (ρ : ℝ) (i : ι) (s : Finset β) (f : β → Ω ι → ℝ) :
  Tρ_coord ρ i (fun x => ∑ b ∈ s, f b x) = (fun x => ∑ b ∈ s, Tρ_coord ρ i (f b) x) := by
  ext x
  unfold Tρ_coord
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

omit [Fintype ι] in
/-- Applying `Tρ_coord` along a list of coordinates distributes over finite sums. -/
lemma foldl_Tρ_coord_sum {β : Type*} (ρ : ℝ) (L : List ι) (s : Finset β) (f : β → Ω ι → ℝ) :
  L.foldl (fun g i => Tρ_coord ρ i g) (fun x => ∑ b ∈ s, f b x)
    = (fun x => ∑ b ∈ s, L.foldl (fun g i => Tρ_coord ρ i g) (f b) x) := by
  induction L generalizing f with
  | nil => ext x; simp [List.foldl]
  | cons i L ih =>
      ext x
      simp only [List.foldl]
      rw [Tρ_coord_sum]
      rw [ih]

/-- Tρ distributes over finite sums. -/
lemma Tρ_sum {β : Type*} (ρ : ℝ) (s : Finset β) (f : β → Ω ι → ℝ) :
  Tρ ρ (fun x => ∑ b ∈ s, f b x) = (fun x => ∑ b ∈ s, Tρ ρ (f b) x) := by
  unfold Tρ
  exact foldl_Tρ_coord_sum ρ Finset.univ.toList s f

/-- `avg` distributes over finite sums. -/
lemma avg_sum {β : Type*} (s : Finset β) (f : β → Ω ι → ℝ) :
  avg (fun x => ∑ b ∈ s, f b x) = ∑ b ∈ s, avg (f b) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- On the Fourier side, `f̂(Tρ f)(A) = ρ^{|A|} f̂(A)`. The proof expands `f` in the Walsh
basis and uses `Tρ_on_χ` and orthonormality. -/
lemma fhat_Tρ (ρ : ℝ) (f : Ω ι → ℝ) (A : Finset ι) :
  fhat (Tρ ρ f) A = ρ ^ A.card * fhat f A := by
  have f_eq := fourier_expand f
  rw [show fhat (Tρ ρ f) A = fhat (Tρ ρ (fun x => ∑ S : Finset ι, fhat f S * χ S x)) A by rw [← f_eq]]
  rw [Tρ_sum]
  simp only [Tρ_const_mul, Tρ_on_χ]
  unfold fhat ip
  conv_lhs => arg 1; ext x; rw [Finset.sum_mul]
  rw [avg_sum]
  rw [Finset.sum_eq_single A]
  · have h := χ_orthonormal A A
    rw [ite_eq_left rfl] at h
    unfold avg at h ⊢
    simp only [Finset.mul_sum, Finset.sum_mul] at h ⊢
    rw [Finset.sum_comm]
    trans (∑ y, ρ ^ A.card * (1 / Fintype.card (Ω ι)) * (f y * χ A y))
    · congr 1
      funext y
      calc ∑ x, (1 : ℝ) / Fintype.card (Ω ι) * ((1 / Fintype.card (Ω ι) * (f y * χ A y)) * (ρ ^ A.card * χ A x) * χ A x)
          = ρ ^ A.card * (1 / Fintype.card (Ω ι)) * (f y * χ A y) * (∑ x, (1 / Fintype.card (Ω ι)) * (χ A x * χ A x)) := by
              conv_lhs => rw [show ∑ x, (1 : ℝ) / Fintype.card (Ω ι) * ((1 / Fintype.card (Ω ι) * (f y * χ A y)) * (ρ ^ A.card * χ A x) * χ A x)
                                  = ∑ x, ρ ^ A.card * (1 / Fintype.card (Ω ι)) * (f y * χ A y) * ((1 / Fintype.card (Ω ι)) * (χ A x * χ A x))
                              by congr 1; funext x; ring]
              rw [show ∑ x, ρ ^ A.card * (1 / Fintype.card (Ω ι)) * (f y * χ A y) * ((1 / Fintype.card (Ω ι)) * (χ A x * χ A x))
                     = ρ ^ A.card * (1 / Fintype.card (Ω ι)) * (f y * χ A y) * (∑ x, (1 / Fintype.card (Ω ι)) * (χ A x * χ A x))
                  by { rw [← Finset.mul_sum] }]
        _ = ρ ^ A.card * (1 / Fintype.card (Ω ι)) * (f y * χ A y) * 1 := by
              congr 1
        _ = ρ ^ A.card * (1 / Fintype.card (Ω ι)) * (f y * χ A y) := by ring
    · congr 1
      funext y
      ring
  · intro S _ hS
    have h := χ_orthonormal S A
    rw [ite_eq_right hS] at h
    unfold avg at h ⊢
    have h_sum_zero : (∑ x, χ S x * χ A x) = 0 := by
      have hcard_ne : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      calc ∑ x, χ S x * χ A x
          = (Fintype.card (Ω ι) : ℝ) * ((1 : ℝ) / Fintype.card (Ω ι) * ∑ x, χ S x * χ A x) := by field_simp [hcard_ne]
        _ = (Fintype.card (Ω ι) : ℝ) * 0 := by rw [h]
        _ = 0 := by ring
    simp only [Finset.mul_sum, Finset.sum_mul] at h ⊢
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    trans (ρ ^ S.card * (1 / Fintype.card (Ω ι)) * (1 / Fintype.card (Ω ι)) * (f y * χ S y) * (∑ x, χ S x * χ A x))
    · rw [Finset.mul_sum]
      congr 1
      ext x
      ring
    · rw [h_sum_zero, mul_zero]
  · intro hA
    exfalso
    exact hA (Finset.mem_univ A)

/-- Khintchine's inequality in `L⁴` for one bit: `(|a+b|⁴ + |a-b|⁴)/2 ≤ 3(a² + b²)²`. -/
lemma khintchine_L4 (a b : ℝ) :
  ((|a + b| ^ 4 + |a - b| ^ 4) / 2) ≤ 3 * (a^2 + b^2)^2 := by
  -- Drop the absolute value at even powers.
  have hplus2  : |a + b| ^ 2 = (a + b) ^ 2 := sq_abs _
  have hminus2 : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
  have hplus4  : |a + b| ^ 4 = ((a + b) ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hplus2]
  have hminus4 : |a - b| ^ 4 = ((a - b) ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hminus2]

  -- Shorthands: X = a^2 + b^2, Y = 2ab.
  set X : ℝ := a^2 + b^2
  set Y : ℝ := 2 * a * b

  -- (a±b)^2 = X ± Y.
  have plus_sq  : (a + b) ^ 2 = X + Y := by unfold X Y; ring
  have minus_sq : (a - b) ^ 2 = X - Y := by unfold X Y; ring

  -- Rewrite the LHS as a sum of two squares in X,Y.
  have LHS_sum :
      |a + b| ^ 4 + |a - b| ^ 4 = (X + Y) ^ 2 + (X - Y) ^ 2 := by
    simp [hplus4, hminus4, plus_sq, minus_sq, pow_two]

  -- Identity: (X+Y)^2 + (X-Y)^2 = 2 X^2 + 2 Y^2.
  have sum_sq_id : (X + Y) ^ 2 + (X - Y) ^ 2 = 2 * X ^ 2 + 2 * Y ^ 2 := by
    ring

  -- Key bound: Y^2 ≤ 2 X^2 (i.e. (2ab)^2 ≤ 2(a^2 + b^2)^2).
  have hYle : Y ^ 2 ≤ 2 * X ^ 2 := by
    -- Show 2 X^2 - Y^2 is a sum of squares.
    have hform : 2 * X ^ 2 - Y ^ 2 = 2 * (a^2) ^ 2 + 2 * (b^2) ^ 2 := by
      unfold X Y; ring_nf
    have ha : 0 ≤ (a^2) ^ 2 := sq_nonneg (a^2)
    have hb : 0 ≤ (b^2) ^ 2 := sq_nonneg (b^2)
    have hnonneg : 0 ≤ 2 * (a^2) ^ 2 + 2 * (b^2) ^ 2 := by
      have ha' : 0 ≤ 2 * (a^2) ^ 2 := mul_nonneg (by norm_num) ha
      have hb' : 0 ≤ 2 * (b^2) ^ 2 := mul_nonneg (by norm_num) hb
      exact add_nonneg ha' hb'
    have : 0 ≤ 2 * X ^ 2 - Y ^ 2 := by simpa [hform] using hnonneg
    -- Rearrange to Y^2 ≤ 2 X^2.
    linarith

  -- The left side is `2X² + 2Y² ≤ 6X²`.
  have hsum_le : |a + b| ^ 4 + |a - b| ^ 4 ≤ 6 * X ^ 2 := by
    -- From hYle: 2*Y^2 ≤ 4*X^2, hence 2*X^2 + 2*Y^2 ≤ 2*X^2 + 4*X^2 = 6*X^2.
    have step : 2 * Y ^ 2 ≤ 4 * X ^ 2 := by
      calc 2 * Y ^ 2
          ≤ 2 * (2 * X ^ 2) := mul_le_mul_of_nonneg_left hYle (by norm_num : (0 : ℝ) ≤ 2)
        _ = 4 * X ^ 2 := by ring
    have : 2 * X ^ 2 + 2 * Y ^ 2 ≤ 2 * X ^ 2 + 4 * X ^ 2 := by
      simp_all
    -- Rewrite both sides using the X,Y identity.
    calc |a + b| ^ 4 + |a - b| ^ 4
        = 2 * X ^ 2 + 2 * Y ^ 2 := by rw [LHS_sum, sum_sq_id]
      _ ≤ 2 * X ^ 2 + 4 * X ^ 2 := this
      _ = 6 * X ^ 2 := by ring

  have hdiv : (|a + b| ^ 4 + |a - b| ^ 4) / 2 ≤ (6 * X ^ 2) / 2 :=
    div_le_div_of_nonneg_right hsum_le (by norm_num : (0 : ℝ) ≤ 2)
  have : (6 * X ^ 2) / 2 = 3 * X ^ 2 := by ring
  simpa [X, this] using hdiv

/-- The one-bit `(2,4)`-hypercontractive (Bonami) inequality: if `3ρ² ≤ 1` then
`((a + ρb)⁴ + (a - ρb)⁴)/2 ≤ (a² + b²)²`. -/
lemma bonami_q4
  (ρ a b : ℝ) (hρ : 3 * ρ^2 ≤ 1) :
  (((a + ρ*b) ^ 4 + (a - ρ*b) ^ 4) / 2) ≤ (a^2 + b^2) ^ 2 := by
  have two_pos : (0 : ℝ) < 2 := by norm_num
  have two_nonneg : (0 : ℝ) ≤ 2 := by norm_num
  -- Multiply through by 2: `(a + ρb)⁴ + (a - ρb)⁴ ≤ 2(a² + b²)²`.
  rw [div_le_iff₀ two_pos, mul_comm]
  -- Expand both sides.
  have hL :
      (a + ρ*b) ^ 4 + (a - ρ*b) ^ 4
        = 2*a^4 + 12*ρ^2*a^2*b^2 + 2*ρ^4*b^4 := by
    ring
  have hR :
      2 * (a^2 + b^2) ^ 2
        = 2*a^4 + 4*a^2*b^2 + 2*b^4 := by
    ring
  -- From 3 ρ^2 ≤ 1 we get the two coefficient bounds we need.
  have r2_le_one_third : ρ^2 ≤ (1 : ℝ) / 3 := by
    have := hρ; linarith
  have six_r2_le_two : 6 * ρ^2 ≤ 2 := by
    linarith [r2_le_one_third]
  have r2_le_one : ρ^2 ≤ 1 := by
    linarith [r2_le_one_third]
  have r4_le_one : ρ^4 ≤ 1 := by
    -- `ρ⁴ ≤ ρ²` since `ρ² ≤ 1`.
    have r4_le_r2 : ρ^4 ≤ ρ^2 := by
      calc ρ^4
          = ρ^2 * ρ^2 := by ring
        _ ≤ ρ^2 * 1 := mul_le_mul_of_nonneg_left r2_le_one (sq_nonneg ρ)
        _ = ρ^2 := by ring
    exact le_trans r4_le_r2 r2_le_one
  -- Basic nonnegativities to allow multiplying inequalities.
  have ab2_nonneg : 0 ≤ a^2 * b^2 :=
    mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have b4_nonneg : 0 ≤ b^4 := by
    have : b^2 * b^2 = (b^2)^2 := (sq (b^2)).symm
    calc (0 : ℝ)
        ≤ (b^2)^2 := sq_nonneg (b^2)
      _ = b^2 * b^2 := this.symm
      _ = b^4 := by ring
  -- Compare the middle terms: 12 ρ^2 a^2 b^2 ≤ 4 a^2 b^2.
  have term1 : 12 * ρ^2 * (a^2 * b^2) ≤ 4 * (a^2 * b^2) := by
    -- from 6 ρ^2 ≤ 2, multiply both sides by (a^2 b^2) ≥ 0 and then by 2 ≥ 0
    calc 12 * ρ^2 * (a^2 * b^2)
        = 2 * (6 * ρ^2 * (a^2 * b^2)) := by ring
      _ ≤ 2 * (2 * (a^2 * b^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right six_r2_le_two ab2_nonneg) two_nonneg
      _ = 4 * (a^2 * b^2) := by ring
  -- Compare the b^4 terms: 2 ρ^4 b^4 ≤ 2 b^4.
  have term2 : 2 * ρ^4 * b^4 ≤ 2 * b^4 := by
    calc 2 * ρ^4 * b^4
        = 2 * (ρ^4 * b^4) := by ring
      _ ≤ 2 * (1 * b^4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r4_le_one b4_nonneg) two_nonneg
      _ = 2 * b^4 := by ring
  -- Compare termwise: `2a⁴ + 12ρ²a²b² + 2ρ⁴b⁴ ≤ 2a⁴ + 4a²b² + 2b⁴`.
  calc (a + b*ρ) ^ 4 + (a - b*ρ) ^ 4
      = (a + ρ*b) ^ 4 + (a - ρ*b) ^ 4 := by ring
    _ = 2 * a^4 + 12 * ρ^2 * (a^2 * b^2) + 2 * ρ^4 * b^4 := by rw [hL]; ring
    _ ≤ 2 * a^4 + 4 * (a^2 * b^2) + 2 * b^4 := by linarith [term1, term2]
    _ = 2 * (a^2 + b^2) ^ 2 := by rw [hR]; ring
    _ = (a^2 + b^2) ^ 2 * 2 := by ring


end Boolean.Cube
