import Invariance.FKMW.Noise.ArbitraryDegreeCounterexample
import Invariance.FKMW.Noise.CubeBlocks
open _root_.Finset Invariance.FKMW Slice.Fourier

/-!
# Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer is false at the `μ_p` endpoint too

`Invariance.FKMW.Noise.ArbitraryDegreeCounterexample` refutes the printed Corollary 5.12 of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (CCC 2016), at the Gaussian
endpoint. This file refutes its `μ_p` half (`CorInvarianceNoiseTexCube`), so the statement cannot
be repaired by dropping the Gaussian endpoint either.

A single `∏ (x_{aᵢ} - x_{bᵢ})` does not work under `μ_p`: its mass sits on too few points. Products
of block forms do. **Construction** (`noise_counterexample_cube`): `p = 1/10`, `n = 10m`, `δ = 1/100`,
`ψ = |·|`. Split `[n]` into `m` blocks of `10 = 4 + 6` coordinates and let
`φ(y) = 3 (y₀ + … + y₃) - 2 (y₄ + … + y₉)` on each block (coefficients sum to `0`, so `φ` is
harmonic). `P = ∏ⱼ φ(block j)` is harmonic of pure degree `m`; it is a combination of
`chiAB A B` polynomials (`blockPoly`). Take `f = c · P|_slice`.

* Slice side: `E_ν P² ≤ E_{μ_q} P² / Pr_{μ_q}[|x| = m] = (60 q(1-q))^m / (C(10m, m) q^m (1-q)^{9m})`
  for any `q`; with `q = 1/1000` and `c² = (min τ 1 / 4) / that bound`, `E_ν f² ≤ min τ 1 / 4`, so
  the variance is at most `1`, every influence at most `τ`, and `E_ν |U_ρ f| ≤ 1`.
* Cube side: blocks are independent under `μ_p`, so `E_{μ_p} |U_ρ f| = ρ^m c (E|φ|)^m` with
  `E_{μ_{1/10}} |φ| = 519241131/312500000 ≈ 1.6616`. Its square is
  `(min τ 1 / 4) C(10m, m) s^m` with `s = ρ² (E|φ|)² (1-q)^8 / 60`, and `9 e s > 1.09`, so it is
  unbounded.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice Probability

/-! ### Harmonic pure-degree polynomials restricted to the slice -/

section Generic

variable {n r : ℕ}

/-- The harmonic extension of `c · P|_slice` for harmonic `P` of degree `≤ min r (n-r)`. -/
lemma harmonicExtension_smul_restrictSlice_of_harmonic (P : MultilinearPoly n) (hrn : r ≤ n)
    (hP : MultilinearPoly.harmonicOp P = 0) (d : ℕ) (hdeg : P.hasDegreeAtMost d)
    (hd : d ≤ min r (n - r)) (c : ℝ) :
    harmonicExtension (n := n) (r := r) (c • restrictSlice (n := n) (r := r) P) =
      fun x => c * P.eval x := by
  rw [harmonicExtension_smul hrn, harmonicExtension_restrictSlice_eq_eval hrn _ hP
    (MultilinearPoly.hasDegreeAtMost_mono hd hdeg)]
  rfl

/-- `U_ρ (c P|_slice) = ρ^d c P|_slice` for harmonic `P` of pure degree `d ≤ min r (n-r)`. -/
lemma heatOp_smul_restrictSlice_of_pureDegree (P : MultilinearPoly n) (hr : 0 < r) (hrn : r < n)
    (hP : MultilinearPoly.harmonicOp P = 0) (d : ℕ) (hpure : MultilinearPoly.hasPureDegree P d)
    (hd : d ≤ min r (n - r)) (ρ c : ℝ) :
    heatOp ρ (c • restrictSlice (n := n) (r := r) P) =
      (ρ ^ d * c) • restrictSlice (n := n) (r := r) P := by
  have hdeg : P.hasDegreeAtMost d := fun S hS => hpure S (Nat.ne_of_gt hS)
  set f := c • restrictSlice (n := n) (r := r) P with hf
  have hHE : harmonicExtension (n := n) (r := r) f = (c • P).eval := by
    rw [hf, harmonicExtension_smul_restrictSlice_of_harmonic P hrn.le hP d hdeg hd c]
    funext x
    simp [Boolean.eval_smul]
  have h1 := toMultilinearPoly_harmonicExtension_heatOp hr hrn ρ f
  rw [hHE, toMultilinearPoly_eval_eq] at h1
  have hscale : MultilinearPoly.scaleByCard ρ (c • P) = (ρ ^ d * c) • P := by
    ext S
    simp only [MultilinearPoly.scaleByCard_coeff, Boolean.coeff_smul]
    by_cases hS : S.card = d
    · rw [hS]; ring
    · rw [hpure S hS]; ring
  rw [hscale] at h1
  calc heatOp ρ f
      = restrictSlice (n := n) (r := r)
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) (heatOp ρ f))) :=
        (restrictSlice_toMultilinearPoly_harmonicExtension _).symm
    _ = restrictSlice (n := n) (r := r) ((ρ ^ d * c) • P) := by rw [h1]
    _ = _ := map_smul _ _ _

/-- Evaluation of a finite sum of multilinear polynomials. -/
lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (F : ι → MultilinearPoly n)
    (x : Fin n → ℝ) : (∑ i ∈ s, F i).eval x = ∑ i ∈ s, (F i).eval x := by
  classical
  unfold MultilinearPoly.eval
  simp only [MultilinearPoly.coeff_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- `chiAB` of two strictly increasing enumerations is the product over the paired coordinates. -/
lemma chiAB_eval_eq_prod_of_strictMono {d : ℕ} (a b : Fin d → Fin n) (ha : StrictMono a)
    (hb : StrictMono b) (hdisj : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (x : Fin n → ℝ) :
    (YoungBasis.chiAB (Finset.univ.image a) (Finset.univ.image b)).eval x =
      ∏ i, (x (a i) - x (b i)) := by
  classical
  set A := Finset.univ.image a with hAdef
  set B := Finset.univ.image b with hBdef
  have hA : A.card = d := by
    rw [hAdef, Finset.card_image_of_injective _ ha.injective, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = d := by
    rw [hBdef, Finset.card_image_of_injective _ hb.injective, Finset.card_univ, Fintype.card_fin]
  have hcard : A.card = B.card := hA.trans hB.symm
  rw [YoungBasis.chiAB_eval_eq_prod A B hcard hdisj x]
  have key : ∀ (k : ℕ) (hk : A.card = k),
      ∏ i : Fin A.card, (x (A.orderEmbOfFin rfl i) - x (B.orderEmbOfFin hcard.symm i)) =
        ∏ i : Fin k, (x (A.orderEmbOfFin hk i) - x (B.orderEmbOfFin (hcard.symm.trans hk) i)) := by
    intro k hk
    subst hk
    rfl
  rw [key d hA]
  have hea : (fun i => A.orderEmbOfFin hA i) = a :=
    (Finset.orderEmbOfFin_unique hA (fun i => by simp [hAdef]) ha).symm
  have heb : (fun i => B.orderEmbOfFin (hcard.symm.trans hA) i) = b :=
    (Finset.orderEmbOfFin_unique (hcard.symm.trans hA) (fun i => by simp [hBdef]) hb).symm
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show A.orderEmbOfFin hA i = a i from congrFun hea i,
    show B.orderEmbOfFin (hcard.symm.trans hA) i = b i from congrFun heb i]

end Generic

/-! ### The block polynomial -/

section Block

/-- Coordinate `k` of block `j` in `Fin (m * (4 + 6))`. -/
abbrev blockIdx (m : ℕ) (j : Fin m) (k : Fin (4 + 6)) : Fin (m * (4 + 6)) :=
  finProdFinEquiv (j, k)

/-- The block weights: `3` on the first four coordinates, `-2` on the last six. -/
def blockWeight : Fin (4 + 6) → ℝ := Fin.append (fun _ : Fin 4 => (3 : ℝ)) (fun _ : Fin 6 => -2)

lemma sum_blockWeight : ∑ k, blockWeight k = 0 := by
  rw [Fin.sum_univ_add]
  simp [blockWeight]
  norm_num

/-- The block form `φ(y) = ∑ₖ wₖ yₖ`. -/
def blockFn (y : Fin (4 + 6) → ℝ) : ℝ := ∑ k, blockWeight k * y k

/-- `φ = ∑_{k ≥ 1} wₖ (yₖ - y₀)`, since the weights sum to `0`. -/
lemma blockFn_eq_sum_sub (y : Fin (4 + 6) → ℝ) :
    blockFn y = ∑ k : Fin 9, blockWeight k.succ * (y k.succ - y 0) := by
  have h0 := sum_blockWeight
  rw [Fin.sum_univ_succ] at h0
  unfold blockFn
  rw [Fin.sum_univ_succ]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have : ∑ k : Fin 9, blockWeight k.succ = -blockWeight 0 := by linarith
  rw [this]
  ring

lemma blockIdx_strictMono (m : ℕ) (κ : Fin m → Fin (4 + 6)) :
    StrictMono fun j => blockIdx m j (κ j) := by
  intro j j' hjj'
  show (finProdFinEquiv (j, κ j)) < finProdFinEquiv (j', κ j')
  rw [Fin.lt_def]
  simp only [finProdFinEquiv_apply_val]
  have h1 := (κ j).isLt
  have h2 : j.val < j'.val := hjj'
  nlinarith

/-- The `A`-set of one product term: coordinate `c j + 1` of each block. -/
def blockA (m : ℕ) (c : Fin m → Fin 9) : Finset (Fin (m * (4 + 6))) :=
  Finset.univ.image fun j => blockIdx m j (c j).succ

/-- The `B`-set: coordinate `0` of each block. -/
def blockB (m : ℕ) : Finset (Fin (m * (4 + 6))) :=
  Finset.univ.image fun j => blockIdx m j 0

lemma disjoint_blockA_blockB (m : ℕ) (c : Fin m → Fin 9) : Disjoint (blockA m c) (blockB m) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [blockA, blockB, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
  obtain ⟨j, rfl⟩ := hx
  obtain ⟨j', hj'⟩ := hx'
  have := finProdFinEquiv.injective hj'
  simp only [Prod.mk.injEq] at this
  exact Fin.succ_ne_zero _ this.2.symm

lemma card_blockA (m : ℕ) (c : Fin m → Fin 9) : (blockA m c).card = m := by
  rw [blockA, Finset.card_image_of_injective _ (blockIdx_strictMono m _).injective,
    Finset.card_univ, Fintype.card_fin]

/-- `P = ∏ⱼ φ(block j)` written as a combination of `chiAB` polynomials. -/
def blockPoly (m : ℕ) : MultilinearPoly (m * (4 + 6)) :=
  ∑ c : Fin m → Fin 9, (∏ j, blockWeight (c j).succ) • YoungBasis.chiAB (blockA m c) (blockB m)

lemma blockPoly_harmonic (m : ℕ) : MultilinearPoly.harmonicOp (blockPoly m) = 0 := by
  unfold blockPoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_smul, YoungBasis.chiAB_harmonic, smul_zero]

lemma blockPoly_hasPureDegree (m : ℕ) : MultilinearPoly.hasPureDegree (blockPoly m) m := by
  intro S hS
  unfold blockPoly
  rw [MultilinearPoly.coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Boolean.coeff_smul]
  have h := YoungBasis.chiAB_hasPureDegree (blockA m c) (blockB m) S (by rw [card_blockA]; exact hS)
  rw [h, mul_zero]

/-- `P` evaluates to `∏ⱼ φ(block j)`. -/
lemma blockPoly_eval (m : ℕ) (x : Fin (m * (4 + 6)) → ℝ) :
    (blockPoly m).eval x = ∏ j : Fin m, blockFn (fun k => x (blockIdx m j k)) := by
  classical
  unfold blockPoly
  rw [eval_finset_sum_poly]
  have hterm : ∀ c : Fin m → Fin 9,
      ((∏ j, blockWeight (c j).succ) • YoungBasis.chiAB (blockA m c) (blockB m)).eval x =
        ∏ j, blockWeight (c j).succ * (x (blockIdx m j (c j).succ) - x (blockIdx m j 0)) := by
    intro c
    rw [Boolean.eval_smul, blockA, blockB,
      chiAB_eval_eq_prod_of_strictMono _ _ (blockIdx_strictMono m _)
        (blockIdx_strictMono m (fun _ => 0)) (disjoint_blockA_blockB m c) x,
      Finset.prod_mul_distrib]
  simp only [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin m) (k : Fin 9) =>
    blockWeight k.succ * (x (blockIdx m j k.succ) - x (blockIdx m j 0)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [blockFn_eq_sum_sub]

end Block

/-! ### Block expectations -/

section BlockMeans

/-- `φ` on a Boolean block is `3 X - 2 Y` with `X`, `Y` the Hamming weights of the two groups. -/
lemma blockFn_bool (y : Fin (4 + 6) → Bool) :
    blockFn (fun k => if y k then 1 else 0) =
      3 * (hammingWeight (fun i : Fin 4 => y (Fin.castAdd 6 i)) : ℝ) -
        2 * (hammingWeight (fun i : Fin 6 => y (Fin.natAdd 4 i)) : ℝ) := by
  classical
  unfold blockFn hammingWeight
  rw [Fin.sum_univ_add, natCast_card_filter, natCast_card_filter]
  simp only [blockWeight, Fin.append_left, Fin.append_right, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The block's first absolute moment under `μ_{1/10}`. -/
lemma cubeMeanP_abs_blockFn :
    cubeMeanP (4 + 6) (1 / 10) (fun y => |blockFn (fun k => if y k then 1 else 0)|) =
      519241131 / 312500000 := by
  simp only [blockFn_bool]
  rw [cubeMeanP_two_groups 4 6 (1 / 10) (by norm_num) (fun i j => |3 * (i : ℝ) - 2 * j|)]
  simp only [binomWeight, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose, abs_of_nonneg, abs_of_nonpos]

/-- The block's second moment under `μ_{1/1000}` is `60 q (1-q)`. -/
lemma cubeMeanP_sq_blockFn :
    cubeMeanP (4 + 6) (1 / 1000) (fun y => (blockFn (fun k => if y k then 1 else 0)) ^ 2) =
      60 * (1 / 1000) * (1 - 1 / 1000) := by
  simp only [blockFn_bool]
  rw [cubeMeanP_two_groups 4 6 (1 / 1000) (by norm_num) (fun i j => (3 * (i : ℝ) - 2 * j) ^ 2)]
  simp only [binomWeight, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

lemma blockPoly_eval_boolToReal (m : ℕ) (x : Fin (m * (4 + 6)) → Bool) :
    (blockPoly m).eval (boolToReal x) =
      ∏ j : Fin m, blockFn (fun k => if x (blockIdx m j k) then 1 else 0) := by
  rw [blockPoly_eval]
  rfl

/-- `E_{μ_q} P² = (60 q (1-q))^m` at `q = 1/1000`. -/
lemma cubeMeanP_blockPoly_sq (m : ℕ) :
    cubeMeanP (m * (4 + 6)) (1 / 1000) (fun x => ((blockPoly m).eval (boolToReal x)) ^ 2) =
      (60 * (1 / 1000) * (1 - 1 / 1000)) ^ m := by
  simp only [blockPoly_eval_boolToReal, ← Finset.prod_pow]
  rw [cubeMeanP_prod_blocks m (4 + 6) (1 / 1000)
    (fun y => (blockFn (fun k => if y k then 1 else 0)) ^ 2), cubeMeanP_sq_blockFn]

/-- `E_{μ_{1/10}} |t P| = t (E|φ|)^m` for `t ≥ 0`. -/
lemma cubeMeanP_abs_smul_blockPoly (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    cubeMeanP (m * (4 + 6)) (1 / 10) (fun x => |t * (blockPoly m).eval (boolToReal x)|) =
      t * (519241131 / 312500000) ^ m := by
  have h1 : (fun x : Fin (m * (4 + 6)) → Bool => |t * (blockPoly m).eval (boolToReal x)|) =
      fun x => t * ∏ j : Fin m, |blockFn (fun k => if x (blockIdx m j k) then 1 else 0)| := by
    funext x
    rw [abs_mul, abs_of_nonneg ht, blockPoly_eval_boolToReal, Finset.abs_prod]
  rw [h1]
  have h2 : cubeMeanP (m * (4 + 6)) (1 / 10) (fun x => t * ∏ j : Fin m,
        |blockFn (fun k => if x (blockIdx m j k) then 1 else 0)|) =
      t * cubeMeanP (m * (4 + 6)) (1 / 10) (fun x => ∏ j : Fin m,
        |blockFn (fun k => if x (blockIdx m j k) then 1 else 0)|) := by
    unfold cubeMeanP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h2, cubeMeanP_prod_blocks m (4 + 6) (1 / 10)
    (fun y => |blockFn (fun k => if y k then 1 else 0)|), cubeMeanP_abs_blockFn]

end BlockMeans

/-! ### The slice second moment is controlled by a cube second moment -/

/-- `E_ν P² · Pr_{μ_q}[|x| = r] ≤ E_{μ_q} P²`. -/
lemma avg_sq_mul_binomWeight_le_cubeMeanP {n r : ℕ} (hrn : r ≤ n) (P : MultilinearPoly n)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    avg (fun S : Slice n r => (restrictSlice (n := n) (r := r) P S) ^ 2) * binomWeight n q r ≤
      cubeMeanP n q (fun x => (P.eval (boolToReal x)) ^ 2) := by
  classical
  set G : (Fin n → Bool) → ℝ := fun x => (P.eval (boolToReal x)) ^ 2 with hG
  have hsl : ∀ k, 0 ≤ sliceAvgBool n k G := by
    intro k
    unfold sliceAvgBool
    split_ifs
    · exact le_rfl
    · unfold avg
      exact div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hr : sliceAvgBool n r G =
      avg (fun S : Slice n r => (restrictSlice (n := n) (r := r) P S) ^ 2) := by
    unfold sliceAvgBool
    have hcard : Fintype.card (Slice n r) ≠ 0 := by
      rw [card_slice]; exact (Nat.choose_pos hrn).ne'
    rw [dite_eq_left hrn, dite_eq_right hcard]
    congr 1
    funext S
    have : boolToReal (fun i => decide (i ∈ S.1)) = indicatorVec S.1 := by
      funext i
      simp [boolToReal, indicatorVec]
    simp only [hG, this]
    rfl
  rw [cubeMeanP_eq_sum_binomWeight_sliceAvg n q hq G, ← hr, mul_comm]
  have hmem : r ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hrn)
  exact Finset.single_le_sum (f := fun k => binomWeight n q k * sliceAvgBool n k G)
    (fun k _ => mul_nonneg (binomWeight_nonneg n q hq.le hq1.le k) (hsl k)) hmem

/-! ### Numerics -/

lemma pow_div_mul_pow_aux (X Y Z W C : ℝ) (hY : 0 < Y) (hZ : 0 < Z) (hC : 0 < C) (m : ℕ) :
    X ^ m / (C * Y ^ m * Z ^ m) * (C * W ^ m) = (X * W / (Y * Z)) ^ m := by
  rw [div_pow, mul_pow, mul_pow]
  field_simp

/-- The per-block growth factor `s = ρ² (E|φ|)² (1-q)^8 / 60` at `ρ = 99/100`, `q = 1/1000`. -/
def cubeCounterRatio : ℝ :=
  (99 / 100) ^ 2 * (519241131 / 312500000) ^ 2 * (1 - 1 / 1000) ^ 8 / 60

lemma one_lt_nine_exp_one_mul_cubeCounterRatio : 1 < 9 * Real.exp 1 * cubeCounterRatio := by
  have he := Real.exp_one_gt_d9
  have hs : (37 / 100 : ℝ) < 9 * cubeCounterRatio := by
    unfold cubeCounterRatio; norm_num
  nlinarith

/-! ### The counterexample -/

/-- **Counterexample to Corollary 5.12 at the `μ_p` endpoint.** At `p = 1/10`,
`δ = 1/100`, `ψ = |·|`: for every `τ > 0` and `M` there is `R` such that for every `m ≥ R` some
`f` on `Slice (10m) m` has variance at most `1`, all influences at most `τ`, and
`E_{μ_p} |U_{99/100} f| - E_ν |U_{99/100} f| ≥ M`. -/
theorem noise_counterexample_cube (τ : ℝ) (hτ : 0 < τ) (M : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ m : ℕ, R ≤ m → ∃ f : Slice (m * (4 + 6)) m → ℝ,
      avg (fun S => f S ^ 2) - (avg f) ^ 2 ≤ 1 ∧
      (∀ i : Fin (m * (4 + 6)), sliceInfluence (n := m * (4 + 6)) (r := m) f i ≤ τ) ∧
      M ≤ cubeMeanP (m * (4 + 6)) (1 / 10) (fun x =>
          |harmonicExtensionBool (n := m * (4 + 6)) (r := m) (heatOp (99 / 100) f) x|) -
        avg (fun S => |heatOp (99 / 100) f S|) := by
  classical
  set τ' := min τ 1 with hτ'
  have hτ'0 : 0 < τ' := lt_min hτ one_pos
  have hτ'1 : τ' ≤ 1 := min_le_right _ _
  have hτ'τ : τ' ≤ τ := min_le_left _ _
  set a := 9 * Real.exp 1 * cubeCounterRatio with ha
  have ha1 : 1 < a := one_lt_nine_exp_one_mul_cubeCounterRatio
  set M' := max M 0 + 1 with hM'
  have hM'0 : 0 < M' := by have := le_max_right M 0; linarith
  obtain ⟨R, hR1, hR⟩ := exists_le_mul_pow_div_sqrt (τ' / (4 * Real.exp 1)) a (M' ^ 2)
    (by positivity) ha1
  refine ⟨R, hR1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans hR1 hm
  have hm0 : 0 < m := hm1
  have hmn : m < m * (4 + 6) := by omega
  have hdeg : m ≤ min m (m * (4 + 6) - m) := le_min le_rfl (by omega)
  set P := blockPoly m with hP
  set F : Slice (m * (4 + 6)) m → ℝ := restrictSlice (n := m * (4 + 6)) (r := m) P with hF
  set q : ℝ := 1 / 1000 with hq
  set L : ℝ := 519241131 / 312500000 with hL
  have hL0 : 0 < L := by norm_num [hL]
  set Q2 : ℝ := 60 * q * (1 - q) with hQ2
  have hQ20 : 0 < Q2 := by norm_num [hQ2, hq]
  set Cn : ℝ := ((m * (4 + 6)).choose m : ℝ) with hCn
  have hCn0 : 0 < Cn := by rw [hCn]; exact_mod_cast Nat.choose_pos hmn.le
  set bw := binomWeight (m * (4 + 6)) q m with hbw
  have hbw_eq : bw = Cn * q ^ m * (1 - q) ^ (9 * m) := by
    rw [hbw, binomWeight, show m * (4 + 6) - m = 9 * m by omega]
  have hbw0 : 0 < bw := by rw [hbw_eq]; norm_num [hq]; positivity
  set U : ℝ := Q2 ^ m / bw with hU
  have hU0 : 0 < U := by positivity
  -- the slice second moment
  have hF2 : avg (fun S => F S ^ 2) ≤ U := by
    have h := avg_sq_mul_binomWeight_le_cubeMeanP hmn.le P q (by norm_num [hq]) (by norm_num [hq])
    rw [hP, cubeMeanP_blockPoly_sq] at h
    rw [hU, le_div_iff₀ hbw0]
    exact h
  have hF20 : 0 ≤ avg (fun S => F S ^ 2) := by
    unfold avg; exact div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (Nat.cast_nonneg _)
  set c := Real.sqrt (τ' / 4 / U) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = τ' / 4 / U := Real.sq_sqrt (by positivity)
  have hcU : c ^ 2 * U = τ' / 4 := by rw [hc2]; field_simp
  have avg_cmul : ∀ (k : ℝ) (g : Slice (m * (4 + 6)) m → ℝ),
      avg (fun S => k * g S) = k * avg g := by
    intro k g
    unfold avg
    rw [← Finset.mul_sum, mul_div_assoc]
  set f : Slice (m * (4 + 6)) m → ℝ := c • F with hf
  have hf2 : avg (fun S => f S ^ 2) ≤ τ' / 4 := by
    have : (fun S => f S ^ 2) = fun S => c ^ 2 * F S ^ 2 := by
      funext S; simp [hf, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [this, avg_cmul, ← hcU]
    exact mul_le_mul_of_nonneg_left hF2 (sq_nonneg c)
  refine ⟨f, ?_, ?_, ?_⟩
  · have := sq_nonneg (avg f)
    linarith
  · intro i
    calc sliceInfluence (n := m * (4 + 6)) (r := m) f i ≤ 4 * avg (fun S => f S ^ 2) :=
          sliceInfluence_le_four_mul_avg_sq f i
      _ ≤ 4 * (τ' / 4) := by linarith
      _ = τ' := by ring
      _ ≤ τ := hτ'τ
  · set ρ : ℝ := 99 / 100 with hρ
    set t := ρ ^ m * c with ht
    have ht0 : 0 ≤ t := by positivity
    have htc : t ≤ c := by
      have : ρ ^ m ≤ 1 := pow_le_one₀ (by norm_num [hρ]) (by norm_num [hρ])
      calc t = ρ ^ m * c := rfl
        _ ≤ 1 * c := mul_le_mul_of_nonneg_right this hc0
        _ = c := one_mul c
    have hheat : heatOp ρ f = t • F := by
      rw [hf, hF, heatOp_smul_restrictSlice_of_pureDegree P hm0 hmn (blockPoly_harmonic m) m
        (blockPoly_hasPureDegree m) hdeg]
    -- slice side
    have hslice : avg (fun S => |heatOp ρ f S|) ≤ 1 := by
      have hg2 : avg (fun S => (heatOp ρ f S) ^ 2) ≤ 1 / 4 := by
        have : (fun S => (heatOp ρ f S) ^ 2) = fun S => t ^ 2 * F S ^ 2 := by
          funext S; rw [hheat]; simp [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [this, avg_cmul]
        have h1 : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht0 htc 2
        calc t ^ 2 * avg (fun S => F S ^ 2) ≤ c ^ 2 * U :=
              mul_le_mul h1 hF2 hF20 (sq_nonneg c)
          _ = τ' / 4 := hcU
          _ ≤ 1 / 4 := by linarith
      have hpt : ∀ S, |heatOp ρ f S| ≤ 1 / 2 + (heatOp ρ f S) ^ 2 / 2 := by
        intro S
        nlinarith [sq_nonneg (|heatOp ρ f S| - 1), sq_abs (heatOp ρ f S)]
      have : avg (fun S => |heatOp ρ f S|) ≤ avg (fun S => 1 / 2 + (heatOp ρ f S) ^ 2 / 2) := by
        unfold avg
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => hpt S) (Nat.cast_nonneg _)
      have heq : avg (fun S => 1 / 2 + (heatOp ρ f S) ^ 2 / 2) =
          1 / 2 + avg (fun S => (heatOp ρ f S) ^ 2) / 2 := by
        have hne : Nonempty (Slice (m * (4 + 6)) m) := nonempty_slice hm0 hmn
        unfold avg
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_div]
        have : (Fintype.card (Slice (m * (4 + 6)) m) : ℝ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        field_simp
      linarith
    -- cube side
    have hcube : cubeMeanP (m * (4 + 6)) (1 / 10) (fun x =>
        |harmonicExtensionBool (n := m * (4 + 6)) (r := m) (heatOp ρ f) x|) = t * L ^ m := by
      have : (fun x => |harmonicExtensionBool (n := m * (4 + 6)) (r := m) (heatOp ρ f) x|) =
          fun x => |t * P.eval (boolToReal x)| := by
        funext x
        rw [hheat, hF, harmonicExtensionBool,
          harmonicExtension_smul_restrictSlice_of_harmonic P hmn.le (blockPoly_harmonic m) m
            (fun S hS => blockPoly_hasPureDegree m S (Nat.ne_of_gt hS)) hdeg t]
      rw [this, hP, cubeMeanP_abs_smul_blockPoly m t ht0]
    -- growth
    have hUs : U * (Cn * cubeCounterRatio ^ m) = (ρ ^ 2 * L ^ 2) ^ m := by
      have hkey : Q2 * cubeCounterRatio = q * (1 - q) ^ 9 * (ρ ^ 2 * L ^ 2) := by
        rw [hQ2, cubeCounterRatio, hq, hρ, hL]; ring
      have hq0 : (0 : ℝ) < q := by norm_num [hq]
      have hq1 : (0 : ℝ) < (1 - q) ^ 9 := by norm_num [hq]
      have hdiv : Q2 * cubeCounterRatio / (q * (1 - q) ^ 9) = ρ ^ 2 * L ^ 2 := by
        rw [hkey]; exact mul_div_cancel_left₀ _ (mul_pos hq0 hq1).ne'
      rw [hU, hbw_eq, pow_mul, pow_div_mul_pow_aux _ _ _ _ _ hq0 hq1 hCn0, hdiv]
    have hG2 : (t * L ^ m) ^ 2 = τ' / 4 * (Cn * cubeCounterRatio ^ m) := by
      have e1 : (t * L ^ m) ^ 2 = c ^ 2 * (ρ ^ 2 * L ^ 2) ^ m := by
        rw [ht, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      rw [e1, ← hUs, ← mul_assoc, hcU]
    have hbound : M' ^ 2 ≤ (t * L ^ m) ^ 2 := by
      rw [hG2]
      have h1 := hR m hm
      have h2 := choose_mul_ratio_pow_ge m hm1
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have hsr : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm0)
      have hs0 : 0 ≤ cubeCounterRatio := by unfold cubeCounterRatio; norm_num
      have hC : (9 * Real.exp 1) ^ m / (Real.exp 1 * Real.sqrt m) ≤ Cn := by
        rw [hCn, show m * (4 + 6) = 10 * m by ring]
        exact choose_ten_mul_ge m hm1
      have h3 : a ^ m / (Real.exp 1 * Real.sqrt m) ≤ Cn * cubeCounterRatio ^ m := by
        calc a ^ m / (Real.exp 1 * Real.sqrt m)
            = (9 * Real.exp 1) ^ m / (Real.exp 1 * Real.sqrt m) * cubeCounterRatio ^ m := by
              rw [ha, mul_pow]; ring
          _ ≤ Cn * cubeCounterRatio ^ m :=
              mul_le_mul_of_nonneg_right hC (pow_nonneg hs0 m)
      calc M' ^ 2 ≤ τ' / (4 * Real.exp 1) * a ^ m / Real.sqrt m := h1
        _ = τ' / 4 * (a ^ m / (Real.exp 1 * Real.sqrt m)) := by field_simp
        _ ≤ τ' / 4 * (Cn * cubeCounterRatio ^ m) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have hG : M' ≤ t * L ^ m :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hbound
    rw [hcube]
    have := le_max_left M 0
    linarith

/-! ### The `μ_p` half of the printed statement is false -/

/-- The `μ_p` half of `CorInvarianceNoiseTex`. False (`not_corInvarianceNoiseTexCube`). -/
def CorInvarianceNoiseTexCube : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 →
  ∃ Zp Cp : ℝ, ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
    ∀ (f : Slice n r → ℝ), avg (fun S => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
    ∀ (τ : ℝ), (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
    ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C), LipschitzWith ⟨C, hC⟩ ψ →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      τ ≤ ε ^ (Zp / δ) → ε ^ (-(Zp / δ)) ≤ (n : ℝ) →
        |endpointMean (n := n) (r := r) Endpoint.cube p (heatOp (1 - δ) f) ψ -
            avg (fun S => ψ (heatOp (1 - δ) f S))| ≤ Cp * C * ε

/-- The printed statement implies its `μ_p` half. -/
lemma corInvarianceNoiseTexCube_of_tex (h : CorInvarianceNoiseTex) :
    CorInvarianceNoiseTexCube := by
  intro p hp0 hp1
  obtain ⟨Zp, Cp, hZ⟩ := h p hp0 hp1
  exact ⟨Zp, Cp, fun hrn hn hp f hV τ hi ψ C hC hψ ε δ hε hε2 hδ hδ2 hτ hN =>
    hZ hrn hn hp f hV τ hi ψ C hC hψ ε δ hε hε2 hδ hδ2 hτ hN Endpoint.cube⟩

/-- The `μ_p` half of the printed Corollary 5.12 is false (at `p = 1/10`). -/
theorem not_corInvarianceNoiseTexCube : ¬ CorInvarianceNoiseTexCube := by
  intro h
  obtain ⟨Zp, Cp, hZ⟩ := h (1 / 10) (by norm_num) (by norm_num)
  set ε : ℝ := 1 / 4 with hε
  set δ : ℝ := 1 / 100 with hδ
  set τ : ℝ := ε ^ (Zp / δ) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨R, hR1, hR⟩ := noise_counterexample_cube τ hτ0 (Cp / 4 + 1)
  set N : ℝ := ε ^ (-(Zp / δ)) with hN
  set m : ℕ := max R ⌈N⌉₊ with hm
  have hmR : R ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := le_trans hR1 hmR
  obtain ⟨f, hV, hinf, hgap⟩ := hR m hmR
  have hmn : m ≤ m * (4 + 6) := by omega
  have hn0 : 0 < m * (4 + 6) := by omega
  have hp : (1 / 10 : ℝ) = (m : ℝ) / ((m * (4 + 6) : ℕ) : ℝ) := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    push_cast; field_simp
  have hNn : N ≤ ((m * (4 + 6) : ℕ) : ℝ) := by
    have h1 : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
    have h2 : (⌈N⌉₊ : ℝ) ≤ m := by exact_mod_cast le_max_right R ⌈N⌉₊
    have h3 : (m : ℝ) ≤ ((m * (4 + 6) : ℕ) : ℝ) := by exact_mod_cast hmn
    linarith
  have hmain := hZ (n := m * (4 + 6)) (r := m) hmn hn0 hp f hV τ hinf (fun x => |x|) 1 zero_le_one
    lipschitzWith_one_abs_real ε δ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hNn
  have hρ : (1 : ℝ) - δ = 99 / 100 := by rw [hδ]; norm_num
  rw [hρ] at hmain
  simp only [endpointMean] at hmain
  have := (abs_le.1 hmain).2
  rw [hε] at this
  linarith

/-- The printed Corollary 5.12 fails at each endpoint separately. -/
theorem not_corInvarianceNoiseTex_eachEndpoint :
    ¬ CorInvarianceNoiseTexGaussian ∧ ¬ CorInvarianceNoiseTexCube :=
  ⟨not_corInvarianceNoiseTexGaussian, not_corInvarianceNoiseTexCube⟩

end

end

end

end Invariance.FKMW
