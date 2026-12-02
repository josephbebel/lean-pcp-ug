import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.BitIndices
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# Power-coordinate substitution for the powering step

Proposition 5.1 of Moshkovitz–Raz, *Sub-constant error probabilistically checkable proof of
almost-linear size*, uses the binary powered-coordinate embedding:
replace each original coordinate `xᵢ` by the block
`(xᵢ^(2^0), …, xᵢ^(2^(d* - 1)))`, where `d* = ⌈log₂(d + 1)⌉`.  Pulling a polynomial back
along this embedding multiplies total degree by at most the largest represented power, which
is at most the degree parameter `d` (Proposition 5.1(3)); conversely every polynomial of degree
at most `d` in `m` variables factors through the embedding with degree at most `m d*`
(Proposition 5.1(2)).

The first two lemmas prove the general degree bound for polynomial substitutions
(`totalDegree_aeval_le_mul_of_coordinate_totalDegree_le`).  The rest of the file specializes
it to the binary power embedding and constructs the low-degree polynomial `Q*` of
Proposition 5.1 by binary expansion of exponents (`ppcptoPowerLift`).
-/

namespace PCP.MRAlmostLinear
section
open PCP.MRLowDegree

noncomputable section

open scoped BigOperators

variable {σ τ R : Type*}

/--
Evaluating a monomial under a substitution whose coordinate images have degree
at most `D` produces a polynomial of degree at most
`monomialTotalDegree m * D`.
-/
theorem totalDegree_aeval_monomial_le_monomialTotalDegree_mul
    [CommSemiring R] [DecidableEq σ] [DecidableEq τ]
    (φ : σ → MvPolynomial τ R)
    {D : ℕ} (hφ : ∀ i : σ, (φ i).totalDegree ≤ D)
    (m : σ →₀ ℕ) (c : R) :
    (MvPolynomial.aeval φ (MvPolynomial.monomial m c)).totalDegree ≤
      monomialTotalDegree m * D := by
  classical
  rw [MvPolynomial.aeval_monomial]
  have hprod :
      (m.prod fun i k => φ i ^ k) =
        ∏ i ∈ m.support, φ i ^ m i := by
    rfl
  calc
    (algebraMap R (MvPolynomial τ R) c *
        m.prod (fun i k => φ i ^ k)).totalDegree
        ≤ (algebraMap R (MvPolynomial τ R) c).totalDegree +
            (m.prod (fun i k => φ i ^ k)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (m.prod (fun i k => φ i ^ k)).totalDegree := by
          simp
    _ = (m.prod (fun i k => φ i ^ k)).totalDegree := by ring
    _ = (∏ i ∈ m.support, φ i ^ m i).totalDegree := by rw [hprod]
    _ ≤ ∑ i ∈ m.support, (φ i ^ m i).totalDegree :=
          MvPolynomial.totalDegree_finsetProd m.support (fun i => φ i ^ m i)
    _ ≤ ∑ i ∈ m.support, m i * (φ i).totalDegree := by
          exact Finset.sum_le_sum fun i _hi => MvPolynomial.totalDegree_pow (φ i) (m i)
    _ ≤ ∑ i ∈ m.support, m i * D := by
          exact Finset.sum_le_sum fun i _hi =>
            Nat.mul_le_mul_left (m i) (hφ i)
    _ = monomialTotalDegree m * D := by
          simp [monomialTotalDegree, Finsupp.sum, Finset.sum_mul]

/--
Substituting coordinate polynomials of degree at most `D` multiplies total
degree by at most `D`.
-/
theorem totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    [CommSemiring R] [DecidableEq σ] [DecidableEq τ]
    (φ : σ → MvPolynomial τ R)
    {D : ℕ} (hφ : ∀ i : σ, (φ i).totalDegree ≤ D)
    (P : MvPolynomial σ R) :
    (MvPolynomial.aeval φ P).totalDegree ≤ P.totalDegree * D := by
  classical
  calc
    (MvPolynomial.aeval φ P).totalDegree =
        (MvPolynomial.aeval φ
          (∑ m ∈ P.support,
            MvPolynomial.monomial m ((P).coeff (m)))).totalDegree := by
          rw [← MvPolynomial.as_sum P]
    _ =
        (∑ m ∈ P.support,
          MvPolynomial.aeval φ
            (MvPolynomial.monomial m ((P).coeff (m)))).totalDegree := by
          rw [MvPolynomial.aeval_sum]
    _ ≤ P.totalDegree * D := by
          apply MvPolynomial.totalDegree_finsetSum_le
          intro m hm
          calc
            (MvPolynomial.aeval φ
                (MvPolynomial.monomial m ((P).coeff (m)))).totalDegree
                ≤ monomialTotalDegree m * D :=
                  totalDegree_aeval_monomial_le_monomialTotalDegree_mul
                    φ hφ m ((P).coeff (m))
            _ ≤ P.totalDegree * D := by
                  exact Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree hm)

variable {K : Type*} [Field K]

/-- The paper's `d* = ceil(log(d+1))`, using base-two natural ceiling log. -/
def ppcptoDegreeStar (d : ℕ) : ℕ :=
  Nat.clog 2 (d + 1)

/-- The paper exponent represented by powered coordinate `j`: `2^j`. -/
def ppcptoPowerExponent (j : ℕ) : ℕ :=
  2 ^ j

/-- The powered-coordinate embedding `x ↦ (xᵢ^(2^0), …, xᵢ^(2^(d* - 1)))`. -/
def ppcptoPowerEmbedding (dStar : ℕ) (x : σ → K) : σ × Fin dStar → K :=
  fun a => x a.1 ^ ppcptoPowerExponent (a.2 : ℕ)

/-- Pull back a polynomial on powered coordinates to the original variables. -/
def ppcptoPowerPullback [DecidableEq σ] (dStar : ℕ)
    (P : MvPolynomial (σ × Fin dStar) K) : MvPolynomial σ K :=
  MvPolynomial.aeval
    (fun a : σ × Fin dStar => MvPolynomial.X a.1 ^ ppcptoPowerExponent (a.2 : ℕ)) P

/-- Evaluation commutes with the powered-coordinate pullback. -/
theorem eval_ppcptoPowerPullback [DecidableEq σ]
    (dStar : ℕ) (P : MvPolynomial (σ × Fin dStar) K) (x : σ → K) :
    MvPolynomial.eval x (ppcptoPowerPullback (K := K) dStar P) =
      MvPolynomial.eval (ppcptoPowerEmbedding (K := K) dStar x) P := by
  classical
  unfold ppcptoPowerPullback ppcptoPowerEmbedding
  rw [MvPolynomial.aeval_eq_eval₂Hom]
  rw [MvPolynomial.map_eval₂Hom]
  change
    MvPolynomial.eval₂Hom
        ((MvPolynomial.eval x).comp (MvPolynomial.C : K →+* MvPolynomial σ K))
        (fun i : σ × Fin dStar =>
          MvPolynomial.eval x
            (MvPolynomial.X i.1 ^ ppcptoPowerExponent (i.2 : ℕ))) P =
      MvPolynomial.eval₂Hom (RingHom.id K)
        (fun i : σ × Fin dStar => x i.1 ^ ppcptoPowerExponent (i.2 : ℕ)) P
  apply MvPolynomial.eval₂Hom_congr
  · ext r
    simp
  · funext i
    simp
  · rfl

/--
The powered-coordinate pullback multiplies total degree by any uniform upper
bound on the represented powers.
-/
theorem ppcptoPowerPullback_totalDegree_le_of_exponent_le [DecidableEq σ]
    (dStar D : ℕ) (hD : ∀ j : Fin dStar, ppcptoPowerExponent (j : ℕ) ≤ D)
    (P : MvPolynomial (σ × Fin dStar) K) :
    (ppcptoPowerPullback (K := K) dStar P).totalDegree ≤ P.totalDegree * D := by
  classical
  apply totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
  intro a
  calc
    (MvPolynomial.X a.1 ^ ppcptoPowerExponent (a.2 : ℕ) :
        MvPolynomial σ K).totalDegree
        = ppcptoPowerExponent (a.2 : ℕ) :=
          MvPolynomial.totalDegree_X_pow a.1 (ppcptoPowerExponent (a.2 : ℕ))
    _ ≤ D := hD a.2

/-- Every represented binary power is strictly below `d + 1`. -/
theorem ppcptoPowerExponent_lt_succ_of_fin_degreeStar
    (d : ℕ) (j : Fin (ppcptoDegreeStar d)) :
    ppcptoPowerExponent (j : ℕ) < d + 1 := by
  exact (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)
    (x := d + 1) (y := (j : ℕ))).mp j.2

/-- Every represented binary power is at most the degree parameter `d`. -/
theorem ppcptoPowerExponent_le_of_fin_degreeStar
    (d : ℕ) (j : Fin (ppcptoDegreeStar d)) :
    ppcptoPowerExponent (j : ℕ) ≤ d := by
  have hlt := ppcptoPowerExponent_lt_succ_of_fin_degreeStar d j
  omega

/-- A monomial exponent is bounded by the total degree of the monomial. -/
theorem monomialExponent_le_monomialTotalDegree
    (m : σ →₀ ℕ) (s : σ) :
    m s ≤ monomialTotalDegree m := by
  classical
  by_cases hs : s ∈ m.support
  · rw [monomialTotalDegree, Finsupp.sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
  · have hzero : m s = 0 := by
      by_contra hne
      exact hs (Finsupp.mem_support_iff.mpr hne)
    simp [hzero]

/--
Every binary bit of a monomial exponent fits into the powered-coordinate block
when the monomial has total degree at most `d`.
-/
theorem ppcptoPowerIndex_lt_degreeStar_of_mem_bitIndices
    (d : ℕ) {m : σ →₀ ℕ} (hm : monomialTotalDegree m ≤ d)
    (s : σ) {j : ℕ} (hj : j ∈ (m s).bitIndices) :
    j < ppcptoDegreeStar d := by
  have hpow_le_ms : 2 ^ j ≤ m s := Nat.two_pow_le_of_mem_bitIndices hj
  have hms_le_deg : m s ≤ monomialTotalDegree m :=
    monomialExponent_le_monomialTotalDegree m s
  have hpow_lt : 2 ^ j < d + 1 := by
    omega
  exact (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)
    (x := d + 1) (y := j)).mpr hpow_lt

/--
The powered-coordinate variable `X_(s, j)` for bit `j` of the exponent of `x_s`, standing for
`x_s^(2^j)`. Bits `j ≥ d*` outside the block give `1`; for a monomial of total degree at most
`d` no relevant bit lies outside the block.
-/
def ppcptoPowerLiftBitVariable
    (d : ℕ) (s : σ) (j : ℕ) :
    MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K :=
  if hj : j < ppcptoDegreeStar d then
    MvPolynomial.X (s, ⟨j, hj⟩)
  else
    1

/-- The powered-coordinate variable for a relevant bit evaluates to `x_s^(2^j)`. -/
theorem eval_ppcptoPowerLiftBitVariable_of_mem_bitIndices
    (d : ℕ) {m : σ →₀ ℕ} (hm : monomialTotalDegree m ≤ d)
    (s : σ) {j : ℕ} (hj : j ∈ (m s).bitIndices) (x : σ → K) :
    MvPolynomial.eval (ppcptoPowerEmbedding (K := K) (ppcptoDegreeStar d) x)
        (ppcptoPowerLiftBitVariable (K := K) d s j) =
      x s ^ 2 ^ j := by
  have hjlt := ppcptoPowerIndex_lt_degreeStar_of_mem_bitIndices d hm s hj
  simp [ppcptoPowerLiftBitVariable, hjlt, ppcptoPowerEmbedding, ppcptoPowerExponent]

/-- Each powered-coordinate bit variable has degree at most one. -/
theorem ppcptoPowerLiftBitVariable_totalDegree_le
    (d : ℕ) (s : σ) (j : ℕ) :
    (ppcptoPowerLiftBitVariable (K := K) d s j).totalDegree ≤ 1 := by
  unfold ppcptoPowerLiftBitVariable
  by_cases hj : j < ppcptoDegreeStar d
  · simp [hj, MvPolynomial.totalDegree_X]
  · simp [hj]

/--
The explicit binary expansion of one monomial in the powered-coordinate
variables.  For each original exponent `e`, this multiplies the variables
whose indices are the `1` bits of `e`.
-/
def ppcptoPowerLiftMonomial [DecidableEq σ]
    (d : ℕ) (m : σ →₀ ℕ) (c : K) :
    MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K :=
  MvPolynomial.C c *
    ∏ s ∈ m.support,
      ∏ j ∈ (m s).bitIndices.toFinset,
        ppcptoPowerLiftBitVariable (K := K) d s j

/-- The inner binary product evaluates to the original power `x_s^(m s)`. -/
theorem eval_ppcptoPowerLiftMonomial_inner [DecidableEq σ]
    (d : ℕ) (m : σ →₀ ℕ) (hm : monomialTotalDegree m ≤ d)
    (s : σ) (x : σ → K) :
    MvPolynomial.eval (ppcptoPowerEmbedding (K := K) (ppcptoDegreeStar d) x)
        (∏ j ∈ (m s).bitIndices.toFinset,
          ppcptoPowerLiftBitVariable (K := K) d s j) =
      x s ^ m s := by
  classical
  rw [MvPolynomial.eval_prod]
  calc
    (∏ j ∈ (m s).bitIndices.toFinset,
        MvPolynomial.eval (ppcptoPowerEmbedding (K := K) (ppcptoDegreeStar d) x)
          (ppcptoPowerLiftBitVariable (K := K) d s j))
        = ∏ j ∈ (m s).bitIndices.toFinset, x s ^ 2 ^ j := by
          apply Finset.prod_congr rfl
          intro j hj
          exact eval_ppcptoPowerLiftBitVariable_of_mem_bitIndices
            (K := K) d hm s (List.mem_toFinset.mp hj) x
    _ = x s ^ ∑ j ∈ (m s).bitIndices.toFinset, 2 ^ j := by
          exact Finset.prod_pow_eq_pow_sum (m s).bitIndices.toFinset
            (fun j => 2 ^ j) (x s)
    _ = x s ^ m s := by
          rw [List.sum_toFinset (fun j => 2 ^ j) Nat.bitIndices_nodup]
          rw [Nat.sum_map_two_pow_bitIndices]

/-- Evaluation of one explicit lifted monomial is the original monomial evaluation. -/
theorem eval_ppcptoPowerLiftMonomial [DecidableEq σ]
    (d : ℕ) (m : σ →₀ ℕ) (hm : monomialTotalDegree m ≤ d)
    (c : K) (x : σ → K) :
    MvPolynomial.eval (ppcptoPowerEmbedding (K := K) (ppcptoDegreeStar d) x)
        (ppcptoPowerLiftMonomial (K := K) d m c) =
      MvPolynomial.eval x (MvPolynomial.monomial m c) := by
  classical
  rw [ppcptoPowerLiftMonomial, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  rw [MvPolynomial.eval_prod, MvPolynomial.eval_monomial]
  congr 1
  calc
    (∏ s ∈ m.support,
        MvPolynomial.eval (ppcptoPowerEmbedding (K := K) (ppcptoDegreeStar d) x)
          (∏ j ∈ (m s).bitIndices.toFinset,
            ppcptoPowerLiftBitVariable (K := K) d s j))
        = ∏ s ∈ m.support, x s ^ m s := by
          apply Finset.prod_congr rfl
          intro s hs
          exact eval_ppcptoPowerLiftMonomial_inner (K := K) d m hm s x
    _ = m.prod fun s e => x s ^ e := by
          rfl

/-- The binary bit set of every exponent has at most `d*` entries. -/
theorem ppcptoPowerLiftMonomial_bitIndices_card_le
    (d : ℕ) (m : σ →₀ ℕ) (hm : monomialTotalDegree m ≤ d) (s : σ) :
    (m s).bitIndices.toFinset.card ≤ ppcptoDegreeStar d := by
  classical
  calc
    (m s).bitIndices.toFinset.card ≤ (Finset.range (ppcptoDegreeStar d)).card := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_range]
      exact ppcptoPowerIndex_lt_degreeStar_of_mem_bitIndices d hm s
        (List.mem_toFinset.mp hj)
    _ = ppcptoDegreeStar d := Finset.card_range (ppcptoDegreeStar d)

/-- One lifted monomial has total degree at most `|σ| · d*`. -/
theorem ppcptoPowerLiftMonomial_totalDegree_le [Fintype σ] [DecidableEq σ]
    (d : ℕ) (m : σ →₀ ℕ) (hm : monomialTotalDegree m ≤ d) (c : K) :
    (ppcptoPowerLiftMonomial (K := K) d m c).totalDegree ≤
      Fintype.card σ * ppcptoDegreeStar d := by
  classical
  have hinner :
      ∀ s : σ,
        (∏ j ∈ (m s).bitIndices.toFinset,
          ppcptoPowerLiftBitVariable (K := K) d s j :
            MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K).totalDegree ≤
          (m s).bitIndices.toFinset.card := by
    intro s
    calc
      (∏ j ∈ (m s).bitIndices.toFinset,
        ppcptoPowerLiftBitVariable (K := K) d s j :
          MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K).totalDegree
          ≤ ∑ j ∈ (m s).bitIndices.toFinset,
              (ppcptoPowerLiftBitVariable (K := K) d s j :
                MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K).totalDegree :=
            MvPolynomial.totalDegree_finsetProd (m s).bitIndices.toFinset
              (fun j => ppcptoPowerLiftBitVariable (K := K) d s j)
      _ ≤ ∑ j ∈ (m s).bitIndices.toFinset, 1 := by
            exact Finset.sum_le_sum fun j hj =>
              ppcptoPowerLiftBitVariable_totalDegree_le (K := K) d s j
      _ = (m s).bitIndices.toFinset.card := by
            simp
  calc
    (ppcptoPowerLiftMonomial (K := K) d m c).totalDegree
        ≤ (MvPolynomial.C c).totalDegree +
            (∏ s ∈ m.support,
              ∏ j ∈ (m s).bitIndices.toFinset,
                ppcptoPowerLiftBitVariable (K := K) d s j :
              MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K).totalDegree := by
          rw [ppcptoPowerLiftMonomial]
          exact MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 +
          (∏ s ∈ m.support,
            ∏ j ∈ (m s).bitIndices.toFinset,
              ppcptoPowerLiftBitVariable (K := K) d s j :
            MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K).totalDegree := by
          simp
    _ =
          (∏ s ∈ m.support,
            ∏ j ∈ (m s).bitIndices.toFinset,
              ppcptoPowerLiftBitVariable (K := K) d s j :
            MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K).totalDegree := by
          ring
    _ ≤ ∑ s ∈ m.support, (m s).bitIndices.toFinset.card := by
          refine (MvPolynomial.totalDegree_finsetProd m.support
            (fun s =>
              ∏ j ∈ (m s).bitIndices.toFinset,
                ppcptoPowerLiftBitVariable (K := K) d s j)).trans ?_
          exact Finset.sum_le_sum fun s hs => hinner s
    _ ≤ ∑ s ∈ m.support, ppcptoDegreeStar d := by
          exact Finset.sum_le_sum fun s hs =>
            ppcptoPowerLiftMonomial_bitIndices_card_le d m hm s
    _ = m.support.card * ppcptoDegreeStar d := by
          exact Finset.sum_const_nat fun _ _ => rfl
    _ ≤ Fintype.card σ * ppcptoDegreeStar d := by
          exact Nat.mul_le_mul_right (ppcptoDegreeStar d) (Finset.card_le_univ m.support)

/-- The powered-coordinate lift `Q*` of a polynomial `P`: the sum over the monomials of `P` of
their binary expansions `ppcptoPowerLiftMonomial`. -/
def ppcptoPowerLift [DecidableEq σ]
    (d : ℕ) (P : MvPolynomial σ K) :
    MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K :=
  ∑ m ∈ P.support,
    ppcptoPowerLiftMonomial (K := K) d m ((P).coeff (m))

/-- The powered-coordinate lift has total degree at most `|σ| · d*`. -/
theorem ppcptoPowerLift_totalDegree_le [Fintype σ] [DecidableEq σ]
    (d : ℕ) (P : MvPolynomial σ K) (hP : P.totalDegree ≤ d) :
    (ppcptoPowerLift (K := K) d P).totalDegree ≤
      Fintype.card σ * ppcptoDegreeStar d := by
  classical
  rw [ppcptoPowerLift]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  exact ppcptoPowerLiftMonomial_totalDegree_le (K := K) d m
    ((MvPolynomial.le_totalDegree hm).trans hP)
    ((P).coeff (m))

/-- Evaluation of the explicit powered-coordinate lift recovers the original polynomial. -/
theorem eval_ppcptoPowerLift [DecidableEq σ]
    (d : ℕ) (P : MvPolynomial σ K) (hP : P.totalDegree ≤ d) (x : σ → K) :
    MvPolynomial.eval (ppcptoPowerEmbedding (K := K) (ppcptoDegreeStar d) x)
        (ppcptoPowerLift (K := K) d P) =
      MvPolynomial.eval x P := by
  classical
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [ppcptoPowerLift]
  rw [MvPolynomial.eval_sum]
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact eval_ppcptoPowerLiftMonomial (K := K) d m
    ((MvPolynomial.le_totalDegree hm).trans hP)
    ((P).coeff (m)) x

/--
Proposition 5.1(3) of the paper: pulling back along the exact binary
power-coordinate map multiplies degree by at most `d`.
-/
theorem ppcptoPowerPullback_totalDegree_le [DecidableEq σ]
    (d : ℕ) (P : MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K) :
    (ppcptoPowerPullback (K := K) (ppcptoDegreeStar d) P).totalDegree ≤
      P.totalDegree * d := by
  exact ppcptoPowerPullback_totalDegree_le_of_exponent_le
    (K := K) (σ := σ) (dStar := ppcptoDegreeStar d) (D := d)
    (fun j => ppcptoPowerExponent_le_of_fin_degreeStar d j) P

/--
Proposition 5.1(2) of the paper: every polynomial of total degree at most `d` in the variables
`σ` factors through the binary powered-coordinate embedding as a polynomial `Q*` of total degree
at most `|σ| · d*`. The witness is `ppcptoPowerLift`.
-/
theorem exists_ppcptoPowerLift_of_totalDegree_le [Fintype σ] [DecidableEq σ]
    (d : ℕ) (P : MvPolynomial σ K) (hP : P.totalDegree ≤ d) :
    ∃ Pstar : MvPolynomial (σ × Fin (ppcptoDegreeStar d)) K,
      Pstar.totalDegree ≤ Fintype.card σ * ppcptoDegreeStar d ∧
        ∀ x : σ → K,
          MvPolynomial.eval x P =
            MvPolynomial.eval (ppcptoPowerEmbedding (K := K) (ppcptoDegreeStar d) x)
              Pstar := by
  refine ⟨ppcptoPowerLift (K := K) d P, ?_, ?_⟩
  · exact ppcptoPowerLift_totalDegree_le (K := K) d P hP
  · intro x
    exact (eval_ppcptoPowerLift (K := K) d P hP x).symm

end

end
end PCP.MRAlmostLinear
