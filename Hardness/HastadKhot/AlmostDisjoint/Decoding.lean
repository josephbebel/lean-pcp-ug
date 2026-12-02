import Hardness.HastadKhot.Iterated.Test

/-!
# The last step of Håstad–Khot §3.2.1, with a derived left table

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.1, the paragraph beginning "The rest of the proof now follows
along the same lines as end of the proof for the basic test".

The Fourier analysis of one term `Π_S` of the iterated test ends in the estimate

`T_S² ≤ E_{U,W}[∑_β B̂_β² Â'²_{π₂(β)} 2^{−|π(β)|}]`,

where `A'` is a table **derived** from `A_U` and from the functions the analysis fixed, and `B` is
the original long code `B_W`.  This differs from the corresponding estimate for the basic test of
§3.1, `E_{U,W}[∑_β B̂_β² |Â_{π₂β}| 2^{1−|π(β)|/2}]` (summand `betaTerm`), in exactly two ways:

* the weight attached to the left table is the *square* `Â'²_{π₂β}` rather than the absolute value
  `|Â_{π₂β}|`.  As the paper says, "the fact that we have replaced `Â_{π₂(β)}` by `Â'²_{π₂(β)}` is
  only to our advantage": the `θ`-truncation in the soundness proof of the basic test, whose
  purpose was to turn a linear weight into a quadratic one, becomes unnecessary;
* the geometric factor is `2^{−|π(β)|}` rather than `2^{1−|π(β)|/2}`; it is *smaller*
  (`sqBetaTerm_le_betaTerm`), so the `|β| ≥ S_δ` tail is discarded by exactly the same argument.

This file proves that last step once, as `exists_strategy_of_outerSqSum` and its `(|T_S|/2)^C`
corollary `exists_strategy_of_outerSqSum_pow`.  `Hardness.HastadKhot.AlmostDisjoint.Test` uses it,
and so can any test whose analysis ends in the same shape; what remains for such a test is the
Fourier chain itself.

## The foldedness of `A'`

`exists_strategy_of_outerSqSum` asks for `A'` to be folded over true, which the paper explicitly
declines to assume ("As `A'` is a derived table we cannot make sure that it is folded over true").
This does not weaken the result, for two reasons.

1. It is *true* for the `A'` of §3.2.1.  There `A'(f) = A(f) A⁽¹⁾(f)` with
   `A⁽¹⁾(f) = ∏_{(k,j,l) ∈ S, j,l ≠ k} Acc(k,j,l)` and
   `Acc(k,j,l) = B_l(h_{kjl}) B_l(g_l) A(f) (A(f'_j) ∧ B_l(g'_l))`.  Negating `f` pointwise negates
   `A(f)` (`A` is folded) *and* negates `h_{kjl}` pointwise — `h_{kjl}(y) = g_l(y) f(π y)
   (g'_l(y) ∧ f'_j(π y))` and the `∧` involves `f'_j`, not `f` — hence negates `B_l(h_{kjl})`.  The
   two sign flips cancel in every factor, so `A⁽¹⁾` is *even* and `A' = A · A⁽¹⁾` is odd, i.e.
   folded.
2. Nothing later is weakened by asking for it: foldedness of the left table is what
   `PCP.Hastad.decodedLabelDist` needs in order to be a probability distribution at all, which is
   the paper's "`P₂` might return any assignment and we assume that the verifier rejects".  Since
   the `A'` we hand it *is* folded, the padding the paper describes is not needed here.

The foldedness of `A'` is therefore established by the Fourier chain that produces `A'`,
`Hardness.HastadKhot.exists_derived_factors`.
-/

namespace Hardness.HastadKhot

open PCP Games
open scoped BigOperators

noncomputable section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-! ## The squared-weight sum -/

/-- One summand of the §3.2.1 estimate: `B̂_β² Â'²_{π₂(β)} 2^{−|π(β)|}`.

Compare `betaTerm`, the corresponding summand for the basic test: there the left factor is the
absolute value `|Â_{π₂β}|` and the geometric factor is `2^{1−|π(β)|/2}`. -/
def sqBetaTerm (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) : ℝ :=
  Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
    * Boolean.Cube.fhat (BoolCube.signEval (P.left x)) (PCP.Fourier.parityImage (G.proj x y) β) ^ 2
    * (1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card

omit [DecidableEq X] [DecidableEq Y] in
theorem sqBetaTerm_nonneg (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) : 0 ≤ sqBetaTerm G P x y β := by
  unfold sqBetaTerm; positivity

/-- `t ≤ 2√t` for `0 ≤ t ≤ 1`: the geometric factor `2^{−n}` of §3.2.1 is at most the geometric
factor `2^{1−n/2}` of the basic test. -/
theorem pow_half_le_two_mul_sqrt (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ 2 * Real.sqrt ((1 / 2 : ℝ) ^ n) := by
  set t : ℝ := (1 / 2 : ℝ) ^ n with ht
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsq : t ^ 2 ≤ t := by nlinarith
  have hle : t ≤ Real.sqrt t := by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hsq
  have h0 : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- **The §3.2.1 summand is dominated by the basic-test summand `betaTerm`.**  Both changes go the
right way: `Â² ≤ |Â|` because `|Â| ≤ 1` (Parseval), and `2^{−n} ≤ 2 · 2^{−n/2}`. -/
theorem sqBetaTerm_le_betaTerm (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (x : X) (y : Y) (β : Finset B) : sqBetaTerm G P x y β ≤ betaTerm G P x y β := by
  have hA1 := abs_fhat_signEval_le_one (P.left x) (PCP.Fourier.parityImage (G.proj x y) β)
  have hA0 : (0 : ℝ) ≤ |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
      (PCP.Fourier.parityImage (G.proj x y) β)| := abs_nonneg _
  have hAsq : Boolean.Cube.fhat (BoolCube.signEval (P.left x))
      (PCP.Fourier.parityImage (G.proj x y) β) ^ 2
      ≤ |Boolean.Cube.fhat (BoolCube.signEval (P.left x))
          (PCP.Fourier.parityImage (G.proj x y) β)| := by
    have hs := sq_abs (Boolean.Cube.fhat (BoolCube.signEval (P.left x))
      (PCP.Fourier.parityImage (G.proj x y) β))
    nlinarith
  have hgeom := pow_half_le_two_mul_sqrt (projImage (G.proj x y) β).card
  unfold sqBetaTerm betaTerm
  refine mul_le_mul (mul_le_mul_of_nonneg_left hAsq (sq_nonneg _)) hgeom (by positivity)
    (mul_nonneg (sq_nonneg _) hA0)

/-- The §3.2.1 estimate at one question pair. -/
def edgeSqSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (x : X) (y : Y) : ℝ :=
  ∑ β : Finset B, sqBetaTerm G P x y β

/-- **The §3.2.1 estimate**, `E_{U,W}[∑_β B̂_β² Â'²_{π₂(β)} 2^{−|π(β)|}]`. -/
def outerSqSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * edgeSqSum G P xy.1 xy.2

/-! ## The part with `|β| ≤ S`: no `θ`-truncation is needed

With a *quadratic* weight `Â'²`, the conversion step of the basic test's soundness proof — which
cost a factor `2S/θ` and forced the second truncation — becomes the single inequality
`2^{−|π(β)|} ≤ 1 ≤ S/|β|`. -/

omit [DecidableEq X] [DecidableEq Y] in
/-- **The summands with `|β| ≤ S`, one `β` at a time.**  For `|β| ≤ S`, the §3.2.1 summand is at
most `S` times the corresponding summand `oddTerm` of the basic test's decoding bound
`E_{U,W}[∑_{|β| odd} B̂_β² Â²_{π₂β} |β|⁻¹]`.  For even `|β|` both sides vanish, because a folded
`B_W` has no Fourier mass there (`folded_fhat_eq_zero_of_even`). -/
theorem sqBetaTerm_le_card_mul_oddTerm (G : ProjectionGame X Y A B)
    (P : PCP.Hastad.InnerProof G) (S : ℕ) (x : X) (y : Y)
    (hy : BoolCube.Folded (P.right y)) {β : Finset B} (hcard : β.card ≤ S) :
    sqBetaTerm G P x y β ≤ (S : ℝ) * oddTerm G P x y β := by
  classical
  by_cases hodd : Odd β.card
  · have hcardpos : 0 < β.card := by
      have h2 := Nat.odd_iff.mp hodd
      omega
    have hk : (0 : ℝ) < (β.card : ℝ) := by exact_mod_cast hcardpos
    have hkS : (β.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hcard
    have hoddT : oddTerm G P x y β
        = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            Boolean.Cube.fhat (BoolCube.signEval (P.left x))
              (PCP.Fourier.parityImage (G.proj x y) β) ^ 2 / (β.card : ℝ) := by
      unfold oddTerm; rw [ite_eq_left hodd]
    have hprod : (0 : ℝ) ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
        Boolean.Cube.fhat (BoolCube.signEval (P.left x))
          (PCP.Fourier.parityImage (G.proj x y) β) ^ 2 := by positivity
    have hgeo : (1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hstep1 : sqBetaTerm G P x y β
        ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            Boolean.Cube.fhat (BoolCube.signEval (P.left x))
              (PCP.Fourier.parityImage (G.proj x y) β) ^ 2 := by
      unfold sqBetaTerm
      calc Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            Boolean.Cube.fhat (BoolCube.signEval (P.left x))
              (PCP.Fourier.parityImage (G.proj x y) β) ^ 2
            * (1 / 2 : ℝ) ^ (projImage (G.proj x y) β).card
          ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              Boolean.Cube.fhat (BoolCube.signEval (P.left x))
                (PCP.Fourier.parityImage (G.proj x y) β) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hgeo hprod
        _ = _ := by ring
    have hstep2 : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
        Boolean.Cube.fhat (BoolCube.signEval (P.left x))
          (PCP.Fourier.parityImage (G.proj x y) β) ^ 2
        ≤ (S : ℝ) * oddTerm G P x y β := by
      rw [hoddT, mul_div_assoc']
      rw [le_div_iff₀ hk]
      nlinarith
    linarith
  · have hzero : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β = 0 :=
      folded_fhat_eq_zero_of_even hy (Nat.not_odd_iff_even.mp hodd)
    have hL : sqBetaTerm G P x y β = 0 := by unfold sqBetaTerm; rw [hzero]; ring
    have hR : oddTerm G P x y β = 0 := by unfold oddTerm; rw [ite_eq_right hodd]
    rw [hL, hR, mul_zero]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The truncation at one question pair.**  Splitting the `β` at `|β| = S` and applying
`sqBetaTerm_le_betaTerm` above the cut and `sqBetaTerm_le_card_mul_oddTerm` below it. -/
theorem edgeSqSum_le (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (S : ℕ)
    (x : X) (y : Y) (hy : BoolCube.Folded (P.right y)) :
    edgeSqSum G P x y
      ≤ bigBetaSum G P S x y
        + (S : ℝ) * PCP.Hastad.fixedEdgeDecodingOddLowerBound G P x y := by
  classical
  have hsplit : edgeSqSum G P x y
      = (∑ β ∈ Finset.univ.filter (fun β : Finset B => S ≤ β.card), sqBetaTerm G P x y β)
        + ∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card), sqBetaTerm G P x y β := by
    unfold edgeSqSum
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hbig : (∑ β ∈ Finset.univ.filter (fun β : Finset B => S ≤ β.card), sqBetaTerm G P x y β)
      ≤ bigBetaSum G P S x y := by
    unfold bigBetaSum bigBetas
    exact Finset.sum_le_sum fun β _ => sqBetaTerm_le_betaTerm G P x y β
  have hsmall : (∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
        sqBetaTerm G P x y β)
      ≤ (S : ℝ) * PCP.Hastad.fixedEdgeDecodingOddLowerBound G P x y := by
    have hstep : (∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
          sqBetaTerm G P x y β)
        ≤ ∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
            (S : ℝ) * oddTerm G P x y β := by
      refine Finset.sum_le_sum fun β hβ => ?_
      have hlt : ¬ S ≤ β.card := (Finset.mem_filter.mp hβ).2
      exact sqBetaTerm_le_card_mul_oddTerm G P S x y hy (le_of_lt (not_le.mp hlt))
    have hstep2 : (∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
          (S : ℝ) * oddTerm G P x y β)
        ≤ (S : ℝ) * ∑ β : Finset B, oddTerm G P x y β := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun β _ _ => oddTerm_nonneg G P x y β)
    calc _ ≤ _ := hstep
      _ ≤ (S : ℝ) * ∑ β : Finset B, oddTerm G P x y β := hstep2
      _ = _ := by rw [fixedEdgeDecodingOddLowerBound_eq_sum]
  rw [hsplit]
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- **The truncation, averaged over the question pair.** -/
theorem outerSqSum_le (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (S : ℕ)
    (hright : ∀ y : Y, BoolCube.Folded (P.right y)) :
    outerSqSum G P ≤ outerBigBetaSum G P S + (S : ℝ) * outerDecodedSum G P := by
  unfold outerSqSum outerBigBetaSum outerDecodedSum
  calc (∑ xy : X × Y, (G.q.p xy : ℝ) * edgeSqSum G P xy.1 xy.2)
      ≤ ∑ xy : X × Y, (G.q.p xy : ℝ) * (bigBetaSum G P S xy.1 xy.2
          + (S : ℝ) * PCP.Hastad.fixedEdgeDecodingOddLowerBound G P xy.1 xy.2) := by
        refine Finset.sum_le_sum fun xy _ => ?_
        exact mul_le_mul_of_nonneg_left (edgeSqSum_le G P S xy.1 xy.2 (hright xy.2))
          (q_nonneg G xy)
    _ = (∑ xy : X × Y, (G.q.p xy : ℝ) * bigBetaSum G P S xy.1 xy.2)
          + (S : ℝ) * ∑ xy : X × Y, (G.q.p xy : ℝ) *
              PCP.Hastad.fixedEdgeDecodingOddLowerBound G P xy.1 xy.2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun xy _ => by ring

/-! ## The strategy for `2PP(u)` -/

/-- The arithmetic of the last step: from `η ≤ K + S·D` and `K ≤ η/2` we get `η/(2S) ≤ D`. -/
theorem sq_decoded_lower_bound_arith {η K D Sr : ℝ} (hS : 0 < Sr)
    (h1 : η ≤ K + Sr * D) (h2 : K ≤ η / 2) : η / (2 * Sr) ≤ D := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The last step of Håstad–Khot §3.2.1.**

If the Fourier chain of an iterated test ends in `η ≤ E_{U,W}[∑_β B̂_β² Â'²_{π₂β} 2^{−|π(β)|}]` for
a folded derived left table `A'` and the original (folded, `φ_W`-conditioned) right tables, then
there is a strategy for `2PP(u)` of value at least `η/(2 S_η)`.

The proof is the last step of the basic test's soundness proof with the `θ`-truncation deleted:
the `|β| ≥ S_η` part is discarded by `twoPP_outerBigBetaSum_le` (Håstad's Lemma 6.9 and the Markov
step — this is where the conditioning hypothesis is used, and it cannot be dropped, see
`repair_refutes_unconditioned_outerBigBetaSum_le`), and what survives is at most `S_η` times the
decoding bound `outerDecodedSum`, which `outerDecodedSum_le_value` converts into a strategy. -/
theorem exists_strategy_of_outerSqSum {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (hcond : ∀ y, Conditioned (P.right y) (satAnswers φ y))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hsum : η ≤ outerSqSum (twoPP φ u) P) :
    ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
        (Fin u → Fin 3 → Bool),
      η / (2 * (hkTrunc η : ℝ)) ≤ (twoPP φ u).winProb σ := by
  classical
  have hSr : (0 : ℝ) < ((hkTrunc η : ℕ) : ℝ) := by exact_mod_cast hkTrunc_pos η
  have h1 : η ≤ outerBigBetaSum (twoPP φ u) P (hkTrunc η)
      + ((hkTrunc η : ℕ) : ℝ) * outerDecodedSum (twoPP φ u) P :=
    le_trans hsum (outerSqSum_le (twoPP φ u) P (hkTrunc η) hright)
  have h2 : outerBigBetaSum (twoPP φ u) P (hkTrunc η) ≤ η / 2 :=
    twoPP_outerBigBetaSum_le φ u P hcond hη0 hη1
  have hD : η / (2 * ((hkTrunc η : ℕ) : ℝ)) ≤ outerDecodedSum (twoPP φ u) P :=
    sq_decoded_lower_bound_arith hSr h1 h2
  obtain ⟨σ, hσ⟩ := exists_strategy_outerDecodedSum_le (twoPP φ u) P hleft hright
  exact ⟨σ, le_trans hD hσ⟩

/-! ### `η/(2 S_η)` is `(√η)^{O(1)}`

The Fourier chain produces `η = T_S²`, so the natural variable is `s = |T_S|`. -/

/-- `η/(2 S_η) ≥ η^71/(4·80^35)` for `0 < η ≤ 1`, where `S_η = hkTrunc η ≤ 2·(80/η²)^35`. -/
theorem hkTrunc_bound_pow {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    η ^ 71 / (4 * 80 ^ 35) ≤ η / (2 * (hkTrunc η : ℝ)) := by
  have hSpos : (0 : ℝ) < ((hkTrunc η : ℕ) : ℝ) := by exact_mod_cast hkTrunc_pos η
  have hS := hkTrunc_le hη0 hη1
  have hMbase : (1 : ℝ) ≤ 80 / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hM1 : (1 : ℝ) ≤ (80 / η ^ 2) ^ 35 := one_le_pow₀ hMbase
  have hstep1 : η / (2 * (2 * (80 / η ^ 2) ^ 35)) ≤ η / (2 * ((hkTrunc η : ℕ) : ℝ)) := by
    apply div_le_div_of_nonneg_left (le_of_lt hη0) (by positivity)
    linarith
  have hstep2 : η / (2 * (2 * (80 / η ^ 2) ^ 35)) = η ^ 71 / (4 * 80 ^ 35) := by
    rw [div_pow]
    field_simp
    ring
  rw [hstep2] at hstep1
  exact hstep1

set_option maxHeartbeats 800000 in
/-- **`η/(2 S_η)` with `η = s²` is `(s/2)^{O(1)}`**, with the absolute exponent `C = 247`.

By `hkTrunc_bound_pow`, `s²/(2·hkTrunc (s²)) ≥ s^142/(4·80^35) ≥ s^142/2^247 ≥ (s/2)^247`, the
last step because `s ≤ 1` and `247 ≥ 142`. -/
theorem exists_absolute_exponent_sq :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      (s / 2) ^ C ≤ s ^ 2 / (2 * (hkTrunc (s ^ 2) : ℝ)) := by
  refine ⟨247, by norm_num, ?_⟩
  intro s hs0 hs1
  have hη0 : (0 : ℝ) < s ^ 2 := by positivity
  have hη1 : s ^ 2 ≤ 1 := by nlinarith
  have hmain := hkTrunc_bound_pow hη0 hη1
  have hrw : (s ^ 2) ^ 71 = s ^ 142 := by rw [← pow_mul]
  rw [hrw] at hmain
  have hstep3 : (s / 2) ^ 247 ≤ s ^ 142 / (4 * 80 ^ 35) := by
    have hpow : s ^ 247 ≤ s ^ 142 :=
      pow_le_pow_of_le_one (le_of_lt hs0) hs1 (by norm_num)
    have hden : (4 : ℝ) * 80 ^ 35 ≤ 2 ^ 247 := by norm_num
    have hnum : (0 : ℝ) ≤ s ^ 142 := by positivity
    calc (s / 2) ^ 247 = s ^ 247 / 2 ^ 247 := by rw [div_pow]
      _ ≤ s ^ 142 / 2 ^ 247 := by
          apply div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ s ^ 142 / (4 * 80 ^ 35) := by
          apply div_le_div_of_nonneg_left hnum (by positivity) hden
  linarith

/-- **The last step of §3.2.1, in the paper's `|T_S|^{O(1)}` form.**

There is an absolute exponent `C` — quantified before the variable type, the formula, the number of
repetitions, the tables and `s` — such that a Fourier chain ending in
`s² ≤ E_{U,W}[∑_β B̂_β² Â'²_{π₂β} 2^{−|π(β)|}]` yields a strategy for `2PP(u)` of value at least
`(s/2)^C`.

As everywhere in this module the bound is `(s/2)^C` rather than `s^C`: at `s = 1` the latter would
demand a strategy winning with probability `1`, which the argument does not give. -/
theorem exists_strategy_of_outerSqSum_pow :
    ∃ C : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u : ℕ) (P : PCP.Hastad.InnerProof (twoPP φ u)),
      (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
      (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ^ 2 ≤ outerSqSum (twoPP φ u) P →
        ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
            (Fin u → Fin 3 → Bool),
          (s / 2) ^ C ≤ (twoPP φ u).winProb σ := by
  obtain ⟨C, hC0, hC⟩ := exists_absolute_exponent_sq
  refine ⟨C, ?_⟩
  intro Var hFin hDec φ hNZ u P hleft hright hcond s hs0 hs1 hsum
  rcases eq_or_lt_of_le hs0 with hs | hs
  · -- `s = 0`: any strategy will do, since `(0/2)^C = 0 ≤ winProb`.
    obtain ⟨σ, hσ⟩ := exists_strategy_outerDecodedSum_le (twoPP φ u) P hleft hright
    refine ⟨σ, ?_⟩
    have hz : (s / 2) ^ C = 0 := by
      rw [← hs, zero_div, zero_pow hC0.ne']
    have hnn : (0 : ℝ) ≤ outerDecodedSum (twoPP φ u) P := by
      unfold outerDecodedSum
      refine Finset.sum_nonneg fun xy _ => mul_nonneg (q_nonneg _ xy) ?_
      rw [fixedEdgeDecodingOddLowerBound_eq_sum]
      exact Finset.sum_nonneg fun β _ => oddTerm_nonneg _ _ _ _ β
    rw [hz]
    linarith
  · have hη0 : (0 : ℝ) < s ^ 2 := by positivity
    have hη1 : s ^ 2 ≤ 1 := by nlinarith
    obtain ⟨σ, hσ⟩ := exists_strategy_of_outerSqSum φ u P hleft hright hcond hη0 hη1 hsum
    exact ⟨σ, le_trans (hC s hs hs1) hσ⟩

end

end Hardness.HastadKhot
