import PCP.HarshaSudan.PlanePointTest
import PCP.HarshaSudan.MIPClass
import Codes.ReedMuller.LowDegreeAgreement
import PCP.MRAlmostLinear.Curve.RandomAnchor
import PCP.MRAlmostLinear.Reader.SoundnessGeneral
import PCP.Composition.Soundness

/-!
# Arora–Sudan Lemma 31: analytic steps and parameter schedule

`PCP.HarshaSudan.lemma5_cs` is the corrected form of Lemma 5 of Harsha–Sudan, *Small PCPs with low
query complexity* (ECCC TR00-061), cited there as "an off-the-shelf product due to [3]".
Reference [3] is Arora–Sudan, *Improved low-degree testing and its applications*, where the cited
statement is Lemma 31:

> `MIP[p, r, a, e] ⊂ MIP[p+3, r + O(m log |F|), O((poly log a) d log |F|), e^{1/(2p+2)}]`
>
> where `d, m` are any positive integers and `F` any finite field with
> `|F| ≥ poly(m, d, log a, 1/e)` and `(d/m)^m ≥ a^{O(1)}`.

Harsha–Sudan's transcription drops both side conditions (it fixes `d, m, F` implicitly). Because
of the `1/e` inside `|F|`, the randomness overhead `O(m log|F|)` depends on `e`, so Lemma 5's
constants `c₁, c₂, c₃` must be allowed to depend on the soundness and on the exponent of the input
decision-circuit size; `PCP.HarshaSudan.lemma5_cs` is quantified that way.

This file proves the closed-form analytic steps of the proof of Lemma 31 (Arora–Sudan Appendix B):
the closing sum of §B.2 (`aroraSudan_case_sum`), the curve-averaging step of §B.1
(`avg_curve_le`, `avg_interpolatingCurve_le`, `avg_conditionedCurve_eq`), the conditional
acceptance `ρ_x` (`ldtRho`, `avg_ldtRho_eq`), the parameter schedule (`exists_lemma31_schedule`),
and the plane–point list-decoder certificate (`Certificate.planePointCertificate`).

## The proof of Lemma 31 and where each ingredient is

* Proposition 4 (at most `2/δ` polynomials of agreement `≥ δ`):
  `PCP.HarshaSudan.heavyList_card_le`, from `Codes.reedMuller_listDecoding_card_le_two_div`.
* Theorem 17 (off-list acceptance `≤ γ` for a `≤ 4/γ`-element list), in plane form:
  `PCP.HarshaSudan.exists_planePointLowDegreeTest`, whose conclusion is
  `IsHeavyList f d (δ/2) L → eventProb (outsideListAccepts f fp L) ≤ δ`.
* The two above, as the `pointCert` argument of §B.1: `Certificate.planePointCertificate`.
* The curve-averaging step `E_C[Y_C] ≤ 2δ + k/q` of §B.1: `avg_curve_le`,
  `avg_interpolatingCurve_le`, `aroraSudan_curveAverage_le` (the plane–point instance), and
  `avg_conditionedCurve_eq` (the conditioned sampler, which pays no `k/q`).
* The `(m, d, F)` schedule turning Lemma 31's `O(m log|F|)` / `O((poly log a) d log|F|)` into
  Lemma 5's `c₁ log a` / `c₂ (log a)^{c₃}`: `exists_lemma31_schedule`.
* `ρ_x`, and `E_x[ρ_x]` as the left-hand side of Harsha–Sudan Theorem 11: `ldtRho`,
  `avg_ldtRho_eq`.
* The curve reconstruction of §B.1 and Lemma 40: `exists_aroraSudan_reconstruction`
  (module `PCP.HarshaSudan.AroraSudan.B1`), giving the heavy lists of the soundness analysis of
  §B.2 and Theorem 17's off-list bound in the form `composedAcceptanceProb_le` takes. Its two
  probabilistic inputs, the point certificate and the curve average, are in this file; the curve
  machinery is in `PCP.MRAlmostLinear` (generalized over the sample space by
  `curveReaderSoundness_prob_le_of_proj`).
* `V₂`, the circuit verifier of Arora–Safra [6, Thm 3.5]: module
  `PCP.HarshaSudan.AroraSafra.CircuitVerifier`, with a nondegenerate circuit instance and the
  Tseitin arithmetization in `PCP.HarshaSudan.AroraSafra.Arithmetization`.
* The composition and five-case analysis of §B.2: module `PCP.HarshaSudan.AroraSudan.B2`, with the
  statement for all input lengths in `PCP.HarshaSudan.AroraSudan.Lemma5CS`.

**Theorem 17 in plane form.** The proof of Lemma 31 uses Theorem 17 only through its conclusion
("the test rarely accepts at a point off the heavy list"), never through the line-vs-point
geometry. `PCP.HarshaSudan.exists_planePointLowDegreeTest` (Harsha–Sudan Theorem 11) has that
form for the plane–point test, so running §B.1 and §B.2 against it proves `lemma5_cs` from the
same low-degree test that `PCP.HarshaSudan.lemma4` uses. Arora–Sudan's own line–point Theorem 1
(§3.1 bivariate via Hilbert irreducibility, §3.2 trivariate, §3.3 bootstrapping, plus Appendix A)
is not needed and is not formalized.

**The curve machinery.** `PCP.MRAlmostLinear` (Moshkovitz–Raz, "aggregation through curves", a
technique they credit to Arora et al.) has the shape of §B.1:

* `ppcptoInterpolatingCurve` and `ppcptoInterpolatingCurve_eval_node`: the degree-`k` curve
  through `z₁, …, z_k` of Arora–Sudan's equations (38)/(39);
* `ppcptoCurveRestriction_totalDegree_le_bound`: a degree-`d` polynomial restricts to a
  degree-`kd` univariate polynomial on a degree-`k` curve;
* `badCurveScalar_prob_le_card_mul_degree_div_card_sub_card`: the `kd/(|F| − k)` term;
* `curveReaderUnexplainedAccept_imp_curveOutside_or_pointOutside_or_badCurveScalar`: Lemma 40's
  three-way case split;
* `curveReaderSoundness_prob_le`: Lemma 40 itself.

**The verifier `V₂`.** Arora–Sudan do not prove it; in §B.2 they recapitulate the properties of
the verifier of Arora–Safra [6, Proof of Theorem 3.5]. Lemma 31 needs only the soundness clause
for low-degree oracles ("if `f_{p+1}` is a polynomial of total degree at most `d` and
`f_i(x) = f_{p+1}(ρ_i(x))`"), so `V₂` needs no low-degree test, no `0.01`-closeness and no
self-correction, only Arora–Safra's algebraic representation of 3SAT (§4.2.1) and a test that
`g_A` vanishes on the cube. The polynomial extension of an assignment over a grid (Arora–Safra's
Theorem 4.1.5 and Definition 4.1.7) is `PCP.lowDegreeExtensionOfAssignment` and its `eval_…` and
`totalDegree_…_le` lemmas (module `PCP.Polynomial.Arithmetization`). Arora–Safra test the
vanishing with a zero-tester family (their Lemma 4.2.1.2, of constant error `1/8`) and the
sum-check protocol (their Procedure 1); `V₂` here instead checks the two polynomial identities of
Arora–Safra's Corollary 2.10 at a random point (module
`PCP.HarshaSudan.AroraSafra.CircuitVerifier`).

## The circuit-size clause

Step 1 of the proof of Lemma 31 generates "questions `q₁, …, q_p` and circuit `𝒞` of size
`c = a^{O(1)}` according to the verifier `V₁`", and the promised answer size
`O((poly log a) d log |F|)` reaches `poly log a` only through `log |𝒞| = O(log a)`, via `V₂`'s
query count `a₂ = poly(m, d, log |𝒞|)` and the curve degree `k = a₂ + p`. With no bound on `|𝒞|`,
the decision predicate of a `p`-prover verifier on `p·a` bits may need a circuit of size
`2^{Θ(p·a)}`, and the conclusion degrades from `poly log a` to `poly a`.

Harsha–Sudan's Definition 3 states the clause unsatisfiably, as "a circuit `C` of size at most
`a(n)`" over `p·a(n)` input bits (`ERRATA.md` E164), and `PCP.HarshaSudan.MIPMembership` omits it
(see the module docstring of `PCP.HarshaSudan.MIPClass`). Arora–Sudan's own Definition 5, in the
paper Harsha–Sudan cite, states it as

> Furthermore, the circuit size of the verifier is **polynomial in `a(n)`**.

That reading is `PCP.HarshaSudan.MIPMembershipCS` (module `PCP.HarshaSudan.CircuitSize`), the
class `lemma5_cs` takes and produces.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

/-! ## The closing parameter computation of Lemma 31

The final arithmetic of the soundness analysis in §B.2. -/

/-- `ρ = e^{1/(2p+2)}` is the exponent that makes `e·(2/ρ²)^p` collapse to `2^p · ρ²`.

This is the identity behind Arora–Sudan's choice ("We pick
`ρ = e^{1/(2p+2)}`"): it is exactly the value at which the `p`-fold decoding loss
`(2/ρ²)^p` applied to the input soundness `e` returns to the scale of `ρ` itself. -/
theorem aroraSudan_rho_pow (p : ℕ) (e : ℝ) (he : 0 < e) :
    (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ (2 * p + 2) = e := by
  have hne : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  rw [← Real.rpow_natCast (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) (2 * p + 2),
    ← Real.rpow_mul he.le]
  have hcast : ((2 * p + 2 : ℕ) : ℝ) = 2 * (p : ℝ) + 2 := by push_cast; ring
  rw [hcast, one_div, inv_mul_cancel₀ hne, Real.rpow_one]

/-- The `p`-fold decoding loss at `ρ = e^{1/(2p+2)}`: `e · (2/ρ²)^p = 2^p · ρ²`. -/
theorem aroraSudan_decoding_loss (p : ℕ) (e : ℝ) (he : 0 < e) :
    e * (2 / (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) ^ p =
      2 ^ p * (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2 := by
  set ρ : ℝ := e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) with hρdef
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos he _
  have hepow : ρ ^ (2 * p + 2) = e := aroraSudan_rho_pow p e he
  have hsplit : ρ ^ (2 * p + 2) = ρ ^ (2 * p) * ρ ^ 2 := pow_add ρ (2 * p) 2
  have hne : (ρ ^ (2 * p) : ℝ) ≠ 0 := by positivity
  have hdiv : (2 / ρ ^ 2) ^ p = 2 ^ p / ρ ^ (2 * p) := by
    rw [div_pow, ← pow_mul]
  rw [hdiv, ← hepow, hsplit]
  field_simp

/-- **The closing bound of Lemma 31**, with the paper's dropped factor restored.

Arora–Sudan sum the five cases of §B.2 to
`ρ + (4/ρ)(kd/(q−k) + ρ² + e₂ + e(2/ρ²)^p)` and then write that this "simplifies to
`13ρ + e(2/ρ²)^p`" — dropping the `4/ρ` in front of the last summand.  Keeping it gives
`13ρ + 4·2^p·ρ` instead, by `aroraSudan_decoding_loss`; the conclusion `O(e^{1/(2p+2)})` is
unaffected, since `p` is a constant of the lemma, but the constant is `13 + 4·2^p`, not `13`.
See `ERRATA.md` E213.

Hypotheses are the paper's own: `q − k ≥ kd/ρ²` (its "`q ≥ kd/ρ² + k`") and `e₂ ≤ ρ²` (its
"`e₂ ≤ ρ`", which the parenthetical "`q > poly(m,d,log|C|)/ρ²`" shows is meant as `ρ²`). -/
theorem aroraSudan_case_sum (p : ℕ) (e kd qk e₂ : ℝ) (he : 0 < e)
    (hcurve : kd / qk ≤ (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2)
    (hinner : e₂ ≤ (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) :
    e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) +
        (4 / e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) *
          (kd / qk + (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2 + e₂ +
            e * (2 / (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) ^ p) ≤
      (13 + 4 * 2 ^ p) * e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) := by
  set ρ : ℝ := e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) with hρdef
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos he _
  have hloss : e * (2 / ρ ^ 2) ^ p = 2 ^ p * ρ ^ 2 := aroraSudan_decoding_loss p e he
  rw [hloss]
  have hbracket : kd / qk + ρ ^ 2 + e₂ + 2 ^ p * ρ ^ 2 ≤ (3 + 2 ^ p) * ρ ^ 2 := by
    nlinarith [hcurve, hinner]
  have hscale : 0 < 4 / ρ := by positivity
  calc
    ρ + (4 / ρ) * (kd / qk + ρ ^ 2 + e₂ + 2 ^ p * ρ ^ 2)
        ≤ ρ + (4 / ρ) * ((3 + 2 ^ p) * ρ ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hbracket hscale.le]
    _ = (13 + 4 * 2 ^ p) * ρ := by field_simp; ring

/-! ## The curve-averaging step (§B.1)

Arora–Sudan observe that by choosing the `(k+1)`-st point of the interpolating curve uniformly in
`F^m`, "the last `|F| − k` points on the curve are randomly (though not independently)
distributed in `F^m`", and then conclude, by linearity of expectations, `E_C[Y_C] ≤ 2δ + k/q`.

This is the one probabilistic step of §B.1, and it is proved here in the abstract form the
argument uses.  Only the *marginal* uniformity of each single non-forced point is needed — the
points on a curve are far from independent, exactly as the paper is careful to say. -/

section CurveAverage

open Probability

variable {Ω T X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T] [DecidableEq T]

/-- An average of values bounded by `1` is bounded by `1`. -/
private theorem avg_le_one {f : Ω → ℝ} (hf : ∀ x, f x ≤ 1) : avg f ≤ 1 := by
  classical
  unfold avg
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  calc
    ∑ x : Ω, f x ≤ ∑ _x : Ω, (1 : ℝ) := Finset.sum_le_sum fun x _ => hf x
    _ = (Fintype.card Ω : ℝ) := by simp [Finset.card_univ]

omit [Nonempty Ω] [Nonempty T] [DecidableEq T] in
/-- Averages over a product commute: both sides are the double sum over `|Ω| · |T|`. -/
private theorem avg_avg_comm (g : Ω → T → ℝ) :
    avg (fun ω => avg (fun t => g ω t)) = avg (fun t => avg (fun ω => g ω t)) := by
  classical
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  rw [div_div, div_div, mul_comm]

/-- **The curve-averaging step.**  If `ρ` takes values in `[0,1]` and every *non-forced*
parameter of a random curve lands uniformly in the ambient space, then the curve-average of `ρ`
exceeds its ambient average by at most the forced fraction `|nodes| / |T|`.

With `ρ_x` the low-degree test's success probability off the heavy list (so `E_x[ρ_x] ≤ 2δ` by
`exists_planePointLowDegreeTest`), `T` the curve parameter, and `nodes` the `k` forced points
`z₁, …, z_k`, this is exactly `E_C[Y_C] ≤ 2δ + k/q`. -/
theorem avg_curve_le (nodes : Finset T) (Cv : Ω → T → X) (ρ : X → ℝ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1)
    (ambient : ℝ) (hambient0 : 0 ≤ ambient)
    (hfree : ∀ t ∉ nodes, avg (fun ω => ρ (Cv ω t)) = ambient) :
    avg (fun ω => avg (fun t => ρ (Cv ω t))) ≤
      ambient + (nodes.card : ℝ) / (Fintype.card T : ℝ) := by
  classical
  set g : T → ℝ := fun t => avg (fun ω => ρ (Cv ω t)) with hg
  have hg1 : ∀ t, g t ≤ 1 := fun t => avg_le_one fun ω => hρ1 _
  have hg0 : ∀ t, 0 ≤ g t := fun t => avg_nonneg fun ω => hρ0 _
  have hcardT : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg_avg_comm (fun ω t => ρ (Cv ω t))]
  show avg g ≤ _
  -- split the parameter space into the forced nodes and the free ones
  have hsplit : ∑ t : T, g t = ∑ t ∈ nodes, g t + ∑ t ∈ nodesᶜ, g t :=
    (Finset.sum_add_sum_compl nodes g).symm
  have hforced : ∑ t ∈ nodes, g t ≤ (nodes.card : ℝ) := by
    calc
      ∑ t ∈ nodes, g t ≤ ∑ _t ∈ nodes, (1 : ℝ) := Finset.sum_le_sum fun t _ => hg1 t
      _ = (nodes.card : ℝ) := by simp
  have hfreeSum : ∑ t ∈ nodesᶜ, g t = (nodesᶜ.card : ℝ) * ambient := by
    rw [Finset.sum_congr rfl (fun t ht => hfree t (Finset.mem_compl.mp ht))]
    simp [mul_comm]
  have hcompl : (nodesᶜ.card : ℝ) ≤ (Fintype.card T : ℝ) := by
    exact_mod_cast Finset.card_le_univ nodesᶜ
  have hsum : ∑ t : T, g t ≤ (nodes.card : ℝ) + (Fintype.card T : ℝ) * ambient := by
    rw [hsplit, hfreeSum]
    have := mul_le_mul_of_nonneg_right hcompl hambient0
    linarith
  unfold avg
  rw [div_le_iff₀ hcardT]
  have : (ambient + (nodes.card : ℝ) / (Fintype.card T : ℝ)) * (Fintype.card T : ℝ) =
      (Fintype.card T : ℝ) * ambient + (nodes.card : ℝ) := by
    field_simp
  rw [this]
  linarith

/-! ### The interpolating curve of §B.1

`avg_curve_le` is stated for an abstract curve family.  Instantiated at the *interpolating* curve
through the forced points with a uniform anchor, its uniformity hypothesis is exactly Proposition
4.1 of Moshkovitz–Raz, proved as
`PCP.MRAlmostLinear.PpcptoRandomCurve.randomAnchorCurve_eventProb_eq_indexed` — except that the
latter is stated for events, while `avg_curve_le` needs it for a real-valued statistic (the
low-degree test's conditional success probability `ρ_x`).  `avg_randomAnchorCurve_eq` supplies the
real-valued form, by the same affine-bijection argument. -/

/-- `Probability.avg` is invariant under reindexing by an equivalence of finite sample spaces. -/
theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  classical
  unfold avg
  congr 1
  · exact Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)
  · exact_mod_cast Fintype.card_congr e

/-- **Real-valued random-anchor uniformity.**  A uniform anchor point makes the interpolating
curve's value at any non-forced parameter uniform in the ambient space, so *every* statistic of
that value has its ambient average — not just every event probability, which is what
`PCP.MRAlmostLinear.PpcptoRandomCurve.randomAnchorCurve_eventProb_eq_indexed` gives.

This is the form `avg_curve_le` uses, since Arora–Sudan's `ρ_x` is a probability rather than
an indicator. -/
theorem avg_randomAnchorCurve_eq {K σ ι : Type*} [Field K] [Fintype K]
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → K) (anchor : ι) (hanchor : anchor ∈ nodes)
    (hcoord : Set.InjOn coord nodes) {t : K}
    (ht : ∀ i : ι, i ∈ nodes → i ≠ anchor → t ≠ coord i)
    (fixedPoint : ι → σ → K) (ρ : (σ → K) → ℝ) :
    avg (fun anchorPoint : σ → K =>
        ρ (PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord
          (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t)) = avg ρ := by
  classical
  set c : K := Polynomial.eval t (Lagrange.basis nodes coord anchor) with hcdef
  set offset : σ → K := fun s =>
    ∑ u ∈ nodes.erase anchor,
      fixedPoint u s * Polynomial.eval t (Lagrange.basis nodes coord u) with hoffdef
  have hc : c ≠ 0 :=
    PCP.MRAlmostLinear.PpcptoRandomCurve.eval_lagrange_basis_ne_zero_of_notMem_erase
      nodes coord hcoord hanchor ht
  have hcurve : ∀ anchorPoint : σ → K,
      PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord
          (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t =
        c • anchorPoint + offset := by
    intro anchorPoint
    rw [PCP.MRAlmostLinear.PpcptoRandomCurve.ppcptoAnchorCurve_eq_smul_add_indexed
      nodes coord anchor hanchor]
    rfl
  calc
    avg (fun anchorPoint : σ → K =>
        ρ (PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord
          (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t))
        = avg (fun anchorPoint : σ → K => ρ (c • anchorPoint + offset)) := by
          exact avg_eq_of_const fun anchorPoint => by rw [hcurve anchorPoint]
    _ = avg ρ := avg_equiv (DHK.HadLintest.smulAddEquiv c hc offset) ρ

/-- **`E_C[Y_C] ≤ 2δ + k/q`** (§B.1), on the interpolating curve.

`nodes` are the forced interpolation nodes `z₁, …, z_k` together with the anchor; a uniform
anchor point randomizes the curve, and every scalar outside the *non-anchor* nodes' coordinates
sees a uniform ambient point.  So the curve-average of a `[0,1]`-valued statistic exceeds its
ambient average by at most the forced fraction: the number of non-anchor node coordinates
over `|K|`, which is `k/q`.

Applied with `ρ_x` the low-degree test's conditional success probability at `x` off the heavy
list, `avg ρ` is bounded by `PCP.HarshaSudan.exists_planePointLowDegreeTest` (through
`Certificate.planePointCertificate`) and the conclusion is exactly Arora–Sudan's display. -/
theorem avg_interpolatingCurve_le {K σ ι : Type*} [Field K] [Fintype K] [Nonempty K]
    [DecidableEq K] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Nonempty (σ → K)]
    (nodes : Finset ι) (coord : ι → K) (anchor : ι) (hanchor : anchor ∈ nodes)
    (hcoord : Set.InjOn coord nodes)
    (fixedPoint : ι → σ → K) (ρ : (σ → K) → ℝ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) :
    avg (fun anchorPoint : σ → K =>
        avg (fun t : K =>
          ρ (PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord
            (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t))) ≤
      avg ρ + (((nodes.erase anchor).image coord).card : ℝ) / (Fintype.card K : ℝ) := by
  classical
  refine avg_curve_le (Ω := σ → K) (T := K) (X := σ → K)
    (((nodes.erase anchor).image coord)) _ ρ hρ0 hρ1 (avg ρ)
    (avg_nonneg hρ0) ?_
  intro t ht
  refine avg_randomAnchorCurve_eq nodes coord anchor hanchor hcoord ?_ fixedPoint ρ
  intro i hi hne hti
  exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩, hti.symm⟩)

/-! ### The conditioned sampler pays no `k/q`

Arora–Sudan sample the curve parameter uniformly from all of `F` and therefore pay the `k/q` term
of `avg_interpolatingCurve_le`: the `k` forced parameters can behave arbitrarily.  Moshkovitz–Raz's
curve reader instead *conditions* the parameter away from the forced nodes
(`PCP.MRAlmostLinear.PpcptoCurveBadScalars.NonForcedScalar`), and then every sampled parameter sees
a uniform ambient point, so the forced term disappears entirely.

`avg_conditionedCurve_eq` states that. It is the form used with the curve reader, since
`curveReaderSoundness_prob_le_of_proj` samples from `ScalarSample forbidden`;
`avg_interpolatingCurve_le` is the paper's unconditioned display. -/

/-- The average of a constant is that constant. -/
theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  classical
  unfold avg
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The conditioned curve sampler is exactly ambient-uniform.**  If the sampled parameter is
conditioned away from every non-anchor node coordinate, then a uniform anchor makes the curve
point uniform at *every* sampled parameter, so the curve-average of any statistic equals its
ambient average — with no forced-fraction loss. -/
theorem avg_conditionedCurve_eq {K σ ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → K) (anchor : ι) (hanchor : anchor ∈ nodes)
    (hcoord : Set.InjOn coord nodes) (fixedPoint : ι → σ → K) (ρ : (σ → K) → ℝ)
    (forbidden : Finset K)
    (hforb : ∀ i : ι, i ∈ nodes → i ≠ anchor → coord i ∈ forbidden)
    [Nonempty (PCP.MRAlmostLinear.PpcptoCurveBadScalars.NonForcedScalar (K := K) forbidden)] :
    avg (fun x : PCP.MRAlmostLinear.PpcptoCurveBadScalars.NonForcedScalar (K := K) forbidden =>
        avg (fun anchorPoint : σ → K =>
          ρ (PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord
            (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) (x.1 0)))) =
      avg ρ := by
  classical
  have hpt : ∀ x : PCP.MRAlmostLinear.PpcptoCurveBadScalars.NonForcedScalar (K := K) forbidden,
      avg (fun anchorPoint : σ → K =>
        ρ (PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord
          (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) (x.1 0))) = avg ρ := by
    intro x
    refine avg_randomAnchorCurve_eq nodes coord anchor hanchor hcoord ?_ fixedPoint ρ
    intro i hi hne hti
    exact x.2 (hti ▸ hforb i hi hne)
  rw [avg_eq_of_const hpt]
  exact avg_const (avg ρ)

end CurveAverage

/-! ## Arora–Sudan's `ρ_x`, and Lemma 40's curve bound

Arora–Sudan set `ρ_x` to the low-degree test's success probability *at the point `x`*,
conditioned on `x` being off the heavy list, and then apply Theorem 17 to get `E_x[ρ_x] ≤ 2δ`.
`ldtRho` is that conditional in the plane–point model used here, and `avg_ldtRho_eq` identifies its
ambient average with the left-hand side of Harsha–Sudan Theorem 11, so Theorem 11 bounds it.

The reparameterisation is `PCP.HarshaSudan.shearEquiv`: a plane is equivalently "the point it takes
at parameter `t`, together with its two direction vectors", so conditioning on the point is just
reading the sampler in those coordinates. -/

section Rho

open Probability Probability Probability

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

/-- **Arora–Sudan's `ρ_x`**: the probability that the plane–point test
accepts at the fixed point `x` while `f (x)` agrees with no polynomial of the heavy list.  The
plane is sampled as "direction pair, plus the parameter `t` at which it passes through `x`". -/
def ldtRho (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) (x : Fin m → F) : ℝ :=
  eventProb (fun q : ((Fin m → F) × (Fin m → F)) × (Fin 2 → F) =>
    outsideListAccepts f fp L ((shearEquiv q.2).symm (x, q.1), q.2))

omit [DecidableEq F] in
theorem ldtRho_nonneg (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) (x : Fin m → F) : 0 ≤ ldtRho f fp L x :=
  eventProb_nonneg _

omit [DecidableEq F] in
theorem ldtRho_le_one (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) (x : Fin m → F) : ldtRho f fp L x ≤ 1 :=
  eventProb_le_one _

omit [DecidableEq F] in
/-- **`E_x[ρ_x]` is the left-hand side of Theorem 11.** Averaging the conditional acceptance
over a uniform point recovers the unconditioned plane–point acceptance probability, so
`PCP.HarshaSudan.exists_planePointLowDegreeTest` bounds `avg (ldtRho f fp L)`. This is the step
Arora–Sudan perform by citing Theorem 17. -/
theorem avg_ldtRho_eq (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) :
    avg (fun x : Fin m → F => ldtRho f fp L x) = eventProb (outsideListAccepts f fp L) := by
  classical
  -- split off the plane parameter `t`
  have hsplit :
      eventProb (outsideListAccepts f fp L) =
        avg (fun t : Fin 2 → F =>
          eventProb (fun ℘ : HSPlane F m => outsideListAccepts f fp L (℘, t))) :=
    Probability.eventProb_prod_eq_avg_left (outsideListAccepts f fp L)
  -- for each `t`, read the plane in shear coordinates and split off the base point
  have hshear : ∀ t : Fin 2 → F,
      eventProb (fun ℘ : HSPlane F m => outsideListAccepts f fp L (℘, t)) =
        avg (fun x : Fin m → F =>
          eventProb (fun dirs : (Fin m → F) × (Fin m → F) =>
            outsideListAccepts f fp L ((shearEquiv t).symm (x, dirs), t))) := by
    intro t
    have h1 :
        eventProb (fun ℘ : HSPlane F m => outsideListAccepts f fp L (℘, t)) =
          eventProb (fun p : HSPlane F m =>
            outsideListAccepts f fp L ((shearEquiv t).symm p, t)) := by
      refine eventProb_equiv (shearEquiv t) _ _ (fun ℘ => ?_)
      rw [Equiv.symm_apply_apply]
    have h2 :
        eventProb (fun p : HSPlane F m =>
            outsideListAccepts f fp L ((shearEquiv t).symm p, t)) =
          eventProb (fun q : ((Fin m → F) × (Fin m → F)) × (Fin m → F) =>
            outsideListAccepts f fp L ((shearEquiv t).symm (q.2, q.1), t)) := by
      refine eventProb_equiv (Equiv.prodComm (Fin m → F) ((Fin m → F) × (Fin m → F)))
        _ _ (fun p => ?_)
      rfl
    rw [h1, h2]
    exact Probability.eventProb_prod_eq_avg_left _
  -- and `ρ_x` itself splits the same way
  have hrho : ∀ x : Fin m → F,
      ldtRho f fp L x =
        avg (fun t : Fin 2 → F =>
          eventProb (fun dirs : (Fin m → F) × (Fin m → F) =>
            outsideListAccepts f fp L ((shearEquiv t).symm (x, dirs), t))) := by
    intro x
    exact Probability.eventProb_prod_eq_avg_left _
  rw [hsplit]
  rw [avg_eq_of_const hshear]
  rw [avg_eq_of_const hrho]
  exact (avg_avg_comm (fun t x =>
    eventProb (fun dirs : (Fin m → F) × (Fin m → F) =>
      outsideListAccepts f fp L ((shearEquiv t).symm (x, dirs), t)))).symm

/-- **Lemma 40's curve bound** (§B.1), in the plane–point model:

> `Pr_{C,a,l}[made a mistake on C(a) using line l] ≤ dkr/q + E_C[Y_C] ≤ dkr/q + 2δ + k/q`.

This is the `E_C[Y_C] ≤ 2δ + k/q` half, the probabilistic content of §B.1, with the paper's `2δ`
replaced by the bound `δ` of `hbound`. A uniform anchor
randomizes the interpolating curve through the forced points; at every scalar outside the
non-anchor nodes the curve point is uniform, so the curve-average of the test's conditional
off-list acceptance exceeds its ambient average by at most the forced fraction.  The ambient
average is `eventProb (outsideListAccepts f fp L)`, which is the quantity Harsha–Sudan
Theorem 11 bounds (`PCP.HarshaSudan.exists_planePointLowDegreeTest`); `hbound` is that conclusion.

The remaining `dkr/q` collision term is
`PCP.MRAlmostLinear.PpcptoReaderSoundness.badCurveScalar_prob_le_card_mul_degree_div_card_sub_card`,
and the three-way assembly is `curveReaderSoundness_prob_le_of_proj`. -/
theorem aroraSudan_curveAverage_le {ι : Type*} [DecidableEq ι]
    (f : (Fin m → F) → F) (fp : PlanesOracle F m) (δ : ℝ)
    (L : Finset (MvPolynomial (Fin m) F))
    (hbound : eventProb (outsideListAccepts f fp L) ≤ δ)
    (nodes : Finset ι) (coord : ι → F) (anchor : ι) (hanchor : anchor ∈ nodes)
    (hcoord : Set.InjOn coord nodes) (fixedPoint : ι → Fin m → F) :
    avg (fun anchorPoint : Fin m → F =>
        avg (fun t : F =>
          ldtRho f fp L (PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord
            (fun u : ι => if u = anchor then anchorPoint else fixedPoint u) t))) ≤
      δ + (((nodes.erase anchor).image coord).card : ℝ) / (Fintype.card F : ℝ) := by
  have h := avg_interpolatingCurve_le (K := F) (σ := Fin m) nodes coord anchor hanchor hcoord
    fixedPoint (ldtRho f fp L) (ldtRho_nonneg f fp L) (ldtRho_le_one f fp L)
  rw [avg_ldtRho_eq] at h
  linarith

end Rho

/-! ## The Lemma 31 → Lemma 5 parameter schedule

Lemma 31 leaves `d, m, F` free, subject to `(d/m)^m ≥ a^{O(1)}` and
`|F| ≥ poly(m, d, log a, 1/e)`, and promises randomness `r + O(m log|F|)` and answer size
`O((poly log a) · d · log|F|)`. Harsha–Sudan's Lemma 5 states the *consequences*,
`r + c₁ log a` and `c₂ (log a)^{c₃}`, and drops the side conditions, so a derivation must exhibit a
schedule making both conversions true at once. This section gives one, like the randomness
schedule for Lemma 4 in `PCP.HarshaSudan.Lemma4`.

Writing `M = clog₂(a+2)` for the answer bit-count and `c = clog₂ M`, the schedule is

* `m = M / c`, `d = m · 2^{c+1}`, and the numerical envelope
  `qpow = 2^{clog₂ ((m·d·M·E + 2)^K)}`,

where `K` and `E = ⌈1/e⌉` are the constants hidden in the paper's two `poly`s.  Then
`(d/m)^m = 2^{(c+1)m} ≥ 2^M ≥ a`, while `m · log₂ qpow = O_K,e(M)` and
`d · log₂ qpow = O_K,e(M³)`.  This power of two is only a convenient bit-length envelope, not the
field cardinality: the composition's `forcedCoord` rules out characteristic two.
`exists_feasible_schedule` (module `PCP.HarshaSudan.AroraSudan.Feasibility`) instead chooses a
prime field by Bertrand's postulate and bounds its bit length.

Note the `E` dependence: `|F| ≥ poly(…, 1/e)` forces `log|F| ≥ log(1/e)`, so `c₁` and `c₂`
depend on the soundness, which is why `PCP.HarshaSudan.lemma5_cs` introduces its constants after
the input `MIPMembershipCS` witness.
-/

section Schedule

/-- `clog₂` is subadditive on products. -/
theorem clog_mul_le (x y : ℕ) : Nat.clog 2 (x * y) ≤ Nat.clog 2 x + Nat.clog 2 y := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (b := 2) (by norm_num) x)
    (Nat.le_pow_clog (b := 2) (by norm_num) y)

/-- `clog₂` of a power is at most the exponent times `clog₂`. -/
theorem clog_pow_le (x k : ℕ) : Nat.clog 2 (x ^ k) ≤ k * Nat.clog 2 x := by
  apply Nat.clog_le_of_le_pow
  calc
    x ^ k ≤ (2 ^ Nat.clog 2 x) ^ k :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) x) k
    _ = 2 ^ (Nat.clog 2 x * k) := (pow_mul 2 _ k).symm
    _ = 2 ^ (k * Nat.clog 2 x) := by rw [mul_comm]

/-- Adding a constant costs at most a constant number of `clog₂` bits. -/
theorem clog_add_two_le (E : ℕ) : Nat.clog 2 (E + 2) ≤ Nat.clog 2 E + 2 := by
  apply Nat.clog_le_of_le_pow
  have h1 : E ≤ 2 ^ Nat.clog 2 E := Nat.le_pow_clog (b := 2) (by norm_num) E
  have h2 : 1 ≤ 2 ^ Nat.clog 2 E := Nat.one_le_two_pow
  have h3 : (2 : ℕ) ^ (Nat.clog 2 E + 2) = 4 * 2 ^ Nat.clog 2 E := by
    rw [pow_add]; ring
  omega

/-- The ceiling logarithm overshoots by less than a factor of two. -/
theorem two_pow_clog_le (M : ℕ) (hM : 1 ≤ M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
  rcases Nat.lt_or_ge M 2 with hlt | hge
  · interval_cases M; simp
  · have hlt' : 2 ^ (Nat.clog 2 M).pred < M :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hc : 0 < Nat.clog 2 M := Nat.clog_pos (by norm_num) hge
    have hk1 : (Nat.clog 2 M).pred + 1 = Nat.clog 2 M := Nat.succ_pred_eq_of_pos hc
    have hsplit : (2 : ℕ) ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M).pred := by
      conv_lhs => rw [← hk1]
      rw [pow_succ]
      ring
    omega

/-- `clog₂ 16 = 4`. -/
theorem clog_sixteen : Nat.clog 2 16 = 4 := by
  have : (16 : ℕ) = 2 ^ 4 := by norm_num
  rw [this, Nat.clog_pow 2 4 (by norm_num)]

/-! ### The abstract bounds

Stated over plain naturals with only the hypotheses used, so each step is a short calculation. -/

/-- The randomness half: `m · log|F| = O(M)` because `m ≤ M` and `c·m ≤ M`. -/
theorem schedule_randomness_le (M c m X Kexp cq : ℕ)
    (hmM : m ≤ M) (hcm : c * m ≤ M) (hcq : cq ≤ Kexp * (6 + 4 * c + X)) :
    m * cq ≤ Kexp * (10 + X) * M := by
  calc
    m * cq ≤ m * (Kexp * (6 + 4 * c + X)) := Nat.mul_le_mul_left m hcq
    _ = Kexp * (6 * m + 4 * (c * m) + m * X) := by ring
    _ ≤ Kexp * (6 * M + 4 * M + M * X) := by
        refine Nat.mul_le_mul_left Kexp ?_
        have h2 : m * X ≤ M * X := Nat.mul_le_mul_right X hmM
        omega
    _ = Kexp * (10 + X) * M := by ring

/-- The answer half: `d · log|F| = O(M³)` because `d ≤ 4M²`. -/
theorem schedule_answer_le (M d X Kexp cq : ℕ) (hM : 1 ≤ M)
    (hdM : d ≤ 4 * M ^ 2) (hcq : cq ≤ Kexp * (6 + 4 * M + X)) :
    d * cq ≤ 4 * Kexp * (10 + X) * M ^ 3 := by
  have hstep : 6 + 4 * M + X ≤ M * (10 + X) := by nlinarith
  calc
    d * cq ≤ (4 * M ^ 2) * (Kexp * (6 + 4 * M + X)) := Nat.mul_le_mul hdM hcq
    _ ≤ (4 * M ^ 2) * (Kexp * (M * (10 + X))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep)
    _ = 4 * Kexp * (10 + X) * M ^ 3 := by ring

/-- The field-size argument is at most `16 M⁴ (E+2)`, so its `clog₂` costs `6 + 4c + clog₂ E`. -/
theorem schedule_field_arg_le (M m d E : ℕ) (hM : 1 ≤ M)
    (hmdM : m * d * M ≤ 4 * M ^ 4) :
    m * d * M * E + 2 ≤ 16 * M ^ 4 * (E + 2) := by
  have h1 : m * d * M * E ≤ 4 * M ^ 4 * E := Nat.mul_le_mul_right E hmdM
  have hM4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
  have h2 : (2 : ℕ) ≤ 32 * M ^ 4 := by omega
  nlinarith

/-- `clog₂` of that argument. -/
theorem schedule_clog_field_arg_le (M c m d E : ℕ) (hM : 1 ≤ M) (hc : Nat.clog 2 M = c)
    (hmdM : m * d * M ≤ 4 * M ^ 4) :
    Nat.clog 2 (m * d * M * E + 2) ≤ 6 + 4 * c + Nat.clog 2 E := by
  calc
    Nat.clog 2 (m * d * M * E + 2) ≤ Nat.clog 2 (16 * M ^ 4 * (E + 2)) :=
      Nat.clog_mono_right 2 (schedule_field_arg_le M m d E hM hmdM)
    _ ≤ Nat.clog 2 (16 * M ^ 4) + Nat.clog 2 (E + 2) := clog_mul_le _ _
    _ ≤ (Nat.clog 2 16 + Nat.clog 2 (M ^ 4)) + Nat.clog 2 (E + 2) :=
      Nat.add_le_add_right (clog_mul_le 16 (M ^ 4)) _
    _ ≤ (4 + 4 * c) + (Nat.clog 2 E + 2) := by
        refine Nat.add_le_add (Nat.add_le_add (le_of_eq clog_sixteen) ?_) (clog_add_two_le E)
        rw [← hc]
        exact clog_pow_le M 4
    _ = 6 + 4 * c + Nat.clog 2 E := by ring

/-! ### The schedule -/

/-- **The Lemma 31 numerical schedule.** For all constants `Kexp` (the degree of the paper's
field `poly`) and `E` (its `⌈1/e⌉` factor) there are `c₁, c₂` such that for every `a` with
`M = ⌈log₂(a+2)⌉ ≥ 4` and `(⌈log₂ M⌉)² ≤ M`, there are `m, d > 0` and a power of two `q` with
`a ≤ (d/m)^m`, `(m·d·M·E + 2)^Kexp ≤ q`, `m·⌈log₂ q⌉ ≤ c₁·M` and `d·⌈log₂ q⌉ ≤ c₂·M³`. So
`O(m log q)` becomes `c₁ log a` and `d · log q` becomes `c₂ (log a)³`.

The hypothesis `(⌈log₂ M⌉)² ≤ M` is `exists_eventual_clogSquareBound` at scale `1`, so it holds
for all large `a`; it makes `m = M / ⌈log₂ M⌉` at least `⌈log₂ M⌉`, which gives
`(d/m)^m ≥ a`.

The `(poly log a)` factor of the paper's answer bound is `poly(m, d, log|𝒞|)`, itself `poly(M)`,
so it is absorbed by raising the exponent `3`. -/
theorem exists_lemma31_schedule (Kexp E : ℕ) :
    ∃ c₁ c₂ : ℕ, ∀ a : ℕ,
      4 ≤ Nat.clog 2 (a + 2) →
      (Nat.clog 2 (Nat.clog 2 (a + 2))) ^ 2 ≤ Nat.clog 2 (a + 2) →
      ∃ m d q : ℕ, 0 < m ∧ 0 < d ∧
        a ≤ (d / m) ^ m ∧
        (∃ k : ℕ, q = 2 ^ k) ∧
        (m * d * Nat.clog 2 (a + 2) * E + 2) ^ Kexp ≤ q ∧
        m * Nat.clog 2 q ≤ c₁ * Nat.clog 2 (a + 2) ∧
        d * Nat.clog 2 q ≤ c₂ * Nat.clog 2 (a + 2) ^ 3 := by
  classical
  refine ⟨Kexp * (10 + Nat.clog 2 E), 4 * Kexp * (10 + Nat.clog 2 E), ?_⟩
  intro a hM4 hsq
  obtain ⟨M, hMdef⟩ : ∃ M, Nat.clog 2 (a + 2) = M := ⟨_, rfl⟩
  rw [hMdef] at hM4 hsq ⊢
  obtain ⟨c, hcdef⟩ : ∃ c, Nat.clog 2 M = c := ⟨_, rfl⟩
  rw [hcdef] at hsq
  have hcpos : 0 < c := by
    rw [← hcdef]; exact Nat.clog_pos (by norm_num) (by omega)
  have hcM : c ≤ M := by nlinarith
  refine ⟨M / c, (M / c) * 2 ^ (c + 1), 2 ^ Nat.clog 2 ((M / c * ((M / c) * 2 ^ (c + 1)) * M * E + 2) ^ Kexp), ?_⟩
  have hmc : c ≤ M / c := (Nat.le_div_iff_mul_le hcpos).2 (by nlinarith)
  have hmpos : 0 < M / c := by omega
  have hmM : M / c ≤ M := Nat.div_le_self M c
  have hcmle : c * (M / c) ≤ M := Nat.mul_div_le M c
  have hmod : M < c * (M / c) + c := by
    have h := Nat.div_add_mod M c
    have h2 : M % c < c := Nat.mod_lt _ hcpos
    omega
  have h2c : 2 ^ (c + 1) ≤ 4 * M := by
    have h := two_pow_clog_le M (by omega)
    rw [hcdef] at h
    have : (2 : ℕ) ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
    omega
  have hdpos : 0 < (M / c) * 2 ^ (c + 1) := by positivity
  have hdm : ((M / c) * 2 ^ (c + 1)) / (M / c) = 2 ^ (c + 1) :=
    Nat.mul_div_cancel_left _ hmpos
  have hdM : (M / c) * 2 ^ (c + 1) ≤ 4 * M ^ 2 := by
    calc (M / c) * 2 ^ (c + 1) ≤ M * (4 * M) := Nat.mul_le_mul hmM h2c
      _ = 4 * M ^ 2 := by ring
  have hmdM : (M / c) * ((M / c) * 2 ^ (c + 1)) * M ≤ 4 * M ^ 4 := by
    calc (M / c) * ((M / c) * 2 ^ (c + 1)) * M ≤ M * (4 * M ^ 2) * M :=
        Nat.mul_le_mul (Nat.mul_le_mul hmM hdM) le_rfl
      _ = 4 * M ^ 4 := by ring
  have hclogq :
      Nat.clog 2 (2 ^ Nat.clog 2 ((M / c * ((M / c) * 2 ^ (c + 1)) * M * E + 2) ^ Kexp)) =
        Nat.clog 2 ((M / c * ((M / c) * 2 ^ (c + 1)) * M * E + 2) ^ Kexp) :=
    Nat.clog_pow 2 _ (by norm_num)
  have hcq : Nat.clog 2 ((M / c * ((M / c) * 2 ^ (c + 1)) * M * E + 2) ^ Kexp) ≤
      Kexp * (6 + 4 * c + Nat.clog 2 E) :=
    (clog_pow_le _ Kexp).trans
      (Nat.mul_le_mul_left Kexp
        (schedule_clog_field_arg_le M c (M / c) ((M / c) * 2 ^ (c + 1)) E (by omega) hcdef hmdM))
  refine ⟨hmpos, hdpos, ?_, ⟨_, rfl⟩,
    Nat.le_pow_clog (b := 2) (by norm_num) _, ?_, ?_⟩
  · -- `(d/m)^m ≥ a`
    have hcm : M ≤ (c + 1) * (M / c) := by nlinarith
    have hpow : (2 : ℕ) ^ M ≤ (2 : ℕ) ^ ((c + 1) * (M / c)) :=
      Nat.pow_le_pow_right (by norm_num) hcm
    have ha : a + 2 ≤ 2 ^ M := by rw [← hMdef]; exact Nat.le_pow_clog (b := 2) (by norm_num) _
    rw [hdm, ← pow_mul]
    omega
  · rw [hclogq]
    exact schedule_randomness_le M c (M / c) (Nat.clog 2 E) Kexp _ hmM hcmle hcq
  · rw [hclogq]
    exact schedule_answer_le M ((M / c) * 2 ^ (c + 1)) (Nat.clog 2 E) Kexp _ (by omega) hdM
      (hcq.trans (Nat.mul_le_mul_left Kexp (by omega)))

end Schedule

/-! ## The plane–point list-decoder certificate

Arora–Sudan's §B.1 uses the low-degree test only through a *list-decoder certificate*: a
finite candidate list, the guarantee that the test rarely accepts off it, and a bound on its size.
This is the structure `Codes.ExternalIngredients.ListDecoderCertificate`, with the generic
constructor `Codes.ReedMuller.LowDegreeHeavyList.toListDecoderCertificate`; this section gives the
instance for the plane–point test.

`planePointCertificate` supplies it, from Harsha–Sudan Theorem 11
(`PCP.HarshaSudan.exists_planePointLowDegreeTest`, the plane-form Theorem 17) together with the
Johnson list-size bound (`PCP.HarshaSudan.heavyList_card_le`, the plane-form Proposition 4).  Its
hypotheses are exactly Theorem 11's, plus Claim 12's corrected list-size condition `16(d/q) ≤ δ²`
(`ERRATA.md` E174).

This is the object §B.1's curve reader takes as its `pointCert` argument. -/

namespace Certificate

open Codes.ReedMuller Probability Codes.ReedMuller Probability Codes.ReedMuller Probability

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

/-- The heavy list of Harsha–Sudan Theorem 11, as a `LowDegreeHeavyList`.  `IsHeavyList` is an
iff, so it supplies membership, the degree bound and completeness at once. -/
def heavyList (f : (Fin m → F) → F) (d : ℕ) (γ : ℝ)
    {L : Finset (MvPolynomial (Fin m) F)} (hL : IsHeavyList f d γ L) :
    LowDegreeHeavyList (K := F) (n := m) f d γ where
  candidates := L
  degree_mem := fun P hP => ((hL P).1 hP).1
  heavy_mem := fun P hP => ((hL P).1 hP).2
  complete := fun P hdeg hheavy => (hL P).2 ⟨hdeg, hheavy⟩

omit [DecidableEq F] in
/-- The certificate's outside-list event is Harsha–Sudan's `outsideListAccepts`, with the two
conjuncts in the other order. -/
theorem eventProb_accepts_and_outside (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun p : HSPlane F m × (Fin 2 → F) =>
        ldtAcceptsAt f fp p.1 p.2 ∧
          outsideLowDegreeList (fun p : HSPlane F m × (Fin 2 → F) => p.1.pointAt p.2) f L p) =
      eventProb (outsideListAccepts f fp L) := by
  apply congrArg eventProb
  funext p
  exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **The plane–point list-decoder certificate.**  Harsha–Sudan Theorem 11 (as the
hypothesis `h11`) and the Johnson bound, as the certificate the reconstruction procedure of
Arora–Sudan §B.1 uses.

`listError` is `δ` — Theorem 11's off-list acceptance bound — and `listSizeBudget` is `4/δ`,
i.e. Proposition 4's `2/γ` at `γ = δ/2`. -/
def planePointCertificate (c₀ c₁ : ℕ)
    (h11 : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ → δ ≤ 1 → 0 < d →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card K : ℝ) →
        ((degreeLEPolynomialFinset K m d).card : ℝ) *
            Real.exp (-((δ / 2) / 2 * (Fintype.card K : ℝ) ^ m) *
              (Real.log ((δ / 2) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
        ∀ (f : (Fin m → K) → K) (fp : PlanesOracle K m)
          (L : Finset (MvPolynomial (Fin m) K)),
          PlanesOracleDegreeLE fp d → IsHeavyList f d (δ / 2) L →
          eventProb (outsideListAccepts f fp L) ≤ δ)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m) (δ : ℝ)
    (L : Finset (MvPolynomial (Fin m) F)) (hL : IsHeavyList f d (δ / 2) L)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 0 < d)
    (hfield : (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card F : ℝ))
    (hmean : (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card F : ℝ))
    (hunion : ((degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
          (Real.log ((δ / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1)
    (hjohnson : 16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ ^ 2)
    (hfpdeg : PlanesOracleDegreeLE fp d) :
    Codes.ExternalIngredients.ListDecoderCertificate
      (HSPlane F m × (Fin 2 → F)) {P : MvPolynomial (Fin m) F // P ∈ L} F :=
  (heavyList f d (δ / 2) hL).toListDecoderCertificate
    (fun p : HSPlane F m × (Fin 2 → F) => p.1.pointAt p.2)
    (fun p => ldtAcceptsAt f fp p.1 p.2)
    (listError := δ) (listSizeBudget := 4 / δ)
    (by
      rw [eventProb_accepts_and_outside]
      exact h11 F m d δ hδ hδ1 hd hfield hmean hunion f fp L hfpdeg hL)
    (by
      have hcard := heavyList_card_le (d := d) f (δ / 2) L hL (by positivity) (by nlinarith)
      calc
        (L.card : ℝ) ≤ 2 / (δ / 2) := hcard
        _ = 4 / δ := by field_simp; norm_num)

/-- Harsha–Sudan Theorem 11 (`PCP.HarshaSudan.exists_planePointLowDegreeTest`) in the form of the
hypothesis `h11` of `planePointCertificate`: there are constants `c₀, c₁ > 0` such that, under the
field-size conditions, for every plane oracle `fp` of degree at most `d`, every heavy list `L`
for `f` has off-list acceptance probability at
most `δ`. -/
theorem exists_planePointCertificate :
    ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ → δ ≤ 1 → 0 < d →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card K : ℝ) →
        ((degreeLEPolynomialFinset K m d).card : ℝ) *
            Real.exp (-((δ / 2) / 2 * (Fintype.card K : ℝ) ^ m) *
              (Real.log ((δ / 2) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
        ∀ (f : (Fin m → K) → K) (fp : PlanesOracle K m)
          (L : Finset (MvPolynomial (Fin m) K)),
          PlanesOracleDegreeLE fp d → IsHeavyList f d (δ / 2) L →
          eventProb (outsideListAccepts f fp L) ≤ δ :=
  exists_planePointLowDegreeTest.{0}

end Certificate

end

end AroraSudan
end
end PCP.HarshaSudan
