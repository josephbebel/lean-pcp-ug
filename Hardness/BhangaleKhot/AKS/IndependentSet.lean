import Hardness.BhangaleKhot.Sampling
import Mathlib.Probability.CDF
import Gaussian.Bivariate.Defs
import Gaussian.Borell.J.Basic
import Gaussian.Bivariate.ZeroRectangle

/-!
# Bhangale–Khot §4: Independent Set, the AKS reduction

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (ToC v018a005), §4.

Contents: weighted graphs, `(δ, ε)`-density (Def 4.1), `Γ_ρ(β)`, the AKS11 reduction `H` of
Figure 1, the completeness Lemma 4.3, the soundness Lemma 4.4 stated as the Prop `AKSSoundness`
(proved as `aksSoundness_holds` in `Hardness.BhangaleKhot.AKS.Soundness`), and Theorem 4.1
composed from them.

Theorem 1.3 (the randomized degree-`d` sparsification turning the weighted graph into a
bounded-degree unweighted one) is formalized separately, in `Hardness.BhangaleKhot.Sparsify`.

## Fidelity notes

* Weighted setting.  "`u ∈ B` uniform" is the right marginal `rightMass` of the edge
  distribution of the weighted game, and "two neighbours of `u`" are independent draws from the
  conditional edge distribution given `u`: the pair `(e₁, e₂)` of edges with common right
  endpoint has weight `w(e₁) w(e₂) / rightMass(right e₁)`.  The vertex weight of `(v, x)` is
  `leftMass v · μ_p(x)` (the paper's `μ_p(x)/|A|`, regular case).  Left-regularity is not
  imposed.
* Direction of the permutations.  With `UGInstance.perm e (σ u) = σ v` (`u ∈ B` the centre,
  `v ∈ A`), the paper's `π_e` with `(x ∘ π_e)_i = x_{π_e(i)}` has to be `(perm e)⁻¹` for the
  completeness proof to be correct; the vertex produced from `x` is `(v, x ∘ (perm e)⁻¹)`, i.e.
  `x'_j = x_{(perm e)⁻¹ j}`.
* `Γ_ρ(β)` uses `φ⁻¹(β) := sInf {t | β ≤ φ(t)}` (a convention only at `β ∈ {0, 1}`) and
  `bivariateGaussian ρ`.  **Its boundary convention is wrong** (`φ⁻¹(0) = sInf univ = 0`, not
  `-∞`, so `gammaRho ρ 0 > 0`); the soundness statement therefore uses `aksGamma p β :=
  borelGamma (-(p / (1 - p))) β`, Borell's `J(β, β; ρ)` with the correct boundary values
  `J(0, 0) = 0`, `J(1, 1) = 1`, and agreeing with `gammaRho` on `(0, 1)` (`aksGamma_eq_gammaRho`).
* **Paper erratum (sign of `ρ`).**  The paper (Lemma 4.4, Theorem 4.1) writes `ρ = -p/(p-1)`,
  i.e. `+p/(1-p)`.  Under `𝒟_p` (`Pr[(1,1)] = 0`) the two bits are *negatively* correlated,
  `Cov = -p²`, correlation `-p/(1-p)`; the correct bound is `Γ_{-p/(1-p)}(β)`.  With the printed
  sign the lemma is false: `S = {(v, x) | x_{ℓ(v)} = 1}` has weight `p` and inner edge weight
  `≤ p² < Γ_{+p/(1-p)}(p)`.
* `AKSSoundness` is the contrapositive form of Lemma 4.4 (corrected sign and boundary), over all
  finite weighted UG instances.  The literal transcription is stated, unasserted, as
  `AKSSoundnessAsPrinted`, refuted at `β = 0` by `not_AKSSoundnessAsPrinted_zero`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.IndependentSet
open Gaussian

open UniqueGames.DKKMS BhangaleKhot

/-! ## Weighted graphs and density -/

/-- A weighted graph: vertex weights summing to `1`, and an edge distribution (on ordered pairs)
summing to `1`. -/
structure WGraph (V : Type*) [Fintype V] where
  vw : V → ℝ
  ew : V → V → ℝ
  vw_nonneg : ∀ v, 0 ≤ vw v
  ew_nonneg : ∀ a b, 0 ≤ ew a b
  vw_total : ∑ v, vw v = 1
  ew_total : ∑ a, ∑ b, ew a b = 1

namespace WGraph

variable {V : Type*} [Fintype V] (H : WGraph V)

/-- The vertex weight `w(S) = ∑_{v ∈ S} w(v)` of `S`. -/
def vertexWeight (S : Finset V) : ℝ := ∑ v ∈ S, H.vw v

/-- Total weight of the edges inside `S`. -/
def edgeWeightWithin (S : Finset V) : ℝ := ∑ a ∈ S, ∑ b ∈ S, H.ew a b

/-- **Definition 4.1.** `H` is `(δ, ε)`-dense if every `S` with `w(S) ≥ δ` has edge weight
inside `S` at least `ε`. -/
def IsDense (δ ε : ℝ) : Prop :=
  ∀ S : Finset V, δ ≤ H.vertexWeight S → ε ≤ H.edgeWeightWithin S

/-- `S` is independent: no positive-weight edge has both endpoints in `S`. -/
def IsIndependent (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, H.ew a b = 0

end WGraph

/-! ## `Γ_ρ(β)` -/

open MeasureTheory ProbabilityTheory in
/-- `φ⁻¹(β)` for the standard Gaussian cdf `φ`. -/
def gaussianQuantile (β : ℝ) : ℝ :=
  sInf {t : ℝ | β ≤ cdf (gaussianReal 0 1) t}

open MeasureTheory in
/-- `Γ_ρ(β) = Pr[X ≤ φ⁻¹(β) ∧ Y ≤ φ⁻¹(β)]` for standard Gaussians `X, Y` of covariance `ρ`. -/
def gammaRho (ρ β : ℝ) : ℝ :=
  (bivariateGaussian ρ).real {q : ℝ × ℝ | q.1 ≤ gaussianQuantile β ∧ q.2 ≤ gaussianQuantile β}

open MeasureTheory ProbabilityTheory in
/-- On `(0, 1)` the `sInf` quantile is the genuine quantile `Φ⁻¹`. -/
theorem gaussianQuantile_eq_stdNormalQuantile {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    gaussianQuantile β = stdNormalQuantile β := by
  have hspec := stdNormalQuantile_spec β hβ0 hβ1
  have hset : {t : ℝ | β ≤ cdf (gaussianReal 0 1) t} = Set.Ici (stdNormalQuantile β) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ici]
    change β ≤ stdNormalCDF t ↔ _
    conv_lhs => rw [← hspec]
    exact stdNormalCDF_strictMono.le_iff_le
  unfold gaussianQuantile
  rw [hset, csInf_Ici]

/-- `gammaRho` and Borell's `Γ` agree on the open interval `(0, 1)`. -/
theorem borelGamma_eq_gammaRho (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    borelGamma ρ β = gammaRho ρ β := by
  unfold borelGamma borellJ gammaRho
  rw [if_neg (by push_neg; exact ⟨hβ0, hβ0⟩), if_neg (by push_neg; intro h; linarith),
    if_neg (by linarith), if_neg (by linarith), gaussianQuantile_eq_stdNormalQuantile hβ0 hβ1]
  rfl

/-- **`Γ_{-p/(1-p)}(β)`, the AKS density threshold** (Lemma 4.4 with the sign corrected; see
the fidelity notes).  Borell's `J(β, β; -p/(1-p))`, i.e. `Pr[X ≤ Φ⁻¹(β), Y ≤ Φ⁻¹(β)]` for
standard Gaussians of correlation `-p/(1-p)`, with boundary values `0` at `β = 0` and `1` at
`β = 1`. -/
def aksGamma (p β : ℝ) : ℝ := borelGamma (-(p / (1 - p))) β

/-- On `(0, 1)`, `aksGamma p β` is the paper's `Γ_ρ(β)` (as `gammaRho`) at `ρ = -p/(1-p)`. -/
theorem aksGamma_eq_gammaRho (p : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    aksGamma p β = gammaRho (-(p / (1 - p))) β :=
  borelGamma_eq_gammaRho _ hβ0 hβ1

theorem aksGamma_zero (p : ℝ) : aksGamma p 0 = 0 := by
  simp [aksGamma, borelGamma, borellJ]

/-- The `sInf` convention puts `φ⁻¹(0)` at `0`, not `-∞`. -/
theorem gaussianQuantile_zero : gaussianQuantile 0 = 0 := by
  unfold gaussianQuantile
  have : {t : ℝ | (0 : ℝ) ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t}
      = Set.univ := Set.eq_univ_of_forall fun t => ProbabilityTheory.cdf_nonneg _ t
  rw [this, Real.sInf_univ]

/-- The boundary defect of `gammaRho`: `Γ_0(0) = 1/4`, not `0`. -/
theorem gammaRho_zero_zero : gammaRho 0 0 = 1 / 4 := by
  unfold gammaRho
  rw [gaussianQuantile_zero]
  have : {q : ℝ × ℝ | q.1 ≤ 0 ∧ q.2 ≤ 0} = Set.Iic 0 ×ˢ Set.Iic 0 := rfl
  rw [this, bivariateGaussian_zero_rectangle, stdNormalCDF_zero]
  norm_num

/-! ## The distribution `𝒟_p` and `μ_p` -/

/-- `𝒟_p` on `{0,1}²`: `Pr[(1,1)] = 0`, `Pr[(1,0)] = Pr[(0,1)] = p`, `Pr[(0,0)] = 1 - 2p`. -/
def pairWeight (p : ℝ) (t : Bool × Bool) : ℝ :=
  if t.1 && t.2 then 0 else if t.1 || t.2 then p else 1 - 2 * p

/-- The law of a `p`-biased bit: `Pr[1] = p`, `Pr[0] = 1 - p`. -/
def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem pairWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (t : Bool × Bool) :
    0 ≤ pairWeight p t := by
  unfold pairWeight
  split_ifs <;> linarith

theorem bitWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (b : Bool) :
    0 ≤ bitWeight p b := by
  unfold bitWeight
  split_ifs <;> linarith

theorem sum_pairWeight (p : ℝ) : ∑ t : Bool × Bool, pairWeight p t = 1 := by
  rw [Fintype.sum_prod_type]
  simp [pairWeight, Fintype.sum_bool]
  ring

theorem sum_bitWeight (p : ℝ) : ∑ b : Bool, bitWeight p b = 1 := by
  simp [bitWeight, Fintype.sum_bool]

theorem pairWeight_true_true (p : ℝ) : pairWeight p (true, true) = 0 := by
  simp [pairWeight]

/-- The `p`-biased product measure `μ_p(x) = ∏ᵢ Pr_p[xᵢ]` on `{0,1}^L`. -/
def muP {L : ℕ} (p : ℝ) (x : Fin L → Bool) : ℝ := ∏ i, bitWeight p (x i)

/-- `∏ᵢ 𝒟_p(zᵢ)`, the law of the pair `(x, y)`. -/
def zWeight {L : ℕ} (p : ℝ) (z : Fin L → Bool × Bool) : ℝ := ∏ i, pairWeight p (z i)

theorem zWeight_nonneg {L : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (z : Fin L → Bool × Bool) :
    0 ≤ zWeight p z :=
  Finset.prod_nonneg fun i _ => pairWeight_nonneg h0 h1 _

theorem muP_nonneg {L : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (x : Fin L → Bool) :
    0 ≤ muP p x :=
  Finset.prod_nonneg fun i _ => bitWeight_nonneg h0 h1 _

theorem sum_zWeight (L : ℕ) (p : ℝ) : ∑ z : Fin L → Bool × Bool, zWeight p z = 1 :=
  sum_prod_eq_one _ (sum_pairWeight p)

theorem sum_muP (L : ℕ) (p : ℝ) : ∑ x : Fin L → Bool, muP p x = 1 :=
  sum_prod_eq_one _ (sum_bitWeight p)

/-- `Pr_{μ_p}[x_j = 1] = p`. -/
theorem sum_muP_coord {L : ℕ} (p : ℝ) (j : Fin L) :
    ∑ x : Fin L → Bool, muP p x * (if x j then (1 : ℝ) else 0) = p := by
  have := sum_prod_marginal (L := L) (bitWeight p) (fun b => if b then (1 : ℝ) else 0)
    (sum_bitWeight p) j
  simpa [muP, bitWeight, Fintype.sum_bool] using this

/-! ## The AKS graph `H` -/

section AKS

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

/-- The vertex produced from a label-space point `x` at the edge `e`: `(left e, x ∘ π_e)`,
with `π_e = (perm e)⁻¹` (see the fidelity notes). -/
def pull (e : Ed) (x : Fin L → Bool) : A × (Fin L → Bool) :=
  (G.game.left e, fun j => x ((G.perm e).symm j))

/-- The two endpoints of the edge of `H` determined by the edges `e₁, e₂` (with the same centre)
and the bit pairs `z = ((x_i, y_i))_i`. -/
def edgeEnds (e₁ e₂ : Ed) (z : Fin L → Bool × Bool) :
    (A × (Fin L → Bool)) × (A × (Fin L → Bool)) :=
  (pull G e₁ (fun i => (z i).1), pull G e₂ (fun i => (z i).2))

/-- Weight of choosing the ordered pair of neighbours `(e₁, e₂)` of a common centre:
`w(e₁) w(e₂) / marg(centre)`. -/
def condWeight (e₁ e₂ : Ed) : ℝ :=
  open Classical in
  if G.game.right e₁ = G.game.right e₂
  then G.game.weight e₁ * G.game.weight e₂ / rightMass G.game (G.game.right e₁) else 0

open Classical in
/-- The edge distribution of `H` as a function of the ordered pair of endpoints. -/
def aksEdgeWeight (p : ℝ) (q : (A × (Fin L → Bool)) × (A × (Fin L → Bool))) : ℝ :=
  ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
    if edgeEnds G e₁ e₂ z = q then condWeight G e₁ e₂ * zWeight p z else 0

theorem condWeight_nonneg (e₁ e₂ : Ed) (h₁ : e₁ ∈ G.game.edges) (h₂ : e₂ ∈ G.game.edges) :
    0 ≤ condWeight G e₁ e₂ := by
  unfold condWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (G.game.weight_nonneg _ h₁) (G.game.weight_nonneg _ h₂))
      (rightMass_nonneg _ _)
  · exact le_rfl

theorem sum_condWeight_right (e₁ : Ed) (h₁ : e₁ ∈ G.game.edges) :
    ∑ e₂ ∈ G.game.edges, condWeight G e₁ e₂ = G.game.weight e₁ := by
  classical
  have key : ∀ e₂ ∈ G.game.edges, condWeight G e₁ e₂
      = G.game.weight e₁ / rightMass G.game (G.game.right e₁) *
        (if G.game.right e₂ = G.game.right e₁ then G.game.weight e₂ else 0) := by
    intro e₂ _
    unfold condWeight
    by_cases h : G.game.right e₁ = G.game.right e₂
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
  have hm : rightMass G.game (G.game.right e₁)
      = ∑ e₂ ∈ G.game.edges, if G.game.right e₂ = G.game.right e₁ then G.game.weight e₂ else 0 := by
    unfold rightMass; congr
  rw [← hm]
  by_cases h0 : rightMass G.game (G.game.right e₁) = 0
  · have := weight_le_rightMass G.game h₁
    have := G.game.weight_nonneg e₁ h₁
    rw [h0]; simp; linarith
  · field_simp

theorem sum_condWeight : ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, condWeight G e₁ e₂ = 1 := by
  rw [Finset.sum_congr rfl (fun e₁ h₁ => sum_condWeight_right G e₁ h₁), G.game.weight_total]

variable [Fintype A]

open Classical in
theorem sum_aksEdgeWeight (p : ℝ) :
    ∑ q, aksEdgeWeight G p q
      = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
          condWeight G e₁ e₂ * zWeight p z := by
  unfold aksEdgeWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The vertex weight of `H`: `marg(v) · μ_p(x)`. -/
def aksVertexWeight (p : ℝ) (a : A × (Fin L → Bool)) : ℝ := leftMass G.game a.1 * muP p a.2

omit [Fintype A] in
theorem aksEdgeWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2)
    (q : (A × (Fin L → Bool)) × (A × (Fin L → Bool))) : 0 ≤ aksEdgeWeight G p q := by
  classical
  refine Finset.sum_nonneg fun e₁ h₁ => Finset.sum_nonneg fun e₂ h₂ =>
    Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact mul_nonneg (condWeight_nonneg G e₁ e₂ h₁ h₂) (zWeight_nonneg h0 h1 z)
  · exact le_rfl

/-- **The AKS reduction graph `H`** (Figure 1) on `A × {0,1}^L`. -/
def aksGraph {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : WGraph (A × (Fin L → Bool)) where
  vw := aksVertexWeight G p
  ew a b := aksEdgeWeight G p (a, b)
  vw_nonneg a := mul_nonneg (leftMass_nonneg _ _) (muP_nonneg h0 h1 _)
  ew_nonneg a b := aksEdgeWeight_nonneg G h0 h1 _
  vw_total := by
    classical
    rw [Fintype.sum_prod_type]
    simp only [aksVertexWeight, ← Finset.mul_sum, sum_muP, mul_one]
    exact sum_leftMass G.game
  ew_total := by
    classical
    rw [← Fintype.sum_prod_type' (f := fun a b => aksEdgeWeight G p (a, b)), sum_aksEdgeWeight]
    simp only [← Finset.mul_sum, sum_zWeight, mul_one]
    exact sum_condWeight G

end AKS

/-! ## Completeness (Lemma 4.3) -/

section Completeness

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)

open Classical in
/-- The independent set `I = {(v, x) | v fully satisfied, x_{ℓ(v)} = 1}`. -/
def completenessSet (c : G.Labeling) : Finset (A × (Fin L → Bool)) :=
  Finset.univ.filter fun a => WeightedGame.FullySat G.game c a.1 ∧ a.2 (c.labelA a.1) = true

omit [Fintype A] in
/-- Along a positive-weight edge at a fully satisfied left vertex, the pulled-back string
`x ∘ (perm e)⁻¹` at the left label reads `x` at the right label. -/
theorem pull_coord (c : G.Labeling) {e : Ed} (he : e ∈ G.game.edges)
    (hpos : 0 < G.game.weight e) (hfs : WeightedGame.FullySat G.game c (G.game.left e))
    (x : Fin L → Bool) :
    (pull G e x).2 (c.labelA (G.game.left e)) = x (c.labelB (G.game.right e)) := by
  have h := G.perm_eq_of_fullySat he hpos hfs
  have hs : (G.perm e).symm (c.labelA (G.game.left e)) = c.labelB (G.game.right e) :=
    (Equiv.symm_apply_eq _).2 h.symm
  simp only [pull, hs]

omit [Fintype A] in
theorem condWeight_ne_zero {e₁ e₂ : Ed} (h₁ : e₁ ∈ G.game.edges) (h₂ : e₂ ∈ G.game.edges)
    (h : condWeight G e₁ e₂ ≠ 0) :
    G.game.right e₁ = G.game.right e₂ ∧ 0 < G.game.weight e₁ ∧ 0 < G.game.weight e₂ := by
  classical
  unfold condWeight at h
  by_cases hr : G.game.right e₁ = G.game.right e₂
  · rw [if_pos hr] at h
    have h' := (div_ne_zero_iff.1 h).1
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 h'
    exact ⟨hr, lt_of_le_of_ne (G.game.weight_nonneg _ h₁) (Ne.symm n1),
      lt_of_le_of_ne (G.game.weight_nonneg _ h₂) (Ne.symm n2)⟩
  · rw [if_neg hr] at h; exact absurd rfl h

/-- Each term of `ew a b` vanishes when both endpoints lie in `I`. -/
theorem aksEdgeWeight_eq_zero_of_mem {p : ℝ} (c : G.Labeling)
    {a b : A × (Fin L → Bool)} (ha : a ∈ completenessSet G c) (hb : b ∈ completenessSet G c) :
    aksEdgeWeight G p (a, b) = 0 := by
  classical
  unfold aksEdgeWeight
  refine Finset.sum_eq_zero fun e₁ h₁ => Finset.sum_eq_zero fun e₂ h₂ =>
    Finset.sum_eq_zero fun z _ => ?_
  by_cases hend : edgeEnds G e₁ e₂ z = (a, b)
  · rw [if_pos hend]
    by_contra hne
    obtain ⟨hc, hz⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨hr, hp₁, hp₂⟩ := condWeight_ne_zero G h₁ h₂ hc
    simp only [completenessSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ea1 : G.game.left e₁ = a.1 := congrArg (fun q => q.1.1) hend
    have ea2 : (pull G e₁ (fun i => (z i).1)).2 = a.2 := congrArg (fun q => q.1.2) hend
    have eb1 : G.game.left e₂ = b.1 := congrArg (fun q => q.2.1) hend
    have eb2 : (pull G e₂ (fun i => (z i).2)).2 = b.2 := congrArg (fun q => q.2.2) hend
    have fs₁ : WeightedGame.FullySat G.game c (G.game.left e₁) := by rw [ea1]; exact ha.1
    have fs₂ : WeightedGame.FullySat G.game c (G.game.left e₂) := by rw [eb1]; exact hb.1
    have t₁ := pull_coord G c h₁ hp₁ fs₁ (fun i => (z i).1)
    have t₂ := pull_coord G c h₂ hp₂ fs₂ (fun i => (z i).2)
    have x₁ : (z (c.labelB (G.game.right e₁))).1 = true :=
      calc (z (c.labelB (G.game.right e₁))).1
          = (pull G e₁ (fun i => (z i).1)).2 (c.labelA (G.game.left e₁)) := t₁.symm
        _ = a.2 (c.labelA (G.game.left e₁)) := by rw [ea2]
        _ = true := by rw [ea1]; exact ha.2
    have x₂ : (z (c.labelB (G.game.right e₂))).2 = true :=
      calc (z (c.labelB (G.game.right e₂))).2
          = (pull G e₂ (fun i => (z i).2)).2 (c.labelA (G.game.left e₂)) := t₂.symm
        _ = b.2 (c.labelA (G.game.left e₂)) := by rw [eb2]
        _ = true := by rw [eb1]; exact hb.2
    rw [← hr] at x₂
    have hzt : z (c.labelB (G.game.right e₁)) = (true, true) := Prod.ext x₁ x₂
    exact hz (Finset.prod_eq_zero (Finset.mem_univ (c.labelB (G.game.right e₁)))
      (by rw [hzt]; exact pairWeight_true_true p))
  · rw [if_neg hend]

/-- **Lemma 4.3 (independence).**  `I` is an independent set of `H`. -/
theorem completenessSet_independent {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (c : G.Labeling) :
    (aksGraph G h0 h1).IsIndependent (completenessSet G c) :=
  fun _ ha _ hb => aksEdgeWeight_eq_zero_of_mem G c ha hb

open Classical in
/-- The weight of `I` is `p` times the left mass of fully satisfied vertices, i.e.
`p · sval(c)`. -/
theorem completenessSet_weight {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (c : G.Labeling) :
    (aksGraph G h0 h1).vertexWeight (completenessSet G c) = p * G.sval c := by
  unfold WGraph.vertexWeight completenessSet
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  show _ = p * WeightedGame.strongValue G.game c
  rw [strongValue_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : WeightedGame.FullySat G.game c v
  · simp only [hv, true_and, if_true]
    have : ∀ x : Fin L → Bool,
        (if x (c.labelA v) = true then (aksGraph G h0 h1).vw (v, x) else 0)
          = leftMass G.game v * (muP p x * (if x (c.labelA v) then (1 : ℝ) else 0)) := by
      intro x
      by_cases hx : x (c.labelA v) = true
      · simp [hx, aksGraph, aksVertexWeight]
      · simp [hx, aksGraph, aksVertexWeight]
    rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.mul_sum, sum_muP_coord]
    ring
  · simp [hv]

/-- **Lemma 4.3 (Completeness).**  If the fully satisfied vertices have mass at least `s`
(`sval c ≥ s`), then `H` has an independent set of weight at least `s · p`. -/
theorem aks_completeness {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (c : G.Labeling) {s : ℝ}
    (hs : s ≤ G.sval c) :
    ∃ I : Finset (A × (Fin L → Bool)), (aksGraph G h0 h1).IsIndependent I ∧
      s * p ≤ (aksGraph G h0 h1).vertexWeight I := by
  refine ⟨completenessSet G c, completenessSet_independent G h0 h1 c, ?_⟩
  rw [completenessSet_weight, mul_comm]
  exact mul_le_mul_of_nonneg_left hs h0

end Completeness

/-! ## Soundness (Lemma 4.4, AKS11) and Theorem 4.1 -/

/-- **Lemma 4.4 (Soundness, [AKS11]), corrected.**  For the given `p ∈ [0, 1/2]` and `ε`: there
is `δ > 0` such that for every Unique Games instance, if `val(G) ≤ δ` then `H` is
`(β, Γ_ρ(β) - ε)`-dense for every `β ∈ [0, 1]`, with `ρ = -p/(1-p)` and `Γ = aksGamma` (Borell's
`J(β, β; ρ)`).  (Contrapositive of the paper's statement, with the sign erratum and the boundary
convention fixed; see the fidelity notes and `AKSSoundnessAsPrinted`.)  Proved for every
`ε > 0` as `aksSoundness_holds` in `Hardness.BhangaleKhot.AKS.Soundness`. -/
def AKSSoundness (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
    (∀ c : G.Labeling, G.val c ≤ δ) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
        (aksGraph G h0 h1).IsDense β (aksGamma p β - ε)

/-- Lemma 4.4 as printed, which is false: correlation `-p/(p-1)`
(`= +p/(1-p)`, the paper's sign typo) and `gammaRho` with the `sInf` quantile.  Two independent
defects:
* `β = 0`: `gaussianQuantile 0 = sInf univ = 0`, so `gammaRho ρ 0 = Pr[X ≤ 0, Y ≤ 0] > 0`, and
  `S = ∅` violates density.  Refuted formally by `not_AKSSoundnessAsPrinted_zero` (a UG instance
  with `L = 0` has no labeling, so the value hypothesis is vacuous).
* sign: the bits of `𝒟_p` have correlation `-p/(1-p)`; for any labeling `ℓ`,
  `S = {(v, x) | x_{ℓ(v)} = 1}` has weight `p` and inner edge weight `≤ p² < Γ_{p/(1-p)}(p)`.
The corrected statement is `AKSSoundness`. -/
def AKSSoundnessAsPrinted (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
    (∀ c : G.Labeling, G.val c ≤ δ) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
        (aksGraph G h0 h1).IsDense β (gammaRho (-p / (p - 1)) β - ε)

/-- The one-vertex, one-edge Unique Game with no labels (`L = 0`): it has no labeling. -/
def emptyLabelUG : UGInstance Unit Unit Unit 0 where
  game :=
    { edges := Finset.univ
      weight := fun _ => 1
      left := fun _ => ()
      right := fun _ => ()
      accepts := fun _ σ σ' => σ' = σ
      weight_nonneg := fun _ _ => zero_le_one
      weight_total := by simp }
  perm := fun _ => 1
  accepts_iff := fun _ _ _ => by simp

/-- **The literal Lemma 4.4 is false** (the `β = 0` defect, at `p = 0`, for every `ε < 1/4`). -/
theorem not_AKSSoundnessAsPrinted_zero {ε : ℝ} (hε : ε < 1 / 4) :
    ¬ AKSSoundnessAsPrinted 0 le_rfl (by norm_num) ε := by
  rintro ⟨δ, -, h⟩
  have hd := h Unit Unit Unit 0 emptyLabelUG (fun c => (c.labelA ()).elim0) 0 le_rfl zero_le_one
    ∅ (by simp [WGraph.vertexWeight])
  have hρ : (-(0 : ℝ) / (0 - 1)) = 0 := by norm_num
  rw [hρ, gammaRho_zero_zero] at hd
  simp [WGraph.edgeWeightWithin] at hd
  linarith

/-- **Theorem 4.1 (AKS, as used by Bhangale–Khot).**  Given the soundness Lemma 4.4
(`AKSSoundness`), for `δ` as there and every Unique Games instance `G`:
1. if some labeling has `sval ≥ s` then `H` has an independent set of weight `≥ s · p`;
2. if `val(G) ≤ δ` then `H` is `(β, Γ_ρ(β) - ε)`-dense for every `β ∈ [0,1]`. -/
theorem theorem_4_1 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {ε : ℝ}
    (hsound : AKSSoundness p h0 h1 ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
      (∀ (c : G.Labeling) (s : ℝ), s ≤ G.sval c →
        ∃ I : Finset (A × (Fin L → Bool)), (aksGraph G h0 h1).IsIndependent I ∧
          s * p ≤ (aksGraph G h0 h1).vertexWeight I) ∧
      ((∀ c : G.Labeling, G.val c ≤ δ) →
        ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          (aksGraph G h0 h1).IsDense β (aksGamma p β - ε)) := by
  obtain ⟨δ, hδ, h⟩ := hsound
  exact ⟨δ, hδ, fun A B Ed _ L G =>
    ⟨fun c s hs => aks_completeness G h0 h1 c hs, h A B Ed L G⟩⟩

end Hardness.BhangaleKhot.IndependentSet
