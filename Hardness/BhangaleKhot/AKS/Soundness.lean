import Hardness.BhangaleKhot.AKS.Fourier
import Hardness.BhangaleKhot.Decoding

/-!
# The AKS soundness lemma (Bhangale–Khot Lemma 4.4)

This file proves Lemma 4.4 of Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half*, which
is Theorem 3.1 of Austrin–Khot–Safra (AKS), *Inapproximability of Vertex Cover and Independent Set
in Bounded Degree Graphs*, for weighted games.

`aksSoundness_holds`: for `p ∈ [0, 1/2]` and `ε > 0`, `AKSSoundness p h0 h1 ε` holds: there is
`δ > 0` such that for every weighted Unique Games instance with `val ≤ δ`, the AKS graph is
`(β, Γ_{-p/(1-p)}(β) - ε)`-dense for every `β ∈ [0, 1]`.  `theorem_4_1_unconditional` is the
resulting Theorem 4.1.

Proof (following AKS, with weights).  Fix `S`.  For a centre `u` (right vertex of positive mass)
let `F_u(x) = E_{e ∋ u}[1_S(pull e x)]` (the edge `e` drawn with probability `w(e)/m(u)`).

* `edgeWeightWithin_eq`, `vertexWeight_eq`: `w(S, S) = E_u E_{𝒟_p^L}[F_u(x) F_u(y)]` and
  `w(S) = E_u E_{μ_p}[F_u]`.
* For `0 < p < 1/2` (`aks_mist`): if all low-degree influences of `F_u` are `≤ τ` then
  `E_{𝒟_p}[F_u F_u] ≥ Λ(μ_u) - ε/2`, `Λ = Λ_{p/(1-p)} = Γ_{-p/(1-p)}`.  Convexity of `Λ`
  (`aksLambda_convexOn`, Jensen) and monotonicity give `w(S, S) ≥ Λ(β) - ε/2 - m(bad centres)`.
* A bad centre has a coordinate `i` of influence `> τ` in `F_u`; by convexity of influences
  (`pbInf_sum_le`), their permutation rule (`pbInf_pull`) and Markov's inequality, edges of
  conditional weight at least `2τ` at that centre carry `i` to a coordinate of influence `> τ/2`
  of `1_S(v, ·)` (`two_mul_le_centreWeight_good`).  The lists of high-influence coordinates have
  size `≤ 2d/τ` (`card_pbHigh_le`), and `Decoding.exists_labeling_of_lists` turns this into a
  labeling of value `> δ`.
* `p = 0` (`F_u(x)F_u(y)` at `x = y = 0`) and `p = 1/2` (`y = ¬x`, `ab ≥ a + b - 1`) need no
  decoding: every centre is good with error `0`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.IndependentSet

open UniqueGames.DKKMS BhangaleKhot Classical

/-! ## The centre functions and the two identities -/

section Plumbing

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)
variable (S : Finset (A × (Fin L → Bool)))

/-- Centres: right endpoints of edges, of positive mass. -/
def centres : Finset B :=
  (G.game.edges.image G.game.right).filter fun u => 0 < rightMass G.game u

/-- The conditional probability of the edge `e` given its centre `u`. -/
def centreWeight (u : B) (e : Ed) : ℝ :=
  if G.game.right e = u then G.game.weight e / rightMass G.game u else 0

/-- The indicator `1_S(pull e x)`. -/
def edgeInd (e : Ed) (x : Fin L → Bool) : ℝ := if pull G e x ∈ S then 1 else 0

/-- `F_u(x) = E_{e ∋ u}[1_S(pull e x)]`. -/
def centreFn (u : B) (x : Fin L → Bool) : ℝ :=
  ∑ e ∈ G.game.edges, centreWeight G u e * edgeInd G S e x

theorem centreWeight_nonneg (u : B) {e : Ed} (he : e ∈ G.game.edges) : 0 ≤ centreWeight G u e := by
  unfold centreWeight
  split_ifs
  · exact div_nonneg (G.game.weight_nonneg e he) (rightMass_nonneg _ _)
  · exact le_rfl

theorem sum_centreWeight {u : B} (hu : u ∈ centres G) : ∑ e ∈ G.game.edges, centreWeight G u e = 1 := by
  have hm : 0 < rightMass G.game u := (Finset.mem_filter.1 hu).2
  unfold centreWeight
  have : ∀ e ∈ G.game.edges, (if G.game.right e = u then G.game.weight e / rightMass G.game u
      else 0) = (if G.game.right e = u then G.game.weight e else 0) / rightMass G.game u := by
    intro e _; split_ifs <;> simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  show rightMass G.game u / rightMass G.game u = 1
  exact div_self hm.ne'

theorem edgeInd_mem (e : Ed) (x : Fin L → Bool) :
    0 ≤ edgeInd G S e x ∧ edgeInd G S e x ≤ 1 := by
  unfold edgeInd; split_ifs <;> norm_num

theorem centreFn_mem {u : B} (hu : u ∈ centres G) (x : Fin L → Bool) :
    0 ≤ centreFn G S u x ∧ centreFn G S u x ≤ 1 := by
  unfold centreFn
  constructor
  · exact Finset.sum_nonneg fun e he =>
      mul_nonneg (centreWeight_nonneg G u he) (edgeInd_mem G S e x).1
  · calc ∑ e ∈ G.game.edges, centreWeight G u e * edgeInd G S e x
        ≤ ∑ e ∈ G.game.edges, centreWeight G u e :=
          Finset.sum_le_sum fun e he =>
            mul_le_of_le_one_right (centreWeight_nonneg G u he) (edgeInd_mem G S e x).2
      _ = 1 := sum_centreWeight G hu

theorem rightMass_eq_zero_of_not_mem {u : B} (hu : u ∈ G.game.edges.image G.game.right)
    (hnot : u ∉ centres G) : rightMass G.game u = 0 := by
  unfold centres at hnot
  rw [Finset.mem_filter, not_and, not_lt] at hnot
  exact le_antisymm (hnot hu) (rightMass_nonneg _ _)

theorem weight_eq_zero_of_not_mem {e : Ed} (he : e ∈ G.game.edges)
    (hnot : G.game.right e ∉ centres G) : G.game.weight e = 0 := by
  have h := rightMass_eq_zero_of_not_mem G (Finset.mem_image_of_mem _ he) hnot
  exact le_antisymm (h ▸ weight_le_rightMass G.game he) (G.game.weight_nonneg e he)

/-- `E_u[m(u) · centreWeight(u, e)] = w(e)`. -/
theorem sum_mass_centreWeight {e : Ed} (he : e ∈ G.game.edges) :
    ∑ u ∈ centres G, rightMass G.game u * centreWeight G u e = G.game.weight e := by
  by_cases hc : G.game.right e ∈ centres G
  · rw [Finset.sum_eq_single (G.game.right e)]
    · have hm : 0 < rightMass G.game (G.game.right e) := (Finset.mem_filter.1 hc).2
      unfold centreWeight; rw [if_pos rfl]; field_simp
    · intro u _ hne; unfold centreWeight; rw [if_neg (Ne.symm hne)]; ring
    · intro h; exact absurd hc h
  · rw [weight_eq_zero_of_not_mem G he hc]
    refine Finset.sum_eq_zero fun u hu => ?_
    unfold centreWeight
    rw [if_neg]; · ring
    rintro rfl; exact hc hu

/-- `E_u[m(u) · centreWeight(u, e₁) centreWeight(u, e₂)] = condWeight e₁ e₂`. -/
theorem sum_mass_centreWeight_mul {e₁ e₂ : Ed} (he₁ : e₁ ∈ G.game.edges) :
    ∑ u ∈ centres G, rightMass G.game u * (centreWeight G u e₁ * centreWeight G u e₂) = condWeight G e₁ e₂ := by
  by_cases hc : G.game.right e₁ ∈ centres G
  · rw [Finset.sum_eq_single (G.game.right e₁)]
    · have hm : 0 < rightMass G.game (G.game.right e₁) := (Finset.mem_filter.1 hc).2
      unfold centreWeight condWeight
      rw [if_pos rfl]
      by_cases h12 : G.game.right e₁ = G.game.right e₂
      · rw [if_pos h12.symm, if_pos h12]; field_simp
      · rw [if_neg (Ne.symm h12), if_neg h12]; ring
    · intro u _ hne; unfold centreWeight; rw [if_neg (Ne.symm hne)]; ring
    · intro h; exact absurd hc h
  · have hw := weight_eq_zero_of_not_mem G he₁ hc
    have hz : condWeight G e₁ e₂ = 0 := by
      unfold condWeight; split_ifs <;> simp [hw]
    rw [hz]
    refine Finset.sum_eq_zero fun u hu => ?_
    unfold centreWeight
    rw [if_neg]; · ring
    rintro rfl; exact hc hu

theorem sum_centres_mass : ∑ u ∈ centres G, rightMass G.game u = 1 := by
  have h : ∀ u ∈ centres G, rightMass G.game u = ∑ e ∈ G.game.edges,
      rightMass G.game u * centreWeight G u e := by
    intro u hu
    rw [← Finset.mul_sum, sum_centreWeight G hu, mul_one]
  rw [Finset.sum_congr rfl h, Finset.sum_comm,
    Finset.sum_congr rfl fun e he => sum_mass_centreWeight G he]
  exact G.game.weight_total

/-- The index set `(e₁, e₂, z)` of the edges of the AKS graph `H`. -/
def aksTriples : Finset (Ed × Ed × (Fin L → Bool × Bool)) :=
  G.game.edges ×ˢ (G.game.edges ×ˢ Finset.univ)

theorem edgeWeightWithin_eq_triples {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    (aksGraph G h0 h1).edgeWeightWithin S
      = ∑ t ∈ aksTriples G, condWeight G t.1 t.2.1 * zWeight p t.2.2 *
          (edgeInd G S t.1 (fun i => (t.2.2 i).1) * edgeInd G S t.2.1 (fun i => (t.2.2 i).2)) := by
  have hew : ∀ a b, (aksGraph G h0 h1).ew a b = ∑ t ∈ aksTriples G,
      if edgeEnds G t.1 t.2.1 t.2.2 = (a, b) then condWeight G t.1 t.2.1 * zWeight p t.2.2
      else 0 := by
    intro a b
    show aksEdgeWeight G p (a, b) = _
    unfold aksEdgeWeight aksTriples
    simp only [Finset.sum_product]
  unfold WGraph.edgeWeightWithin
  simp only [hew]
  rw [← Finset.sum_product' (s := S) (t := S) (f := fun a b => ∑ t ∈ aksTriples G,
    if edgeEnds G t.1 t.2.1 t.2.2 = (a, b) then condWeight G t.1 t.2.1 * zWeight p t.2.2 else 0),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  unfold edgeInd edgeEnds
  simp only [Finset.mem_product]
  split_ifs <;> simp_all

/-- **`w(S, S) = E_u E_{𝒟_p^L}[F_u(x) F_u(y)]`.** -/
theorem edgeWeightWithin_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    (aksGraph G h0 h1).edgeWeightWithin S
      = ∑ u ∈ centres G, rightMass G.game u * ∑ z : Fin L → Bool × Bool, zWeight p z *
          (centreFn G S u (fun i => (z i).1) * centreFn G S u (fun i => (z i).2)) := by
  rw [edgeWeightWithin_eq_triples G S h0 h1]
  have hexp : ∀ u, rightMass G.game u * ∑ z : Fin L → Bool × Bool, zWeight p z *
      (centreFn G S u (fun i => (z i).1) * centreFn G S u (fun i => (z i).2))
      = ∑ t ∈ aksTriples G, rightMass G.game u * (centreWeight G u t.1 * centreWeight G u t.2.1) * zWeight p t.2.2 *
          (edgeInd G S t.1 (fun i => (t.2.2 i).1) *
            edgeInd G S t.2.1 (fun i => (t.2.2 i).2)) := by
    intro u
    unfold aksTriples
    simp only [Finset.sum_product]
    calc rightMass G.game u * ∑ z : Fin L → Bool × Bool, zWeight p z *
          (centreFn G S u (fun i => (z i).1) * centreFn G S u (fun i => (z i).2))
        = ∑ z : Fin L → Bool × Bool, ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges,
            rightMass G.game u * (centreWeight G u e₁ * centreWeight G u e₂) * zWeight p z *
              (edgeInd G S e₁ (fun i => (z i).1) * edgeInd G S e₂ (fun i => (z i).2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold centreFn
          rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun u _ => hexp u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_mass_centreWeight_mul G (Finset.mem_product.1 ht).1]

theorem sum_muP_edgeInd (p : ℝ) (e : Ed) :
    ∑ x : Fin L → Bool, muP p x * edgeInd G S e x
      = ∑ y : Fin L → Bool, muP p y * (if (G.game.left e, y) ∈ S then 1 else 0) := by
  let E : (Fin L → Bool) ≃ (Fin L → Bool) := Equiv.arrowCongr (G.perm e) (Equiv.refl Bool)
  have hE : ∀ x j, E x j = x ((G.perm e).symm j) := fun x j => by
    simp [E, Equiv.arrowCongr_apply]
  rw [← E.sum_comp (fun y => muP p y * (if (G.game.left e, y) ∈ S then (1 : ℝ) else 0))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : E x = fun j => x ((G.perm e).symm j) := funext (hE x)
  rw [h1, muP_pull]
  rfl

/-- **`w(S) = E_u E_{μ_p}[F_u]`.** -/
theorem vertexWeight_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    (aksGraph G h0 h1).vertexWeight S
      = ∑ u ∈ centres G, rightMass G.game u * ∑ x : Fin L → Bool, muP p x * centreFn G S u x := by
  set g : A → ℝ := fun v => ∑ y : Fin L → Bool, muP p y * (if (v, y) ∈ S then 1 else 0)
  have hR : ∑ u ∈ centres G, rightMass G.game u * ∑ x : Fin L → Bool, muP p x * centreFn G S u x
      = ∑ e ∈ G.game.edges, G.game.weight e * g (G.game.left e) := by
    have : ∀ u, rightMass G.game u * ∑ x : Fin L → Bool, muP p x * centreFn G S u x
        = ∑ e ∈ G.game.edges, rightMass G.game u * centreWeight G u e *
            ∑ x : Fin L → Bool, muP p x * edgeInd G S e x := by
      intro u
      unfold centreFn
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
      ring
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_mul, sum_mass_centreWeight G he, sum_muP_edgeInd]
  have hL : (aksGraph G h0 h1).vertexWeight S = ∑ v, leftMass G.game v * g v := by
    unfold WGraph.vertexWeight
    have hS : ∑ a ∈ S, (aksGraph G h0 h1).vw a
        = ∑ a, if a ∈ S then (aksGraph G h0 h1).vw a else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hS, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show (if (v, x) ∈ S then leftMass G.game v * muP p x else 0) = _
    split_ifs <;> ring
  rw [hR, hL]
  unfold leftMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Plumbing

/-! ## The averaging step (convexity of `Λ`) -/

/-- **Jensen with a bad set.**  If `s_u ≥ Λ(μ_u) - η` off a set `Bad` and `s_u ≥ 0` on it, then
`E_u[s_u] ≥ Λ(β) - η - m(Bad)` whenever `β ≤ E_u[μ_u]`. -/
theorem average_ge_aksLambda {ι : Type*} (U : Finset ι) (m μ sv : ι → ℝ) (Bad : Finset ι)
    {r β η : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hη : 0 ≤ η) (hm : ∀ u ∈ U, 0 ≤ m u) (hm1 : ∑ u ∈ U, m u = 1)
    (hμ : ∀ u ∈ U, 0 ≤ μ u ∧ μ u ≤ 1) (hβ0 : 0 ≤ β) (hβ : β ≤ ∑ u ∈ U, m u * μ u)
    (hgood : ∀ u ∈ U, u ∉ Bad → aksLambda r (μ u) - η ≤ sv u)
    (hbad : ∀ u ∈ U, u ∈ Bad → 0 ≤ sv u) :
    aksLambda r β - η - ∑ u ∈ U.filter (· ∈ Bad), m u ≤ ∑ u ∈ U, m u * sv u := by
  have hsum1 : ∑ u ∈ U, m u * μ u ≤ 1 := by
    calc ∑ u ∈ U, m u * μ u ≤ ∑ u ∈ U, m u :=
          Finset.sum_le_sum fun u hu => mul_le_of_le_one_right (hm u hu) (hμ u hu).2
      _ = 1 := hm1
  -- Jensen
  have hJ : aksLambda r (∑ u ∈ U, m u * μ u) ≤ ∑ u ∈ U, m u * aksLambda r (μ u) := by
    have := (aksLambda_convexOn hr0 hr1).map_sum_le hm hm1 (fun u hu => ⟨(hμ u hu).1, (hμ u hu).2⟩)
    simpa [smul_eq_mul] using this
  have hmono : aksLambda r β ≤ aksLambda r (∑ u ∈ U, m u * μ u) :=
    aksLambda_mono hr0 hr1 hβ0 hβ hsum1
  -- pointwise
  have hpt : ∀ u ∈ U, m u * aksLambda r (μ u) - m u * η - (if u ∈ Bad then m u else 0)
      ≤ m u * sv u := by
    intro u hu
    have hΛ := aksLambda_mem_Icc hr0 hr1 (hμ u hu).1 (hμ u hu).2
    by_cases hb : u ∈ Bad
    · rw [if_pos hb]
      have := hbad u hu hb
      have h1 : 0 ≤ m u * (1 - aksLambda r (μ u) + η) :=
        mul_nonneg (hm u hu) (by linarith [hΛ.2])
      nlinarith [hm u hu, mul_nonneg (hm u hu) this]
    · rw [if_neg hb]
      have := hgood u hu hb
      nlinarith [hm u hu]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hm1, one_mul,
    ← Finset.sum_filter] at hsum
  linarith

/-! ## The endpoints `p = 0` and `p = 1/2` -/

section Endpoints

variable {L : ℕ} (F : (Fin L → Bool) → ℝ)

theorem stab_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    0 ≤ ∑ z : Fin L → Bool × Bool, zWeight p z * (F (fun i => (z i).1) * F (fun i => (z i).2)) :=
  Finset.sum_nonneg fun z _ =>
    mul_nonneg (zWeight_nonneg h0 h1 z) (mul_nonneg (hF _).1 (hF _).1)

/-- `E[F(x)F(y)] ≥ 2 E[F] - 1` for any coupling with `μ_p` marginals. -/
theorem stab_ge_two_mul_sub_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    2 * (∑ x : Fin L → Bool, muP p x * F x) - 1
      ≤ ∑ z : Fin L → Bool × Bool, zWeight p z * (F (fun i => (z i).1) * F (fun i => (z i).2)) := by
  have hpt : ∀ z : Fin L → Bool × Bool,
      zWeight p z * (F (fun i => (z i).1) + F (fun i => (z i).2) - 1)
        ≤ zWeight p z * (F (fun i => (z i).1) * F (fun i => (z i).2)) := by
    intro z
    refine mul_le_mul_of_nonneg_left ?_ (zWeight_nonneg h0 h1 z)
    nlinarith [hF (fun i => (z i).1), hF (fun i => (z i).2)]
  have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
  have e : ∑ z : Fin L → Bool × Bool,
      zWeight p z * (F (fun i => (z i).1) + F (fun i => (z i).2) - 1)
      = (∑ z : Fin L → Bool × Bool, zWeight p z * F (fun i => (z i).1))
        + (∑ z : Fin L → Bool × Bool, zWeight p z * F (fun i => (z i).2))
        - ∑ z : Fin L → Bool × Bool, zWeight p z := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, sum_zWeight_left, sum_zWeight_right, sum_zWeight] at h
  linarith

/-- At `p = 0` the two strings coincide: `E[F(x)F(y)] = E[F²] ≥ E[F]²`. -/
theorem stab_ge_sq_zero :
    (∑ x : Fin L → Bool, muP 0 x * F x) ^ 2
      ≤ ∑ z : Fin L → Bool × Bool, zWeight 0 z * (F (fun i => (z i).1) * F (fun i => (z i).2)) := by
  have hdiag : ∀ z : Fin L → Bool × Bool,
      zWeight 0 z * (F (fun i => (z i).1) * F (fun i => (z i).2))
        = zWeight 0 z * (F (fun i => (z i).1) * F (fun i => (z i).1)) := by
    intro z
    by_cases h : ∀ i, (z i).1 = (z i).2
    · have : (fun i => (z i).2) = fun i => (z i).1 := funext fun i => (h i).symm
      rw [this]
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      have hz : zWeight 0 z = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        unfold pairWeight
        rcases hz : z i with ⟨a, b⟩
        rw [hz] at hi
        cases a <;> cases b <;> simp_all
      rw [hz, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun z _ => hdiag z, sum_zWeight_left 0 (fun x => F x * F x)]
  have hc := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le
    (t := Finset.univ) (w := fun x : Fin L → Bool => muP 0 x) (p := F)
    (fun x _ => muP_nonneg le_rfl (by norm_num) x) (sum_muP L 0) (fun x _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hc
  refine hc.trans (le_of_eq (Finset.sum_congr rfl fun x _ => by ring))

/-- **At `p ∈ {0, 1/2}` every centre is good with error `0`.** -/
theorem aksLambda_le_stab_of_extreme {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2)
    (hp : p = 0 ∨ p = 1 / 2) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    aksLambda (p / (1 - p)) (∑ x : Fin L → Bool, muP p x * F x)
      ≤ ∑ z : Fin L → Bool × Bool, zWeight p z * (F (fun i => (z i).1) * F (fun i => (z i).2)) := by
  have hμ0 : 0 ≤ ∑ x : Fin L → Bool, muP p x * F x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (muP_nonneg h0 h1 x) (hF x).1
  have hμ1 : ∑ x : Fin L → Bool, muP p x * F x ≤ 1 := by
    calc ∑ x : Fin L → Bool, muP p x * F x ≤ ∑ x : Fin L → Bool, muP p x :=
          Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (muP_nonneg h0 h1 x) (hF x).2
      _ = 1 := sum_muP L p
  rcases hp with rfl | rfl
  · have hr : (0 : ℝ) / (1 - 0) = 0 := by norm_num
    rw [hr]
    show Invariance.Mossel.stabThrMin₂ 0 _ _ ≤ _
    rw [Invariance.Mossel.stabThrMin₂_zero ⟨hμ0, hμ1⟩ ⟨hμ0, hμ1⟩, ← sq]
    exact stab_ge_sq_zero F
  · have hr : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [hr]
    show Invariance.Mossel.stabThrMin₂ 1 _ _ ≤ _
    rw [Invariance.Mossel.stabThrMin₂_one _ _ ⟨hμ0, hμ1⟩ ⟨hμ0, hμ1⟩]
    refine max_le (stab_nonneg F h0 h1 hF) ?_
    have := stab_ge_two_mul_sub_one F h0 h1 hF
    linarith

end Endpoints

/-! ## Decoding the influential centres -/

section Decode

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)
variable (S : Finset (A × (Fin L → Bool)))

/-- The indicator `1_S(v, ·)` of the slice of `S` at the left vertex `v`. -/
def aksSlice (v : A) (y : Fin L → Bool) : ℝ := if (v, y) ∈ S then 1 else 0

theorem aksSlice_mem (v : A) (y : Fin L → Bool) : 0 ≤ aksSlice S v y ∧ aksSlice S v y ≤ 1 := by
  unfold aksSlice; split_ifs <;> norm_num

theorem edgeInd_eq_aksSlice (e : Ed) (x : Fin L → Bool) :
    edgeInd G S e x = aksSlice S (G.game.left e) (fun j => x ((G.perm e).symm j)) := rfl

/-- Left lists: the coordinates of `1_S(v, ·)` of degree-`≤ d` influence `> τ/2`. -/
def leftList (p : ℝ) (d : ℕ) (τ : ℝ) (v : A) : Finset (Fin L) := pbHigh p d (τ / 2) (aksSlice S v)

/-- Right lists: the coordinates of `F_u` of degree-`≤ d` influence `> τ` (empty when `u` is not a
centre). -/
def rightList (p : ℝ) (d : ℕ) (τ : ℝ) (u : B) : Finset (Fin L) :=
  if u ∈ centres G then pbHigh p d τ (centreFn G S u) else ∅

/-- The bad centres: some coordinate of `F_u` has influence `> τ`. -/
def badCentres (p : ℝ) (d : ℕ) (τ : ℝ) : Finset B :=
  (centres G).filter fun u => (pbHigh p d τ (centreFn G S u)).Nonempty

/-- The indicator that the edge `e` is list-good: some coordinate in the right list of its centre
is mapped by `perm e` into the left list of its left endpoint. -/
def goodInd (p : ℝ) (d : ℕ) (τ : ℝ) (e : Ed) : ℝ :=
  if ∃ i ∈ rightList G S p d τ (G.game.right e), G.perm e i ∈ leftList S p d τ (G.game.left e)
  then 1 else 0

/-- At a bad centre, the list-good edges carry conditional weight `≥ 2τ`. -/
theorem two_mul_le_centreWeight_good {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (d : ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) {u : B} (hu : u ∈ badCentres G S p d τ) :
    2 * τ ≤ ∑ e ∈ G.game.edges, centreWeight G u e * goodInd G S p d τ e := by
  obtain ⟨huc, i, hi⟩ := Finset.mem_filter.1 hu
  rw [mem_pbHigh] at hi
  set X : Ed → ℝ := fun e => pbInf p d (aksSlice S (G.game.left e)) (G.perm e i)
  have hX : ∀ e, 0 ≤ X e ∧ X e ≤ 1 / 4 := fun e =>
    ⟨pbInf_nonneg _ _ _ _, pbInf_le_quarter hp0 hp1 d _ (aksSlice_mem S _) _⟩
  -- convexity and the permutation rule
  have hconv : pbInf p d (centreFn G S u) i ≤ ∑ e ∈ G.game.edges, centreWeight G u e * X e := by
    have h := pbInf_sum_le p d G.game.edges (centreWeight G u) (fun e he => centreWeight_nonneg G u he)
      (sum_centreWeight G huc) (fun e => edgeInd G S e) i
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rfl
    · refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      show pbInf p d (fun x => aksSlice S (G.game.left e) (fun j => x ((G.perm e).symm j))) i = _
      exact pbInf_pull p d (G.perm e) _ i
  -- Markov
  have hgood : ∀ e ∈ G.game.edges, centreWeight G u e * X e
      ≤ centreWeight G u e * ((1 / 4) * goodInd G S p d τ e + τ / 2) := by
    intro e he
    by_cases hcw : G.game.right e = u
    · refine mul_le_mul_of_nonneg_left ?_ (centreWeight_nonneg G u he)
      by_cases hτX : τ / 2 < X e
      · have hg : goodInd G S p d τ e = 1 := by
          unfold goodInd
          rw [if_pos ⟨i, by unfold rightList; rw [hcw, if_pos huc]; exact mem_pbHigh.2 hi,
            by unfold leftList; exact mem_pbHigh.2 hτX⟩]
        rw [hg]
        linarith [(hX e).2]
      · have hg0 : 0 ≤ goodInd G S p d τ e := by unfold goodInd; split_ifs <;> norm_num
        linarith [hg0]
    · have h0 : centreWeight G u e = 0 := by unfold centreWeight; rw [if_neg hcw]
      rw [h0, zero_mul, zero_mul]
  have hsum := Finset.sum_le_sum hgood
  rw [Finset.sum_congr rfl fun e _ => mul_add (centreWeight G u e) _ _, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_centreWeight G huc, one_mul] at hsum
  have e2 : ∑ e ∈ G.game.edges, centreWeight G u e * ((1 / 4) * goodInd G S p d τ e)
      = (1 / 4) * ∑ e ∈ G.game.edges, centreWeight G u e * goodInd G S p d τ e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [e2] at hsum
  linarith

theorem goodInd_nonneg (p : ℝ) (d : ℕ) (τ : ℝ) (e : Ed) : 0 ≤ goodInd G S p d τ e := by
  unfold goodInd; split_ifs <;> norm_num

/-- **The list-good mass is at least `2τ` times the mass of the bad centres.** -/
theorem listGoodMass_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    2 * τ * ∑ u ∈ badCentres G S p d τ, rightMass G.game u
      ≤ Decoding.listGoodMass G (leftList S p d τ) (rightList G S p d τ) := by
  have hL : Decoding.listGoodMass G (leftList S p d τ) (rightList G S p d τ)
      = ∑ u ∈ centres G, rightMass G.game u *
          ∑ e ∈ G.game.edges, centreWeight G u e * goodInd G S p d τ e := by
    unfold Decoding.listGoodMass
    have : ∀ e ∈ G.game.edges, (if ∃ i ∈ rightList G S p d τ (G.game.right e),
        G.perm e i ∈ leftList S p d τ (G.game.left e) then G.game.weight e else 0)
        = ∑ u ∈ centres G, rightMass G.game u * centreWeight G u e * goodInd G S p d τ e := by
      intro e he
      rw [← Finset.sum_mul, sum_mass_centreWeight G he]
      unfold goodInd
      split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hL, Finset.mul_sum]
  have hsub : badCentres G S p d τ ⊆ centres G := Finset.filter_subset _ _
  calc ∑ u ∈ badCentres G S p d τ, 2 * τ * rightMass G.game u
      ≤ ∑ u ∈ badCentres G S p d τ, rightMass G.game u *
          ∑ e ∈ G.game.edges, centreWeight G u e * goodInd G S p d τ e :=
        Finset.sum_le_sum fun u hu => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (two_mul_le_centreWeight_good G S hp0 hp1 d hτ hu)
            (rightMass_nonneg _ _)
    _ ≤ ∑ u ∈ centres G, rightMass G.game u *
          ∑ e ∈ G.game.edges, centreWeight G u e * goodInd G S p d τ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
          mul_nonneg (rightMass_nonneg _ _) (Finset.sum_nonneg fun e he =>
            mul_nonneg (centreWeight_nonneg G u he) (goodInd_nonneg G S p d τ e))

theorem card_leftList_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (v : A) : (leftList S p d τ v).card ≤ max 1 ⌊(d : ℝ) / (τ / 2)⌋₊ :=
  le_trans (Nat.le_floor (card_pbHigh_le hp0 hp1 d (half_pos hτ) _ (aksSlice_mem S v)))
    (le_max_right _ _)

theorem card_rightList_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (u : B) : (rightList G S p d τ u).card ≤ max 1 ⌊(d : ℝ) / τ⌋₊ := by
  unfold rightList
  split_ifs with hu
  · exact le_trans (Nat.le_floor (card_pbHigh_le hp0 hp1 d hτ _ (centreFn_mem G S hu)))
      (le_max_right _ _)
  · simp

end Decode


/-! ## Soundness -/

section Main

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)
variable (S : Finset (A × (Fin L → Bool)))

/-- The mean of `F_u` under `μ_p`. -/
def centreMean (p : ℝ) (u : B) : ℝ := ∑ x : Fin L → Bool, muP p x * centreFn G S u x

/-- The `𝒟_p` stability of `F_u`. -/
def centreStab (p : ℝ) (u : B) : ℝ :=
  ∑ z : Fin L → Bool × Bool, zWeight p z *
    (centreFn G S u (fun i => (z i).1) * centreFn G S u (fun i => (z i).2))

theorem centreMean_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {u : B} (hu : u ∈ centres G) :
    0 ≤ centreMean G S p u ∧ centreMean G S p u ≤ 1 := by
  unfold centreMean
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (muP_nonneg h0 h1 x) (centreFn_mem G S hu x).1
  · calc ∑ x : Fin L → Bool, muP p x * centreFn G S u x ≤ ∑ x : Fin L → Bool, muP p x :=
          Finset.sum_le_sum fun x _ =>
            mul_le_of_le_one_right (muP_nonneg h0 h1 x) (centreFn_mem G S hu x).2
      _ = 1 := sum_muP L p

/-- **The averaging step on the AKS graph.**  If `β ≤ w(S)` and every centre outside `Bad`
satisfies `Λ(μ_u) - η ≤ E_{𝒟_p}[F_u F_u]`, then `w(S, S) ≥ Λ(β) - η - m(Bad)`. -/
theorem aksLambda_sub_le_edgeWeightWithin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {β η : ℝ}
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ : β ≤ (aksGraph G h0 h1).vertexWeight S) (Bad : Finset B)
    (hgood : ∀ u ∈ centres G, u ∉ Bad →
      aksLambda (p / (1 - p)) (centreMean G S p u) - η ≤ centreStab G S p u) :
    aksLambda (p / (1 - p)) β - η - ∑ u ∈ (centres G).filter (· ∈ Bad), rightMass G.game u
      ≤ (aksGraph G h0 h1).edgeWeightWithin S := by
  have hq : 0 < 1 - p := by linarith
  have hr0 : 0 ≤ p / (1 - p) := div_nonneg h0 hq.le
  have hr1 : p / (1 - p) ≤ 1 := by rw [div_le_one hq]; linarith
  rw [vertexWeight_eq G S h0 h1] at hβ
  rw [edgeWeightWithin_eq G S h0 h1]
  exact average_ge_aksLambda (centres G) (rightMass G.game) (centreMean G S p)
    (centreStab G S p) Bad hr0 hr1 hη (fun u _ => rightMass_nonneg _ _) (sum_centres_mass G)
    (fun u hu => centreMean_mem G S h0 h1 hu) hβ0 hβ hgood
    (fun u hu _ => Finset.sum_nonneg fun z _ => mul_nonneg (zWeight_nonneg h0 h1 z)
      (mul_nonneg (centreFn_mem G S hu _).1 (centreFn_mem G S hu _).1))

end Main

/-- **AKS soundness at the endpoints `p ∈ {0, 1/2}`**: no Unique Games hypothesis is needed. -/
theorem aksSoundness_extreme {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (hp : p = 0 ∨ p = 1 / 2)
    {ε : ℝ} (hε : 0 ≤ ε) : AKSSoundness p h0 h1 ε := by
  refine ⟨1, one_pos, fun A B Ed _ L G _ β hβ0 hβ1 S hS => ?_⟩
  rw [aksGamma_eq_aksLambda h0 h1 hβ0 hβ1]
  have h := aksLambda_sub_le_edgeWeightWithin G S h0 h1 le_rfl hβ0 hS ∅
    (fun u hu _ => by
      have := aksLambda_le_stab_of_extreme (centreFn G S u) h0 h1 hp (centreFn_mem G S hu)
      unfold centreMean centreStab; linarith)
  have he : (centres G).filter (· ∈ (∅ : Finset B)) = ∅ := by ext; simp
  rw [he, Finset.sum_empty] at h
  linarith

/-- **AKS soundness for `0 < p < 1/2`**, from majority is stablest (`aks_mist`) and list decoding,
for `ε > 0`. -/
theorem aksSoundness_interior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    AKSSoundness p hp0.le hp1.le ε := by
  have h0 := hp0.le
  have h1 := hp1.le
  obtain ⟨τ, hτ, d, hmist⟩ := aks_mist hp0 hp1 (half_pos hε)
  set KA : ℕ := max 1 ⌊(d : ℝ) / (τ / 2)⌋₊
  set KB : ℕ := max 1 ⌊(d : ℝ) / τ⌋₊
  have hKA : (0 : ℝ) < KA := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKB : (0 : ℝ) < KB := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨τ * ε / ((KA : ℝ) * KB), by positivity, fun A B Ed _ L G hval β hβ0 hβ1 S hS => ?_⟩
  rw [aksGamma_eq_aksLambda h0 h1 hβ0 hβ1]
  by_contra hlt
  push_neg at hlt
  -- every centre without an influential coordinate is good with error `ε/2`
  have hcore := aksLambda_sub_le_edgeWeightWithin G S h0 h1 (half_pos hε).le hβ0 hS
    (badCentres G S p d τ) (fun u hu hnb => by
      have hlow : ∀ i, pbInf p d (centreFn G S u) i ≤ τ := by
        intro i
        by_contra hi
        push_neg at hi
        exact hnb (Finset.mem_filter.2 ⟨hu, i, mem_pbHigh.2 hi⟩)
      exact hmist L (centreFn G S u) (centreFn_mem G S hu) hlow)
  have hfilter : (centres G).filter (· ∈ badCentres G S p d τ) = badCentres G S p d τ := by
    ext u
    simp only [Finset.mem_filter, badCentres]
    tauto
  rw [hfilter] at hcore
  have hbad : ε / 2 < ∑ u ∈ badCentres G S p d τ, rightMass G.game u := by linarith
  -- decode
  have hlg := listGoodMass_ge G S hp0 h1 d hτ.le
  have hpos : 0 < Decoding.listGoodMass G (leftList S p d τ) (rightList G S p d τ) := by
    nlinarith
  obtain ⟨c, hc⟩ := Decoding.exists_labeling_of_lists G (leftList S p d τ)
    (rightList G S p d τ) (card_leftList_le S hp0 h1 d hτ) (card_rightList_le G S hp0 h1 d hτ)
    hpos
  have hv := hval c
  change Decoding.listGoodMass G (leftList S p d τ) (rightList G S p d τ) / ((KA : ℝ) * KB)
    ≤ G.val c at hc
  have hK : (0 : ℝ) < (KA : ℝ) * KB := mul_pos hKA hKB
  have : τ * ε < Decoding.listGoodMass G (leftList S p d τ) (rightList G S p d τ) := by
    nlinarith
  have : τ * ε / ((KA : ℝ) * KB)
      < Decoding.listGoodMass G (leftList S p d τ) (rightList G S p d τ) / ((KA : ℝ) * KB) :=
    div_lt_div_of_pos_right this hK
  linarith

/-- **Lemma 4.4 (soundness; Theorem 3.1 of Austrin–Khot–Safra).**  For every `p ∈ [0, 1/2]` and
`ε > 0`, the corrected statement `AKSSoundness p h0 h1 ε` holds (`ERRATA.md` E117). -/
theorem aksSoundness_holds {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    AKSSoundness p h0 h1 ε := by
  rcases eq_or_lt_of_le h0 with hp | hp0
  · exact aksSoundness_extreme h0 h1 (Or.inl hp.symm) hε.le
  rcases eq_or_lt_of_le h1 with hp | hp1
  · exact aksSoundness_extreme h0 h1 (Or.inr hp) hε.le
  exact aksSoundness_interior hp0 hp1 hε

/-- **Theorem 4.1** (`theorem_4_1` with the soundness lemma discharged by `aksSoundness_holds`).
For `p ∈ [0, 1/2]` and `ε > 0` there is `δ > 0` such that for every Unique Games instance `G`:
a labeling of strong value at least `s` gives an independent set of weight `≥ s p` in the AKS
graph, and if every labeling has value `≤ δ`, the AKS graph is `(β, Γ_{-p/(1-p)}(β) - ε)`-dense
for every `β ∈ [0, 1]`. -/
theorem theorem_4_1_unconditional {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
      (∀ (c : G.Labeling) (s : ℝ), s ≤ G.sval c →
        ∃ I : Finset (A × (Fin L → Bool)), (aksGraph G h0 h1).IsIndependent I ∧
          s * p ≤ (aksGraph G h0 h1).vertexWeight I) ∧
      ((∀ c : G.Labeling, G.val c ≤ δ) →
        ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          (aksGraph G h0 h1).IsDense β (aksGamma p β - ε)) :=
  theorem_4_1 h0 h1 (aksSoundness_holds h0 h1 hε)

end Hardness.BhangaleKhot.IndependentSet
