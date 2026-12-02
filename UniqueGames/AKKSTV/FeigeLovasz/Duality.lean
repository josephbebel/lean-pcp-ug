import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Chebyshev

/-!
# Conic duality tools for the Feige–Lovász relaxation

A Slater-type separation lemma (`exists_dual_functional`) proved from the geometric Hahn–Banach
theorem, together with the open convex cone of positive-definite square arrays (`posCone`), the
identification of linear functionals on arrays with entrywise pairings (`exists_pairing`), and
Gram-vector realizations of positive semidefinite arrays (`exists_gram`).  These are used in
`UniqueGames.AKKSTV.FeigeLovasz.StrongDuality` to prove strong duality for the Feige–Lovász
semidefinite program; nothing here mentions unique games.
-/

namespace UniqueGames.AKKSTV.FL

open scoped BigOperators InnerProductSpace

noncomputable section

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Slater-type duality.**  If `P` is an open convex cone, `K` is convex, `K` meets `P`, and a
continuous linear functional `ℓ` is bounded by `t` on `K ∩ P`, then there is a continuous linear
`ψ`, nonnegative on `P`, with `ℓ + ψ ≤ t` on all of `K`. -/
theorem exists_dual_functional (P K : Set E) (hPo : IsOpen P) (hPc : Convex ℝ P)
    (hPcone : ∀ w ∈ P, ∀ c : ℝ, 0 < c → c • w ∈ P) (hK : Convex ℝ K)
    (x0 : E) (hx0K : x0 ∈ K) (hx0P : x0 ∈ P) (ℓ : E →L[ℝ] ℝ) (t : ℝ)
    (h : ∀ X ∈ K, X ∈ P → ℓ X ≤ t) :
    ∃ ψ : E →L[ℝ] ℝ, (∀ w ∈ P, 0 ≤ ψ w) ∧ ∀ X ∈ K, ℓ X + ψ X ≤ t := by
  let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod ℓ
  let s : Set (E × ℝ) := P ×ˢ Set.Ioi t
  let T : Set (E × ℝ) := L '' K
  have hs1 : Convex ℝ s := hPc.prod (convex_Ioi t)
  have hs2 : IsOpen s := hPo.prod isOpen_Ioi
  have hT : Convex ℝ T := hK.is_linear_image L.toLinearMap.isLinear
  have hdisj : Disjoint s T := by
    rw [Set.disjoint_left]
    rintro ⟨W, r⟩ ⟨hW, hr⟩ ⟨X, hX, hXe⟩
    have h1 : X = W := congrArg Prod.fst hXe
    have h2 : ℓ X = r := congrArg Prod.snd hXe
    subst h1
    have := h X hX hW
    have hr' : t < r := hr
    linarith
  obtain ⟨f, u, hfs, hfT⟩ := geometric_hahn_banach_open hs1 hs2 hT hdisj
  let ψ' : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let κ : ℝ := f (0, 1)
  have hf : ∀ (W : E) (r : ℝ), f (W, r) = ψ' W + r * κ := by
    intro W r
    have : (W, r) = (W, (0 : ℝ)) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul]
    simp [ψ', κ, smul_eq_mul]
  have hsl : ∀ W ∈ P, ∀ r > t, ψ' W + r * κ < u := by
    intro W hW r hr
    rw [← hf]
    exact hfs _ ⟨hW, hr⟩
  have hTl : ∀ X ∈ K, u ≤ ψ' X + ℓ X * κ := by
    intro X hX
    rw [← hf]
    exact hfT _ ⟨X, hX, rfl⟩
  have hℓ0 : ℓ x0 ≤ t := h x0 hx0K hx0P
  have hκ : κ < 0 := by
    have h1 := hsl x0 hx0P (t + 1) (by linarith)
    have h2 := hTl x0 hx0K
    nlinarith
  -- `ψ'` is nonpositive on `P`
  have hψnp : ∀ w ∈ P, ψ' w ≤ 0 := by
    intro w hw
    by_contra hpos
    push Not at hpos
    have hbound : ∀ c : ℝ, 0 < c → c * ψ' w + (t + 1) * κ < u := by
      intro c hc
      have := hsl (c • w) (hPcone w hw c hc) (t + 1) (by linarith)
      simpa [map_smul, smul_eq_mul] using this
    set c : ℝ := (|u| + |(t + 1) * κ| + 1) / ψ' w with hc
    have hcpos : 0 < c := by positivity
    have := hbound c hcpos
    have hcw : c * ψ' w = |u| + |(t + 1) * κ| + 1 := by
      rw [hc]; field_simp
    rw [hcw] at this
    have h1 := neg_abs_le u
    have h2 := neg_abs_le ((t + 1) * κ)
    have h3 := le_abs_self u
    linarith [abs_nonneg u, abs_nonneg ((t + 1) * κ)]
  -- the lower bound `u ≥ t κ`
  have hu : t * κ ≤ u := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hκpos : 0 < -κ := by linarith
    set c : ℝ := ε / (2 * (|ψ' x0| + 1)) with hc
    set η : ℝ := ε / (2 * (-κ)) with hη
    have hcpos : 0 < c := by positivity
    have hηpos : 0 < η := by positivity
    have h1 := hsl (c • x0) (hPcone x0 hx0P c hcpos) (t + η) (by linarith)
    rw [map_smul, smul_eq_mul] at h1
    have hκne : κ ≠ 0 := hκ.ne
    have h2 : η * κ = -(ε / 2) := by
      rw [hη]; field_simp
    have h3 : c * ψ' x0 ≥ -(ε / 2) := by
      have hab : |ψ' x0| < |ψ' x0| + 1 := by linarith
      have : c * |ψ' x0| ≤ ε / 2 := by
        rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (ψ' x0)]
      have h4 := neg_abs_le (ψ' x0)
      nlinarith [abs_nonneg (ψ' x0)]
    nlinarith
  refine ⟨(κ⁻¹) • ψ', ?_, ?_⟩
  · intro w hw
    have := hψnp w hw
    simp only [smul_apply, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hκ.le) this
  · intro X hX
    have h1 := hTl X hX
    simp only [smul_apply, smul_eq_mul]
    have h2 : ψ' X + ℓ X * κ ≥ t * κ := le_trans hu h1
    have hκne : κ ≠ 0 := hκ.ne
    have h3 : κ⁻¹ * ψ' X + ℓ X ≤ t := by
      have : κ⁻¹ * (ψ' X + ℓ X * κ) ≤ κ⁻¹ * (t * κ) :=
        mul_le_mul_of_nonpos_left h2 (inv_nonpos.mpr hκ.le)
      have e1 : κ⁻¹ * (ψ' X + ℓ X * κ) = κ⁻¹ * ψ' X + ℓ X := by
        field_simp
      have e2 : κ⁻¹ * (t * κ) = t := by field_simp
      linarith
    linarith

end Abstract

section Arrays

variable {U : Type*} [Fintype U]

/-- Real square arrays indexed by a finite type, with the product (sup) norm. -/
abbrev Arr (U : Type*) := U → U → ℝ

/-- The quadratic form `v ↦ ∑ v_a X_ab v_b`. -/
def quad (v : U → ℝ) (X : Arr U) : ℝ := ∑ a, ∑ b, v a * X a b * v b

/-- The cone of uniformly positive-definite arrays: those `X` with `ε ∑ₐ vₐ² ≤ quad v X` for
some `ε > 0` and all `v`. -/
def posCone (U : Type*) [Fintype U] : Set (Arr U) :=
  {X | ∃ ε : ℝ, 0 < ε ∧ ∀ v : U → ℝ, ε * ∑ a, v a ^ 2 ≤ quad v X}

theorem quad_add (v : U → ℝ) (X Y : Arr U) : quad v (X + Y) = quad v X + quad v Y := by
  simp only [quad, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem quad_smul (v : U → ℝ) (c : ℝ) (X : Arr U) : quad v (c • X) = c * quad v X := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem posCone_convex : Convex ℝ (posCone U) := by
  intro X hX Y hY a b ha hb hab
  obtain ⟨e1, he1, h1⟩ := hX
  obtain ⟨e2, he2, h2⟩ := hY
  refine ⟨min e1 e2, lt_min he1 he2, fun v => ?_⟩
  rw [quad_add, quad_smul, quad_smul]
  have hs : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m1 : min e1 e2 * ∑ a, v a ^ 2 ≤ e1 * ∑ a, v a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hs
  have m2 : min e1 e2 * ∑ a, v a ^ 2 ≤ e2 * ∑ a, v a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hs
  have k1 := h1 v
  have k2 := h2 v
  have e : min e1 e2 * ∑ a, v a ^ 2 =
      a * (min e1 e2 * ∑ a, v a ^ 2) + b * (min e1 e2 * ∑ a, v a ^ 2) := by
    rw [← add_mul, hab, one_mul]
  have p1 := mul_le_mul_of_nonneg_left (m1.trans k1) ha
  have p2 := mul_le_mul_of_nonneg_left (m2.trans k2) hb
  linarith

theorem posCone_smul {X : Arr U} (hX : X ∈ posCone U) {c : ℝ} (hc : 0 < c) :
    c • X ∈ posCone U := by
  obtain ⟨e, he, h⟩ := hX
  refine ⟨c * e, mul_pos hc he, fun v => ?_⟩
  rw [quad_smul]
  have := mul_le_mul_of_nonneg_left (h v) hc.le
  linarith

theorem posCone_isOpen : IsOpen (posCone U) := by
  rw [Metric.isOpen_iff]
  intro X hX
  obtain ⟨e, he, h⟩ := hX
  set n : ℝ := (Fintype.card U : ℝ) + 1 with hn
  have hnpos : 0 < n := by positivity
  refine ⟨e / (2 * n), by positivity, fun Y hY => ?_⟩
  refine ⟨e / 2, by positivity, fun v => ?_⟩
  have hd : ∀ a b, |(Y - X) a b| ≤ e / (2 * n) := by
    intro a b
    have h1 : ‖Y - X‖ < e / (2 * n) := by
      rw [← dist_eq_norm]; exact hY
    have h2 : ‖(Y - X) a b‖ ≤ ‖Y - X‖ := by
      calc ‖(Y - X) a b‖ ≤ ‖(Y - X) a‖ := norm_le_pi_norm (Y - X) a |>.trans' (by exact le_refl _) |> fun _ => norm_le_pi_norm ((Y - X) a) b
        _ ≤ ‖Y - X‖ := norm_le_pi_norm (Y - X) a
    rw [← Real.norm_eq_abs]; linarith
  have hsplit : quad v Y = quad v X + quad v (Y - X) := by
    rw [← quad_add]; congr 1; abel
  have hdiff : -(e / (2 * n)) * (∑ a, |v a|) ^ 2 ≤ quad v (Y - X) := by
    have : |quad v (Y - X)| ≤ e / (2 * n) * (∑ a, |v a|) ^ 2 := by
      calc |quad v (Y - X)| ≤ ∑ a, ∑ b, |v a * (Y - X) a b * v b| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |v a| * (e / (2 * n)) * |v b| := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            have := hd a b
            have h0 := abs_nonneg (v a)
            have h0' := abs_nonneg (v b)
            nlinarith [mul_le_mul_of_nonneg_left this h0, mul_nonneg h0 h0']
        _ = e / (2 * n) * (∑ a, |v a|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
    have h2 := neg_abs_le (quad v (Y - X))
    linarith
  have hcs : (∑ a, |v a|) ^ 2 ≤ n * ∑ a, v a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset U)) (f := fun a => |v a|)
    simp only [sq_abs, Finset.card_univ] at this
    have hs : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hn]; nlinarith
  have hs : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : e / (2 * n) * (∑ a, |v a|) ^ 2 ≤ e / (2 * n) * (n * ∑ a, v a ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have h4 : e / (2 * n) * (n * ∑ a, v a ^ 2) = e / 2 * ∑ a, v a ^ 2 := by
    field_simp
  have h5 := h v
  rw [hsplit]
  have : -(e / (2 * n)) * (∑ a, |v a|) ^ 2 ≥ -(e / 2 * ∑ a, v a ^ 2) := by nlinarith
  linarith

/-- The pairing `X ↦ ∑ C_ab X_ab` as a continuous linear functional. -/
def pairing (C : Arr U) : Arr U →L[ℝ] ℝ :=
  ∑ a, ∑ b, C a b • ((ContinuousLinearMap.proj b : (U → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj a : Arr U →L[ℝ] (U → ℝ)))

theorem pairing_apply (C X : Arr U) : pairing C X = ∑ a, ∑ b, C a b * X a b := by
  simp [pairing]

/-- Every continuous linear functional on arrays is a pairing. -/
theorem exists_pairing (ψ : Arr U →L[ℝ] ℝ) [DecidableEq U] :
    ∃ Y : Arr U, ∀ X, ψ X = ∑ a, ∑ b, Y a b * X a b := by
  refine ⟨fun a b => ψ (Pi.single a (Pi.single b 1)), fun X => ?_⟩
  have hX : X = ∑ a, ∑ b, X a b • (Pi.single a (Pi.single b (1 : ℝ)) : Arr U) := by
    funext c d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [Pi.single_apply, ite_apply, mul_ite]
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A functional nonnegative on `posCone` has a nonnegative quadratic form. -/
theorem quad_nonneg_of_pairing [DecidableEq U] {Y : Arr U}
    (h : ∀ w ∈ posCone U, 0 ≤ ∑ a, ∑ b, Y a b * w a b) (v : U → ℝ) : 0 ≤ quad v Y := by
  have hε : ∀ ε : ℝ, 0 < ε → 0 ≤ quad v Y + ε * ∑ a, Y a a := by
    intro ε hε
    have hmem : (fun a b => v a * v b + (if a = b then ε else 0) : Arr U) ∈ posCone U := by
      refine ⟨ε, hε, fun u => ?_⟩
      have : quad u (fun a b => v a * v b + (if a = b then ε else 0) : Arr U) =
          (∑ a, u a * v a) ^ 2 + ε * ∑ a, u a ^ 2 := by
        simp only [quad]
        have e1 : ∀ a b, u a * (v a * v b + (if a = b then ε else 0)) * u b =
            (u a * v a) * (u b * v b) + (if a = b then ε * u a ^ 2 else 0) := by
          intro a b; split_ifs with h
          · subst h; ring
          · ring
        simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      rw [this]; nlinarith [sq_nonneg (∑ a, u a * v a)]
    have := h _ hmem
    have e2 : ∑ a, ∑ b, Y a b * (v a * v b + (if a = b then ε else 0)) =
        quad v Y + ε * ∑ a, Y a a := by
      simp only [quad, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [mul_comm]
    linarith
  by_contra hneg
  push Not at hneg
  set T : ℝ := ∑ a, Y a a
  have : 0 ≤ quad v Y + (-(quad v Y) / (2 * (|T| + 1))) * T := hε _ (by
    have : 0 < -(quad v Y) := by linarith
    positivity)
  have hT : (-(quad v Y) / (2 * (|T| + 1))) * T ≤ -(quad v Y) / 2 := by
    have h1 : (-(quad v Y) / (2 * (|T| + 1))) * T ≤ (-(quad v Y) / (2 * (|T| + 1))) * |T| :=
      mul_le_mul_of_nonneg_left (le_abs_self T) (by
        have : 0 < -(quad v Y) := by linarith
        positivity)
    have h2 : (-(quad v Y) / (2 * (|T| + 1))) * |T| ≤ -(quad v Y) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg T, neg_pos.mpr hneg]
    linarith
  linarith

/-- A symmetric array with nonnegative quadratic form is a Gram array: there are vectors in
`EuclideanSpace ℝ (Fin (card U))` whose pairwise inner products are its entries. -/
theorem exists_gram [DecidableEq U] (A : Arr U) (hsymm : ∀ a b, A a b = A b a)
    (hquad : ∀ v, 0 ≤ quad v A) :
    ∃ vec : U → EuclideanSpace ℝ (Fin (Fintype.card U)), ∀ a b, ⟪vec a, vec b⟫_ℝ = A a b := by
  open scoped MatrixOrder in
  have hpsd : (Matrix.of A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext a b; simp [Matrix.conjTranspose_apply, hsymm]
    · have := hquad x
      simp only [quad] at this
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
        using this
  open scoped MatrixOrder in
  have h0 : 0 ≤ (Matrix.of A) := hpsd.nonneg
  obtain ⟨S, hsa, hsq⟩ : ∃ S : Matrix U U ℝ, IsSelfAdjoint S ∧ S * S = Matrix.of A :=
    ⟨CFC.sqrt (Matrix.of A), CFC.sqrt_nonneg _ |>.isSelfAdjoint,
      CFC.sqrt_mul_sqrt_self _ h0⟩
  have hsymm' : ∀ i j, S i j = S j i := by
    intro i j
    have := congrFun (congrFun hsa.star_eq i) j
    simpa [Matrix.star_apply] using this.symm
  let e := Fintype.equivFin U
  refine ⟨fun a => WithLp.toLp 2 (fun k => S a (e.symm k)), fun a b => ?_⟩
  have : A a b = (S * S) a b := by rw [hsq]; rfl
  rw [this, Matrix.mul_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsymm' (e.symm k) b]; ring

end Arrays

end

end UniqueGames.AKKSTV.FL
