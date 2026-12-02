import Hardness.BhangaleKhot.Poly.UGView
import Hardness.BhangaleKhot.Poly.Target
import Hardness.BhangaleKhot.Poly.Rounding

/-!
# The Austrin–Khot–Safra graph as an explicit map on encoded games

This file writes the reduction of §4 of Bhangale–Khot, *UG-hardness to NP-hardness by Losing
Half*, which follows Austrin–Khot–Safra (AKS), *Inapproximability of Vertex Cover and Independent
Set in Bounded Degree Graphs*, as a function on encoded games. `aksMult p η L Q :
WeightedTupleInstance` (arity `2`) is the AKS graph `IndependentSet.aksGraph` of the unique game
`Q.toUG`, with natural-number multiplicities and without using choice:

* **vertices** `(v, x) ∈ Fin nA × {0,1}^L` at index `xc + 2^L · v`, where `xc = Σ_i x_i 2^i`
  (`vEquiv`, i.e. `finProdFinEquiv` after `finFunctionFinEquiv`); multiplicity
  `lm(v) · xNum(xc)` with `lm(v) = Σ_{left e = v} mult e` and `xNum(xc) = ∏_i (a or b - a)`
  for `p = a / b`.  These weights are exact: they are proportional to `leftMass v · μ_p(x)`.
* **constraints** `(e₁, e₂, z) ∈ Fin nE × Fin nE × ({0,1}²)^L` at index
  `zc + 4^L · e₂ + nE·4^L · e₁` (`cEquiv`), where the digit `zc / 4^i % 4 = d` of `z_i` codes
  `(d % 2, d / 2)`.  The exact weight `w(e₁) w(e₂) / marg(u) · ∏ 𝒟_p(z_i)` has the per-centre
  denominator `W · R(u) · b^L` (`num / den`), so it is rounded at precision
  `N = (⌈2/η⌉₊ + 1) · M + 1`, `M = nE² 4^L` the number of constraints:
  `cmult = N · num / den` (natural division, `Rounding.roundMult_frac`).  The total variation
  distance to the exact weights is at most `η`.
* the endpoints are `(left e₁, x ∘ (perm e₁)⁻¹)` and `(left e₂, y ∘ (perm e₂)⁻¹)` exactly as
  `IndependentSet.pull`, with `(perm e)⁻¹ j = firstB Q e j` computed from the table.

When `sA ≠ L`, `sB ≠ L` or `p ∉ [0, 1/2]`, the map returns `trivial 2`.
-/

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS BhangaleKhot BhangaleKhot.Poly BhangaleKhot.Poly.Apps

open scoped BigOperators

/-! ## Arithmetic of the parameter `p = a / b` -/

/-- The numerator `a` of `p` (as a natural). -/
def pa (p : ℚ) : ℕ := p.num.toNat

/-- The denominator `b` of `p`. -/
def pb (p : ℚ) : ℕ := p.den

/-- Digit `i` of a `z`-code (base `4`). -/
def zDig (zc i : ℕ) : ℕ := zc / 4 ^ i % 4

/-- Coordinate `s` (`false`: the `x` bit, `true`: the `y` bit) of a base-`4` digit. -/
def zBit (s : Bool) (d : ℕ) : ℕ := if s then d / 2 else d % 2

/-- `b · 𝒟_p` at a digit: `(1,1) ↦ 0`, `(0,0) ↦ b - 2a`, otherwise `a`. -/
def pairNum (p : ℚ) (d : ℕ) : ℕ := if d = 3 then 0 else if d = 0 then pb p - 2 * pa p else pa p

/-- `b^L · ∏_i 𝒟_p(z_i)` at a `z`-code. -/
def zNum (p : ℚ) (L zc : ℕ) : ℕ := ∏ i ∈ Finset.range L, pairNum p (zDig zc i)

/-- `b · μ_p` at a bit. -/
def bitNum (p : ℚ) (d : ℕ) : ℕ := if d = 1 then pa p else pb p - pa p

/-- `b^L · μ_p(x)` at an `x`-code. -/
def xNum (p : ℚ) (L xc : ℕ) : ℕ := ∏ i ∈ Finset.range L, bitNum p (xc / 2 ^ i % 2)

/-- The rounding constant `⌈2/η⌉₊ + 1`. -/
def cEta (η : ℚ) : ℕ := ⌈2 / η⌉₊ + 1

/-! ## Marginals of the encoded game -/

section Game

variable (Q : MultWeightedGame) (L : ℕ)

/-- Total multiplicity `W`. -/
def totW : ℕ := ∑ e, Q.mult e

/-- Left marginal multiplicity `lm(u)`: the total multiplicity of the edges with left endpoint
`u`. -/
def lm (u : ℕ) : ℕ := ∑ e, if Q.leftIdx e = u then Q.mult e else 0

/-- Right marginal multiplicity `R(u)`: the total multiplicity of the edges with right endpoint
`u`. -/
def rm (u : ℕ) : ℕ := ∑ e, if Q.rightIdx e = u then Q.mult e else 0

/-- The code of the pulled-back string `j ↦ z_{(perm e)⁻¹ j}` (coordinate `s`). -/
def vcode (e : Fin Q.nE) (zc : ℕ) (s : Bool) : ℕ :=
  ∑ j ∈ Finset.range L, zBit s (zDig zc (firstB Q e j)) * 2 ^ j

/-- Number of constraint indices `M = nE · (nE · 4^L)`. -/
def nCon : ℕ := Q.nE * (Q.nE * 4 ^ L)

theorem nE_mul_pos : 0 < Q.nE * 4 ^ L := Nat.mul_pos Q.nE_pos (by positivity)

theorem e1_lt (c : Fin (nCon Q L)) : c.val / (Q.nE * 4 ^ L) < Q.nE :=
  (Nat.div_lt_iff_lt_mul (nE_mul_pos Q L)).2 (by have := c.2; unfold nCon at this; linarith)

theorem e2_lt (c : ℕ) : c % (Q.nE * 4 ^ L) / 4 ^ L < Q.nE :=
  (Nat.div_lt_iff_lt_mul (by positivity)).2 (Nat.mod_lt _ (nE_mul_pos Q L))

/-- The first edge of a constraint index. -/
def e1Of (c : Fin (nCon Q L)) : Fin Q.nE := ⟨c.val / (Q.nE * 4 ^ L), e1_lt Q L c⟩

/-- The second edge of a constraint index. -/
def e2Of (c : Fin (nCon Q L)) : Fin Q.nE := ⟨c.val % (Q.nE * 4 ^ L) / 4 ^ L, e2_lt Q L c⟩

/-- The edge in slot `s`. -/
def eOf (c : Fin (nCon Q L)) (s : Bool) : Fin Q.nE := if s then e2Of Q L c else e1Of Q L c

/-- The `z`-code of a constraint index. -/
def zcOf (c : ℕ) : ℕ := c % 4 ^ L

/-- Vertex index of the endpoint in slot `s`. -/
def tupv (c : Fin (nCon Q L)) (s : Bool) : ℕ :=
  vcode Q L (eOf Q L c s) (zcOf L c) s + 2 ^ L * Q.leftIdx (eOf Q L c s)

/-- Numerator of the exact constraint weight. -/
def num (p : ℚ) (c : Fin (nCon Q L)) : ℕ :=
  Q.mult (e1Of Q L c) * Q.mult (e2Of Q L c) * zNum p L (zcOf L c) *
    (if Q.rightIdx (e1Of Q L c) = Q.rightIdx (e2Of Q L c) then 1 else 0)

/-- Denominator of the exact constraint weight: `W · R(centre) · b^L`. -/
def den (p : ℚ) (c : Fin (nCon Q L)) : ℕ :=
  totW Q * rm Q (Q.rightIdx (e1Of Q L c)) * pb p ^ L

/-- The rounding precision `N = cEta η · M + 1`. -/
def prec (η : ℚ) : ℕ := cEta η * nCon Q L + 1

/-- Rounded constraint multiplicity `⌊N · num / den⌋`. -/
def cmult (p η : ℚ) (c : Fin (nCon Q L)) : ℕ := prec Q L η * num Q L p c / den Q L p c

/-- Vertex multiplicity `lm(v) · xNum(xc)` at index `xc + 2^L · v`. -/
def vmult (p : ℚ) (v : Fin (Q.nA * 2 ^ L)) : ℕ := lm Q (v.val / 2 ^ L) * xNum p L (v.val % 2 ^ L)

end Game

/-! ## Codes -/

/-- `Fin 4 ≃ Bool × Bool`: digit `d ↦ (d % 2 = 1, d / 2 = 1)`. -/
def bb : Fin 4 ≃ Bool × Bool where
  toFun d := (decide (d.val % 2 = 1), decide (d.val / 2 = 1))
  invFun t := ⟨t.1.toNat + 2 * t.2.toNat, by rcases t with ⟨_ | _, _ | _⟩ <;> decide⟩
  left_inv d := by fin_cases d <;> rfl
  right_inv t := by rcases t with ⟨_ | _, _ | _⟩ <;> rfl

/-- `z`-codes: `z ↦ Σ_i d_i 4^i`, `d_i = bb⁻¹ (z i)`. -/
def zEquiv (L : ℕ) : (Fin L → Bool × Bool) ≃ Fin (4 ^ L) :=
  (Equiv.arrowCongr (Equiv.refl _) bb.symm).trans finFunctionFinEquiv

/-- `x`-codes: `x ↦ Σ_i x_i 2^i`. -/
def xEquiv (L : ℕ) : (Fin L → Bool) ≃ Fin (2 ^ L) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem finTwoEquiv_symm_val (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by
  cases b <;> rfl

theorem zDig_zEquiv {L : ℕ} (z : Fin L → Bool × Bool) (i : Fin L) :
    zDig (zEquiv L z) i = (bb.symm (z i)).val := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 4) (n := L) (zEquiv L z) i
  have h2 : finFunctionFinEquiv.symm (zEquiv L z) = fun i => bb.symm (z i) := by
    simp [zEquiv, Equiv.arrowCongr]
    rfl
  rw [h2] at h
  rw [h]; rfl

theorem zEquiv_symm_apply {L : ℕ} (zc : Fin (4 ^ L)) (i : Fin L) :
    (zEquiv L).symm zc i = bb ⟨zDig zc i, Nat.mod_lt _ (by norm_num)⟩ := by
  obtain ⟨z, rfl⟩ := (zEquiv L).surjective zc
  rw [Equiv.symm_apply_apply]
  have : (⟨zDig (zEquiv L z) i, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = bb.symm (z i) :=
    Fin.ext (zDig_zEquiv z i)
  rw [this, Equiv.apply_symm_apply]

theorem xbit_xEquiv {L : ℕ} (x : Fin L → Bool) (i : Fin L) :
    (xEquiv L x).val / 2 ^ (i : ℕ) % 2 = (x i).toNat := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := L) (xEquiv L x) i
  have h2 : finFunctionFinEquiv.symm (xEquiv L x) = fun i => finTwoEquiv.symm (x i) := by
    simp [xEquiv, Equiv.arrowCongr]
    rfl
  rw [h2] at h
  rw [← h, finTwoEquiv_symm_val]

theorem xEquiv_val {L : ℕ} (x : Fin L → Bool) :
    (xEquiv L x).val = ∑ i : Fin L, (x i).toNat * 2 ^ (i : ℕ) := by
  show (finFunctionFinEquiv _ : ℕ) = _
  rw [finFunctionFinEquiv_apply]
  simp [Equiv.arrowCongr, finTwoEquiv_symm_val]

/-! ## Vertex and constraint numbering -/

section Numbering

variable (Q : MultWeightedGame) (L : ℕ)

/-- Vertex numbering `(v, x) ↦ xc + 2^L · v`. -/
def vEquiv : Fin Q.nA × (Fin L → Bool) ≃ Fin (Q.nA * 2 ^ L) :=
  (Equiv.prodCongr (Equiv.refl _) (xEquiv L)).trans finProdFinEquiv

theorem vEquiv_val (a : Fin Q.nA × (Fin L → Bool)) :
    (vEquiv Q L a).val = (xEquiv L a.2).val + 2 ^ L * a.1.val := by
  simp [vEquiv]

theorem vEquiv_div (a : Fin Q.nA × (Fin L → Bool)) :
    (vEquiv Q L a).val / 2 ^ L = a.1.val := by
  rw [vEquiv_val, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (xEquiv L a.2).2,
    zero_add]

theorem vEquiv_mod (a : Fin Q.nA × (Fin L → Bool)) :
    (vEquiv Q L a).val % 2 ^ L = (xEquiv L a.2).val := by
  rw [vEquiv_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (xEquiv L a.2).2]

/-- Constraint numbering `(e₁, e₂, z) ↦ zc + 4^L · e₂ + nE · 4^L · e₁`. -/
def cEquiv : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool) ≃ Fin (nCon Q L) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) (zEquiv L)).trans finProdFinEquiv)).trans finProdFinEquiv

theorem cEquiv_val (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    (cEquiv Q L t).val = (zEquiv L t.2.2).val + 4 ^ L * t.2.1.val + Q.nE * 4 ^ L * t.1.val := by
  show ((finProdFinEquiv (t.1, finProdFinEquiv (t.2.1, zEquiv L t.2.2))) : ℕ) = _
  simp only [finProdFinEquiv_apply_val]

theorem e1Of_cEquiv (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    e1Of Q L (cEquiv Q L t) = t.1 := by
  apply Fin.ext
  simp only [e1Of]
  rw [cEquiv_val, Nat.add_mul_div_left _ _ (nE_mul_pos Q L)]
  have h1 := (zEquiv L t.2.2).2
  have h2 := t.2.1.2
  have : (zEquiv L t.2.2).val + 4 ^ L * t.2.1.val < Q.nE * 4 ^ L := by nlinarith
  rw [Nat.div_eq_of_lt this, zero_add]

theorem cEquiv_mod (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    (cEquiv Q L t).val % (Q.nE * 4 ^ L) = (zEquiv L t.2.2).val + 4 ^ L * t.2.1.val := by
  rw [cEquiv_val, Nat.add_mul_mod_self_left]
  have h1 := (zEquiv L t.2.2).2
  have h2 := t.2.1.2
  have : (zEquiv L t.2.2).val + 4 ^ L * t.2.1.val < Q.nE * 4 ^ L := by nlinarith
  exact Nat.mod_eq_of_lt this

theorem e2Of_cEquiv (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    e2Of Q L (cEquiv Q L t) = t.2.1 := by
  apply Fin.ext
  simp only [e2Of]
  rw [cEquiv_mod, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (zEquiv L t.2.2).2, zero_add]

theorem zcOf_cEquiv (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    zcOf L (cEquiv Q L t) = (zEquiv L t.2.2).val := by
  unfold zcOf
  rw [cEquiv_val, mul_comm Q.nE, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (zEquiv L t.2.2).2]

end Numbering

/-! ## Counting -/

section Counting

variable (Q : MultWeightedGame) (L : ℕ) (p : ℚ)

theorem sum_lm : ∑ u : Fin Q.nA, lm Q u = totW Q := by
  unfold lm totW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single (⟨Q.leftIdx e, Q.leftIdx_lt e⟩ : Fin Q.nA)]
  · simp
  · intro u _ hu
    rw [ite_eq_right_iff]
    intro h; exact absurd (Fin.ext h.symm) hu
  · simp

theorem xNum_xEquiv (x : Fin L → Bool) :
    xNum p L (xEquiv L x) = ∏ i : Fin L, bitNum p (x i).toNat := by
  unfold xNum
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [xbit_xEquiv]

theorem zNum_zEquiv (z : Fin L → Bool × Bool) :
    zNum p L (zEquiv L z) = ∏ i : Fin L, pairNum p (bb.symm (z i)).val := by
  unfold zNum
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [zDig_zEquiv]

theorem sum_prod_nat {T : Type*} [Fintype T] (f : T → ℕ) :
    ∑ z : Fin L → T, ∏ i, f (z i) = (∑ t, f t) ^ L := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset T)) (fun _ t => f t)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

theorem sum_xNum (hp : pa p ≤ pb p) :
    ∑ x : Fin L → Bool, xNum p L (xEquiv L x) = pb p ^ L := by
  simp_rw [xNum_xEquiv]
  rw [sum_prod_nat L (fun b : Bool => bitNum p b.toNat)]
  congr 1
  simp [bitNum]
  omega

theorem sum_zNum (hp : 2 * pa p ≤ pb p) :
    ∑ z : Fin L → Bool × Bool, zNum p L (zEquiv L z) = pb p ^ L := by
  simp_rw [zNum_zEquiv]
  rw [sum_prod_nat L (fun t : Bool × Bool => pairNum p (bb.symm t).val)]
  congr 1
  simp [pairNum, Fintype.sum_prod_type, bb]
  omega

theorem vmult_vEquiv (a : Fin Q.nA × (Fin L → Bool)) :
    vmult Q L p (vEquiv Q L a) = lm Q a.1 * xNum p L (xEquiv L a.2) := by
  unfold vmult
  rw [vEquiv_div, vEquiv_mod]

theorem sum_vmult (hp : pa p ≤ pb p) : ∑ v, vmult Q L p v = totW Q * pb p ^ L := by
  rw [← (vEquiv Q L).sum_comp, Fintype.sum_prod_type]
  simp_rw [vmult_vEquiv, ← Finset.mul_sum, sum_xNum L p hp, ← Finset.sum_mul, sum_lm]

end Counting

/-! ## The parameter `p` -/

section Param

variable (p : ℚ)

theorem pb_pos : 0 < pb p := p.den_pos

theorem pa_cast (hp : 0 ≤ p) : ((pa p : ℕ) : ℝ) = ((p.num : ℤ) : ℝ) := by
  unfold pa
  have : (0 : ℤ) ≤ p.num := Rat.num_nonneg.2 hp
  rw [← Int.cast_natCast, Int.toNat_of_nonneg this]

theorem p_eq (hp : 0 ≤ p) : (p : ℝ) = (pa p : ℝ) / (pb p : ℝ) := by
  rw [pa_cast p hp, pb]
  have h := Rat.num_div_den p
  have h' : ((p.num / p.den : ℚ) : ℝ) = (p : ℝ) := by rw [h]
  rw [← h']
  push_cast
  rfl

theorem two_pa_le (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : 2 * pa p ≤ pb p := by
  have hb : (0 : ℝ) < pb p := by exact_mod_cast pb_pos p
  have h1' : (p : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h1
    simpa using this
  rw [p_eq p h0, div_le_iff₀ hb] at h1'
  have : (2 * pa p : ℝ) ≤ pb p := by linarith
  exact_mod_cast this

theorem pa_le (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : pa p ≤ pb p := by
  have := two_pa_le p h0 h1; omega

theorem bitNum_div (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (b : Bool) :
    (bitNum p b.toNat : ℝ) / pb p = IndependentSet.bitWeight p b := by
  have hb : (0 : ℝ) < pb p := by exact_mod_cast pb_pos p
  have hle := pa_le p h0 h1
  cases b
  · simp only [bitNum, Bool.toNat_false, zero_ne_one, ite_false, IndependentSet.bitWeight,
      Bool.false_eq_true]
    rw [Nat.cast_sub hle, p_eq p h0]
    field_simp
  · simp only [bitNum, Bool.toNat_true, ite_true, IndependentSet.bitWeight]
    rw [p_eq p h0]

theorem pairNum_div (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (t : Bool × Bool) :
    (pairNum p (bb.symm t).val : ℝ) / pb p = IndependentSet.pairWeight p t := by
  have hb : (0 : ℝ) < pb p := by exact_mod_cast pb_pos p
  have hle := two_pa_le p h0 h1
  rcases t with ⟨_ | _, _ | _⟩
  · have : (bb.symm (false, false)).val = 0 := rfl
    simp only [this, pairNum, IndependentSet.pairWeight]
    simp only [OfNat.zero_ne_ofNat, ite_false, ite_true, Bool.and_self, Bool.or_self,
      Bool.false_eq_true]
    rw [Nat.cast_sub hle, p_eq p h0]
    field_simp
    push_cast; ring
  · have : (bb.symm (false, true)).val = 2 := rfl
    simp only [this, pairNum, IndependentSet.pairWeight]
    norm_num
    rw [p_eq p h0]
  · have : (bb.symm (true, false)).val = 1 := rfl
    simp only [this, pairNum, IndependentSet.pairWeight]
    norm_num
    rw [p_eq p h0]
  · have : (bb.symm (true, true)).val = 3 := rfl
    simp only [this, pairNum, IndependentSet.pairWeight]
    norm_num

theorem muP_eq (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {L : ℕ} (x : Fin L → Bool) :
    IndependentSet.muP p x = (xNum p L (xEquiv L x) : ℝ) / (pb p : ℝ) ^ L := by
  rw [xNum_xEquiv]
  unfold IndependentSet.muP
  push_cast
  rw [show (pb p : ℝ) ^ L = ∏ _i : Fin L, (pb p : ℝ) by simp, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (bitNum_div p h0 h1 (x i)).symm

theorem zWeight_eq (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {L : ℕ} (z : Fin L → Bool × Bool) :
    IndependentSet.zWeight p z = (zNum p L (zEquiv L z) : ℝ) / (pb p : ℝ) ^ L := by
  rw [zNum_zEquiv]
  unfold IndependentSet.zWeight
  push_cast
  rw [show (pb p : ℝ) ^ L = ∏ _i : Fin L, (pb p : ℝ) by simp, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (pairNum_div p h0 h1 (z i)).symm

end Param

/-! ## The abstract game behind `Q` -/

section Abstract

variable (Q : MultWeightedGame) (L : ℕ)

/-- The weighted game of `Q` as a `UGInstance` with identity permutations.  Only its weights,
endpoints and marginals are used here; they are those of `Q.toUG` (`condWeight_toUG`). -/
noncomputable def ugBase : UGInstance (Fin Q.nA) (Fin Q.nB) (Fin Q.nE) L where
  game :=
    { edges := Finset.univ
      weight := Q.toWeighted.game.weight
      left := Q.toWeighted.game.left
      right := Q.toWeighted.game.right
      accepts := fun _ σ σ' => σ = σ'
      weight_nonneg := Q.toWeighted.game.weight_nonneg
      weight_total := Q.toWeighted.game.weight_total }
  perm _ := Equiv.refl _
  accepts_iff _ _ _ := eq_comm

theorem totW_pos : 0 < totW Q := Q.total_pos

theorem totW_cast_pos : (0 : ℝ) < totW Q := by exact_mod_cast totW_pos Q

theorem weight_ugBase (e : Fin Q.nE) :
    (ugBase Q L).game.weight e = (Q.mult e : ℝ) / (totW Q : ℝ) := rfl

theorem rightMass_ugBase (u : Fin Q.nB) :
    rightMass (ugBase Q L).game u = (rm Q u : ℝ) / (totW Q : ℝ) := by
  classical
  unfold rightMass rm
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ((ugBase Q L).game.right e = u) ↔ Q.rightIdx e = u.val := by
    constructor
    · intro h; exact congrArg Fin.val h
    · intro h; exact Fin.ext h
  by_cases h : Q.rightIdx e = u.val
  · rw [if_pos (this.2 h), if_pos h, weight_ugBase]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_div]

theorem leftMass_ugBase (u : Fin Q.nA) :
    leftMass (ugBase Q L).game u = (lm Q u : ℝ) / (totW Q : ℝ) := by
  classical
  unfold leftMass lm
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ((ugBase Q L).game.left e = u) ↔ Q.leftIdx e = u.val := by
    constructor
    · intro h; exact congrArg Fin.val h
    · intro h; exact Fin.ext h
  by_cases h : Q.leftIdx e = u.val
  · rw [if_pos (this.2 h), if_pos h, weight_ugBase]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_div]

variable (p : ℚ)

/-- **The exact constraint weight is `condWeight · zWeight`.** -/
theorem num_div_den (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    (num Q L p (cEquiv Q L t) : ℝ) / (den Q L p (cEquiv Q L t) : ℝ)
      = IndependentSet.condWeight (ugBase Q L) t.1 t.2.1 * IndependentSet.zWeight p t.2.2 := by
  classical
  obtain ⟨e₁, e₂, z⟩ := t
  have hW := totW_cast_pos Q
  have hb : (0 : ℝ) < pb p := by exact_mod_cast pb_pos p
  unfold num den IndependentSet.condWeight
  simp only [e1Of_cEquiv, e2Of_cEquiv, zcOf_cEquiv]
  rw [zWeight_eq p h0 h1]
  have hiff : ((ugBase Q L).game.right e₁ = (ugBase Q L).game.right e₂) ↔
      Q.rightIdx e₁ = Q.rightIdx e₂ := by
    constructor
    · intro h; exact congrArg Fin.val h
    · intro h; exact Fin.ext h
  by_cases hr : Q.rightIdx e₁ = Q.rightIdx e₂
  · rw [if_pos hr, if_pos (hiff.2 hr), weight_ugBase, weight_ugBase]
    have hR : rightMass (ugBase Q L).game ((ugBase Q L).game.right e₁)
        = (rm Q (Q.rightIdx e₁) : ℝ) / totW Q := rightMass_ugBase Q L _
    rw [hR]
    by_cases h0R : (rm Q (Q.rightIdx e₁) : ℝ) = 0
    · have h0' : rm Q (Q.rightIdx e₁) = 0 := by exact_mod_cast h0R
      simp [h0']
    · push_cast
      field_simp
  · rw [if_neg hr, if_neg (fun h => hr (hiff.1 h))]
    simp

/-- The exact constraint weights, as rationals. -/
def wq (c : Fin (nCon Q L)) : ℚ := fracWeight (num Q L p) (den Q L p) c

theorem wq_cast (c : Fin (nCon Q L)) :
    (wq Q L p c : ℝ) = (num Q L p c : ℝ) / (den Q L p c : ℝ) := by
  simp [wq, fracWeight]

theorem wq_cEquiv (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    (wq Q L p (cEquiv Q L t) : ℝ)
      = IndependentSet.condWeight (ugBase Q L) t.1 t.2.1 * IndependentSet.zWeight p t.2.2 := by
  rw [wq_cast, num_div_den Q L p h0 h1]

theorem wq_nonneg (c : Fin (nCon Q L)) : 0 ≤ wq Q L p c := fracWeight_nonneg _ _ c

theorem sum_wq_real (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : ∑ c, (wq Q L p c : ℝ) = 1 := by
  rw [← (cEquiv Q L).sum_comp]
  simp_rw [wq_cEquiv Q L p h0 h1]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, IndependentSet.sum_zWeight, mul_one]
  exact IndependentSet.sum_condWeight (ugBase Q L)

theorem sum_wq (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : ∑ c, wq Q L p c = 1 := by
  have h := sum_wq_real Q L p h0 h1
  exact_mod_cast h

theorem cmult_eq_roundMult (η : ℚ) (c : Fin (nCon Q L)) :
    cmult Q L p η c = roundMult (prec Q L η) (wq Q L p) c := by
  unfold wq cmult
  rw [roundMult_frac]

theorem card_lt_prec (η : ℚ) : Fintype.card (Fin (nCon Q L)) < prec Q L η := by
  rw [Fintype.card_fin]
  unfold prec cEta
  nlinarith [Nat.zero_le (nCon Q L), Nat.zero_le ⌈2 / η⌉₊]

theorem sum_cmult_pos (η : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : 0 < ∑ c, cmult Q L p η c := by
  simp_rw [cmult_eq_roundMult]
  exact roundTotal_pos (wq_nonneg Q L p) (sum_wq Q L p h0 h1) (card_lt_prec Q L η)

theorem sum_vmult_pos (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : 0 < ∑ v, vmult Q L p v := by
  rw [sum_vmult Q L p (pa_le p h0 h1)]
  exact Nat.mul_pos (totW_pos Q) (pow_pos (pb_pos p) _)

end Abstract

/-! ## Endpoint codes are in range -/

theorem sum_bits_lt (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1) :
    ∀ n, ∑ j ∈ Finset.range n, f j * 2 ^ j < 2 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hf n
    have : f n * 2 ^ n ≤ 2 ^ n := by nlinarith [Nat.zero_le (2 ^ n)]
    omega

theorem zBit_le (s : Bool) (zc i : ℕ) : zBit s (zDig zc i) ≤ 1 := by
  have : zDig zc i < 4 := Nat.mod_lt _ (by norm_num)
  cases s <;> simp [zBit] <;> omega

theorem vcode_lt (Q : MultWeightedGame) (L : ℕ) (e : Fin Q.nE) (zc : ℕ) (s : Bool) :
    vcode Q L e zc s < 2 ^ L :=
  sum_bits_lt _ (fun j => zBit_le s zc (firstB Q e j)) L

theorem tupv_lt (Q : MultWeightedGame) (L : ℕ) (c : Fin (nCon Q L)) (s : Bool) :
    tupv Q L c s < Q.nA * 2 ^ L := by
  unfold tupv
  have h1 := vcode_lt Q L (eOf Q L c s) (zcOf L c) s
  have h2 := Q.leftIdx_lt (eOf Q L c s)
  have : 2 ^ L * (Q.leftIdx (eOf Q L c s) + 1) ≤ 2 ^ L * Q.nA := Nat.mul_le_mul_left _ h2
  nlinarith

/-! ## The map -/

/-- **The AKS instance of an encoded unique game over `Fin L`**, for `p ∈ [0, 1/2]`. -/
@[reducible] def aksCore (p η : ℚ) (L : ℕ) (Q : MultWeightedGame) (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    WeightedTupleInstance where
  nV := Q.nA * 2 ^ L
  vmult := vmult Q L p
  nC := nCon Q L
  k := 2
  tup c j := tupv Q L c (decide (j.val = 1))
  lab _ _ := 0
  cmult := cmult Q L p η
  tup_lt c _ := tupv_lt Q L c _
  vtotal_pos := sum_vmult_pos Q L p hp.1 hp.2
  ctotal_pos := sum_cmult_pos Q L p η hp.1 hp.2

/-- The inputs on which the AKS map is defined: `p ∈ [0, 1/2]` and both label sets of `Q` have
size `L`. -/
def AKSShape (p : ℚ) (L : ℕ) (Q : MultWeightedGame) : Prop :=
  (0 ≤ p ∧ p ≤ 1 / 2) ∧ Q.sA = L ∧ Q.sB = L

instance (p : ℚ) (L : ℕ) : DecidablePred (AKSShape p L) := fun _ => instDecidableAnd

/-- **The AKS map on encoded games**: `aksCore` when `AKSShape p L Q` holds, and `trivial 2`
otherwise. -/
def aksMult (p η : ℚ) (L : ℕ) (Q : MultWeightedGame) : WeightedTupleInstance :=
  if h : AKSShape p L Q then aksCore p η L Q h.1 else WeightedTupleInstance.trivial 2

end Hardness.BhangaleKhot.Poly.Apps.AKS
