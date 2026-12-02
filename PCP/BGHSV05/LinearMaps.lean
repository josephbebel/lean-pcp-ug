import Mathlib

/-!
# Linear maps are sparse polynomials

This file formalizes **Proposition 5.1** of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time* (§5.1): every `𝔹`-linear map `f : H → 𝔽`, where `𝔹 ⊆ 𝔽` are
finite fields and `H ⊆ 𝔽` is a `𝔹`-linear subspace, is represented uniquely on `H` by a *sparse*
polynomial `f̂(x) = ∑_{i=0}^{h-1} c_i x^{q^i}` (`q = |𝔹|`, `h = dim_𝔹 H`), i.e. by a `𝔹`-linear
combination of the "Frobenius powers" `π_i : x ↦ x^{q^i}`. It also formalizes **Definition 5.2**
(the `S`-vanishing polynomial `Z_S`), **Proposition 5.3** (`Z_S` is `𝔹`-linear on all of `𝔽`, both
the additivity and homogeneity halves), and **Proposition 5.4** (`Z_S` itself has the sparse
Frobenius-power form). Of **Theorem 5.5** (arithmetizing small Boolean circuits into small algebraic
circuits) only the bit-extraction special case is formalized
(`exists_unique_sparsePolyMap_eq_coord`); the general gate-by-gate construction and its size bound
would need a model of algebraic-circuit size, which this file does not set up.

## Modeling notes

* We model "`𝔹` a subfield of `𝔽`" as `[Field 𝔹] [Field 𝔽] [Algebra 𝔹 𝔽]`, which (since `𝔹` is a
  field, hence the algebra map `𝔹 → 𝔽` is automatically injective) is exactly a field extension;
  `𝔹`-linear subspaces `H ⊆ 𝔽` are modeled as `Submodule 𝔹 𝔽`.
* The characteristic is not a parameter: `add_pow_card_pow` obtains the prime `p` with
  `|𝔹| = p ^ n` from `FiniteField.card'` and transfers `CharP 𝔹 p` to `𝔽` via `Algebra.charP_iff`.
* The key algebraic fact underlying Proposition 5.1 (that `π_i : x ↦ x ^ q ^ i` is `𝔹`-linear) is
  proved directly from `FiniteField.pow_card` (Fermat's little theorem for finite fields, giving
  `a ^ q = a` for `a ∈ 𝔹`) and `add_pow_char_pow` (the "freshman's dream" `(x+y)^(p^n) = x^p^n +
  y^p^n` in characteristic `p`).
* Proposition 5.1 is stated as an `∃!` (existence *and* uniqueness of the coefficient vector, as
  the paper's "Moreover" clause implicitly claims via the fact that the `π_i` form a basis).
-/

namespace PCP.BGHSV05
section

noncomputable section

open Module

variable {𝔹 𝔽 : Type*} [Field 𝔹] [Field 𝔽] [Fintype 𝔹] [Algebra 𝔹 𝔽]

/-- Fermat's little theorem, iterated: `a ^ q ^ i = a` for `a` in the base field `𝔹`, where
`q = |𝔹|`. The base case `i = 0` is trivial; the inductive step applies `FiniteField.pow_card`
once more. -/
theorem pow_card_pow_self (a : 𝔹) (i : ℕ) : a ^ (Fintype.card 𝔹) ^ i = a := by
  induction i with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih]; exact FiniteField.pow_card a

/-- The algebra-map image version of `pow_card_pow_self`: `(algebraMap 𝔹 𝔽 a) ^ q ^ i =
algebraMap 𝔹 𝔽 a`. -/
theorem algebraMap_pow_card_pow_self (a : 𝔹) (i : ℕ) :
    (algebraMap 𝔹 𝔽 a) ^ (Fintype.card 𝔹) ^ i = algebraMap 𝔹 𝔽 a := by
  rw [← map_pow, pow_card_pow_self]

/-- The "freshman's dream" for the exponent `q ^ i` (not just the characteristic `p` itself):
since `q = |𝔹|` is a power of the prime characteristic `p`, which `𝔽` shares as an extension of
`𝔹`, `(x + y) ^ q ^ i = x ^ q ^ i + y ^ q ^ i` on all of `𝔽`. -/
theorem add_pow_card_pow (x y : 𝔽) (i : ℕ) :
    (x + y) ^ (Fintype.card 𝔹) ^ i = x ^ (Fintype.card 𝔹) ^ i + y ^ (Fintype.card 𝔹) ^ i := by
  obtain ⟨p, hCharP, n, hp, hn⟩ := FiniteField.card' 𝔹
  have : Fact p.Prime := ⟨hp⟩
  have : CharP 𝔽 p := (Algebra.charP_iff 𝔹 𝔽 p).mp hCharP
  simp only [hn, ← pow_mul]
  exact add_pow_char_pow x y p (n * i)

/-- The `i`-th "Frobenius power" map `π_i : x ↦ x ^ q ^ i` (`q = |𝔹|`), as a `𝔹`-linear
endomorphism of `𝔽`. This is the key building block of Proposition 5.1: the `π_i`,
`i = 0, …, h - 1`, form a `𝔹`-basis of the space of `𝔹`-linear maps `H → 𝔽` for any `h`-dimensional
`𝔹`-subspace `H ⊆ 𝔽`. -/
def frobPow (i : ℕ) : 𝔽 →ₗ[𝔹] 𝔽 where
  toFun x := x ^ (Fintype.card 𝔹) ^ i
  map_add' x y := add_pow_card_pow x y i
  map_smul' a x := by
    simp only [Algebra.smul_def, RingHom.id_apply, mul_pow, algebraMap_pow_card_pow_self]

@[simp] theorem frobPow_apply (i : ℕ) (x : 𝔽) : frobPow (𝔹 := 𝔹) i x = x ^ (Fintype.card 𝔹) ^ i :=
  rfl

/-- The coefficients of a sparse "Frobenius-power" combination are determined by its values on
`H`: if `∑ i, c i • x ^ q ^ i` vanishes at every `x ∈ H` for an `h = dim_𝔹 H`-tuple of
coefficients `c`, then all the `c i` vanish. This is the "uniqueness" half of **Proposition 5.1**,
proved via the standard "a low-degree polynomial with too many roots is the zero polynomial"
argument: the polynomial `∑ i, C (c i) * X ^ q ^ i` has degree `< q ^ h = |H|`
(`Module.card_eq_pow_finrank`), yet vanishes at all `|H|` elements of `H`
(`Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`), forcing it to be the zero polynomial;
extracting the coefficient at `x ^ q ^ j` then reads off `c j = 0`. -/
theorem frobPow_coeffs_eq_zero_of_eval_eq_zero [Fintype 𝔽] {H : Submodule 𝔹 𝔽}
    (c : Fin (Module.finrank 𝔹 H) → 𝔽)
    (hc : ∀ x : H, ∑ i, c i * (x : 𝔽) ^ (Fintype.card 𝔹) ^ (i : ℕ) = 0) :
    c = 0 := by
  classical
  set q := Fintype.card 𝔹 with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set poly : Polynomial 𝔽 := ∑ i : Fin (Module.finrank 𝔹 H), Polynomial.C (c i) * Polynomial.X ^
    q ^ (i : ℕ) with hpoly
  have hdeg : poly.natDegree < q ^ Module.finrank 𝔹 H := by
    have hle : poly.natDegree ≤ q ^ Module.finrank 𝔹 H - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hN' : q ^ Module.finrank 𝔹 H ≤ N := by omega
      simp only [hpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      apply Finset.sum_eq_zero
      intro i _
      have hlt : q ^ (i : ℕ) < q ^ Module.finrank 𝔹 H := Nat.pow_lt_pow_right hq1 i.isLt
      have hne : q ^ (i : ℕ) ≠ N := by omega
      simp [Ne.symm hne]
    have hpos : 0 < q ^ Module.finrank 𝔹 H := by positivity
    omega
  have : Fintype H := Fintype.ofFinite H
  have hcardH : Fintype.card H = q ^ Module.finrank 𝔹 H := Module.card_eq_pow_finrank
  have heval : ∀ x : H, Polynomial.eval (x : 𝔽) poly = 0 := by
    intro x
    simp only [hpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact hc x
  have hzero : poly = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero poly
      Subtype.coe_injective heval (by rw [hcardH]; exact hdeg)
  funext j
  have hcoeff : poly.coeff (q ^ (j : ℕ)) = c j := by
    have hzero_term : ∀ i : Fin (Module.finrank 𝔹 H), i ≠ j →
        (Polynomial.C (c i) * Polynomial.X ^ q ^ (i : ℕ)).coeff (q ^ (j : ℕ)) = 0 := by
      intro i hij
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hival_ne : (i : ℕ) ≠ (j : ℕ) := fun he => hij (Fin.ext he)
      have hne : q ^ (i : ℕ) ≠ q ^ (j : ℕ) := fun he => hival_ne (Nat.pow_right_injective hq1 he)
      simp [Ne.symm hne]
    simp only [hpoly, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j (fun i _ hij => hzero_term i hij)
      (fun h' => absurd (Finset.mem_univ j) h')]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  rw [hzero] at hcoeff
  simpa using hcoeff.symm

/-- The `𝔹`-linear map `H → 𝔽` given by evaluating the sparse "Frobenius-power" combination
`x ↦ ∑ i, c i * x ^ q ^ i` at `x ∈ H`. As `c` ranges over `Fin h → 𝔽` (`h = dim_𝔹 H`), this
realizes every `𝔹`-linear map `H → 𝔽` exactly once — this existence-and-uniqueness fact is
**Proposition 5.1**, proved below as `exists_unique_sparsePolyMap_eq`. -/
def sparsePolyMap (H : Submodule 𝔹 𝔽) (c : Fin (Module.finrank 𝔹 H) → 𝔽) : H →ₗ[𝔹] 𝔽 where
  toFun x := ∑ i, c i * (x : 𝔽) ^ (Fintype.card 𝔹) ^ (i : ℕ)
  map_add' x y := by
    simp only [Submodule.coe_add]
    simp_rw [add_pow_card_pow, mul_add]
    rw [Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Submodule.coe_smul, RingHom.id_apply, Algebra.smul_def, mul_pow,
      algebraMap_pow_card_pow_self, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem sparsePolyMap_apply (H : Submodule 𝔹 𝔽) (c : Fin (Module.finrank 𝔹 H) → 𝔽)
    (x : H) : sparsePolyMap H c x = ∑ i, c i * (x : 𝔽) ^ (Fintype.card 𝔹) ^ (i : ℕ) :=
  rfl

/-- `sparsePolyMap H` is injective as a function of the coefficient vector `c`: distinct
coefficient vectors give distinct `𝔹`-linear maps `H → 𝔽`. This packages
`frobPow_coeffs_eq_zero_of_eval_eq_zero` (applied to `c - c'`) as an injectivity
statement. -/
theorem sparsePolyMap_injective [Fintype 𝔽] (H : Submodule 𝔹 𝔽) :
    Function.Injective (sparsePolyMap H) := by
  intro c c' hcc'
  have hsub : c - c' = 0 := by
    apply frobPow_coeffs_eq_zero_of_eval_eq_zero
    intro x
    have hx : sparsePolyMap H c x - sparsePolyMap H c' x = 0 := by
      rw [hcc']; ring
    simpa [sparsePolyMap_apply, Finset.sum_sub_distrib, sub_mul] using hx
  exact sub_eq_zero.mp hsub

omit [Fintype 𝔹] in
/-- The `𝔽`-cardinality of the space of `𝔹`-linear maps `H → 𝔽`: choosing any `𝔹`-basis of `H`
(indexed by `Fin h`, `h = dim_𝔹 H`) gives a bijection `(H →ₗ[𝔹] 𝔽) ≃ (Fin h → 𝔽)` via evaluation at
the basis (`Module.Basis.constr`), independent of which basis is chosen. -/
theorem card_linearMap_eq [Fintype 𝔽] (H : Submodule 𝔹 𝔽) :
    Nat.card (H →ₗ[𝔹] 𝔽) = Fintype.card 𝔽 ^ Module.finrank 𝔹 H := by
  have b : Module.Basis (Fin (Module.finrank 𝔹 H)) 𝔹 H := Module.finBasis 𝔹 H
  have e : (H →ₗ[𝔹] 𝔽) ≃ (Fin (Module.finrank 𝔹 H) → 𝔽) := (b.constr 𝔹 (M' := 𝔽)).toEquiv.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- **Proposition 5.1** (Linear maps are sparse polynomials). Every `𝔹`-linear map `f : H → 𝔽`,
for `H ⊆ 𝔽` a `𝔹`-linear subspace of dimension `h`, is represented *uniquely* on `H` by a sparse
polynomial `∑_{i=0}^{h-1} c_i x ^ q ^ i` (`q = |𝔹|`), i.e. by a `𝔹`-linear combination of the
Frobenius powers `π_i : x ↦ x ^ q ^ i`. The "sparse" part is that this is a combination of only
`h = log_q |H|` monomials, as opposed to an arbitrary degree-`< |H|` polynomial (which would need
up to `|H|` coefficients).

Existence and uniqueness both reduce to counting: `sparsePolyMap H` is an injective map from the
`Fintype.card 𝔽 ^ h`-element type `Fin h → 𝔽` to the (also `Fintype.card 𝔽 ^ h`-element, by
`card_linearMap_eq`) type `H →ₗ[𝔹] 𝔽`, hence bijective
(`Fintype.bijective_iff_injective_and_card`). -/
theorem exists_unique_sparsePolyMap_eq [Fintype 𝔽] (H : Submodule 𝔹 𝔽) (f : H →ₗ[𝔹] 𝔽) :
    ∃! c : Fin (Module.finrank 𝔹 H) → 𝔽, sparsePolyMap H c = f := by
  classical
  have hfin : Finite (H →ₗ[𝔹] 𝔽) :=
    Finite.of_injective (fun g : H →ₗ[𝔹] 𝔽 => (g : H → 𝔽)) fun g g' h => by
      ext x; exact congrFun h x
  have : Fintype (H →ₗ[𝔹] 𝔽) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin (Module.finrank 𝔹 H) → 𝔽) = Fintype.card (H →ₗ[𝔹] 𝔽) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card (α := H →ₗ[𝔹] 𝔽),
      card_linearMap_eq]
  have hbij : Function.Bijective (sparsePolyMap H) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨sparsePolyMap_injective H, hcard⟩
  obtain ⟨c, hc⟩ := hbij.2 f
  exact ⟨c, hc, fun c' hc' => hbij.1 (hc'.trans hc.symm)⟩

/-- **Theorem 5.5, bit-extraction special case** (`m = 1`, `f` the `j`-th coordinate
projection with respect to a chosen `𝔹`-basis `b` of `H`): the `j`-th coordinate functional
`x ↦ (b.repr x) j` (embedded into `𝔽` via `algebraMap 𝔹 𝔽`) has a sparse low-degree extension
`f̂ = sparsePolyMap H c`, unique by `exists_unique_sparsePolyMap_eq`. This is the base case of the
paper's Theorem 5.5 (§5.2); the general theorem (arithmetizing an arbitrary small Boolean circuit,
not just a single coordinate projection, and bounding the resulting algebraic circuit's size) is
not formalized here. -/
theorem exists_unique_sparsePolyMap_eq_coord [Fintype 𝔽] (H : Submodule 𝔹 𝔽)
    (b : Module.Basis (Fin (Module.finrank 𝔹 H)) 𝔹 H) (j : Fin (Module.finrank 𝔹 H)) :
    ∃! c : Fin (Module.finrank 𝔹 H) → 𝔽, sparsePolyMap H c =
      (Algebra.linearMap 𝔹 𝔽).comp ((Finsupp.lapply j).comp b.repr.toLinearMap) :=
  exists_unique_sparsePolyMap_eq H _

/-- **Definition 5.2** (The `S`-Vanishing Polynomial): for a `𝔹`-linear subspace `S ⊆ 𝔽`, the
monic polynomial `Z_S(x) = ∏_{s ∈ S} (x - s)` whose roots are exactly the elements of `S`. -/
noncomputable def vanishingPoly [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S] :
    Polynomial 𝔽 :=
  ∏ s : S, (Polynomial.X - Polynomial.C (s : 𝔽))

omit [Fintype 𝔹] in
@[simp] theorem vanishingPoly_eval [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S]
    (v : 𝔽) : Polynomial.eval v (vanishingPoly S) = ∏ s : S, (v - (s : 𝔽)) := by
  simp [vanishingPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

/-- **Proposition 5.3(b)**: `Z_S` is `𝔹`-homogeneous, `Z_S(a • v) = a • Z_S(v)` for `a ∈ 𝔹`,
`v ∈ 𝔽`. Proved directly: for `a = 0` both sides vanish (`0 ∈ S`); for `a ≠ 0`, each factor
`a • v - s` rewrites as `a • (v - a⁻¹ • s)`, and `s ↦ a⁻¹ • s` is a bijection of `S` (since `S` is
a `𝔹`-submodule and `a` is invertible in the field `𝔹`), so the product reindexes back to `Z_S(v)`
times `a ^ |S| = a` (`pow_card_pow_self`, using `|S| = q ^ dim_𝔹 S`).

Part (a) (additivity, `Z_S(u + v) = Z_S(u) + Z_S(v)`) is `vanishingPoly_eval_add` below. -/
theorem vanishingPoly_eval_smul [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S]
    (a : 𝔹) (v : 𝔽) :
    Polynomial.eval (a • v) (vanishingPoly S) = a • Polynomial.eval v (vanishingPoly S) := by
  simp only [vanishingPoly_eval]
  by_cases ha : a = 0
  · subst ha
    simp only [zero_smul]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : S)) (by simp)
  · have hterm : ∀ s : S, a • v - (s : 𝔽) = a • (v - a⁻¹ • (s : 𝔽)) := by
      intro s
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul]
    simp_rw [hterm, Algebra.smul_def]
    let e : S ≃ S :=
      { toFun := fun s => ⟨a⁻¹ • (s : 𝔽), by simpa using S.smul_mem a⁻¹ s.2⟩
        invFun := fun s => ⟨a • (s : 𝔽), S.smul_mem a s.2⟩
        left_inv := fun s => by ext; simp [smul_smul, mul_inv_cancel₀ ha]
        right_inv := fun s => by ext; simp [smul_smul, inv_mul_cancel₀ ha] }
    have hfe : ∀ x : S, v - algebraMap 𝔹 𝔽 a⁻¹ * (x : 𝔽) = (fun s : S => v - (s : 𝔽)) (e x) := by
      intro x
      show v - algebraMap 𝔹 𝔽 a⁻¹ * (x : 𝔽) = v - a⁻¹ • (x : 𝔽)
      rw [Algebra.smul_def]
    have hprod2 : ∏ x : S, (v - algebraMap 𝔹 𝔽 a⁻¹ * (x : 𝔽)) = ∏ s : S, (v - (s : 𝔽)) := by
      rw [Finset.prod_congr rfl (fun x _ => hfe x)]
      exact Equiv.prod_comp e (fun s : S => v - (s : 𝔽))
    have hpow : (algebraMap 𝔹 𝔽 a) ^ (Fintype.card S) = algebraMap 𝔹 𝔽 a := by
      rw [show Fintype.card S = (Fintype.card 𝔹) ^ (Module.finrank 𝔹 S) from
        Module.card_eq_pow_finrank, ← map_pow, pow_card_pow_self]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hpow, hprod2]

omit [Fintype 𝔹] in
/-- `Z_S` is monic: it is a product of the monic linear factors `X - C s`, `s ∈ S`. -/
theorem vanishingPoly_monic [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S] :
    (vanishingPoly S).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C (s : 𝔽))

omit [Fintype 𝔹] in
/-- `Z_S` has degree exactly `|S|`, being a product of `|S|` monic linear factors. -/
theorem vanishingPoly_natDegree [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S] :
    (vanishingPoly S).natDegree = Fintype.card S := by
  have h1 : (vanishingPoly S).natDegree =
      ∑ t : S, (Polynomial.X - Polynomial.C (t : 𝔽)).natDegree := by
    rw [vanishingPoly]
    exact Polynomial.natDegree_prod_of_monic Finset.univ
      (fun t : S => Polynomial.X - Polynomial.C (t : 𝔽))
      (fun t _ => Polynomial.monic_X_sub_C (t : 𝔽))
  rw [h1]
  simp

omit [Fintype 𝔹] in
/-- Auxiliary lemma toward **Proposition 5.3(a)**: `Z_S` is periodic under shifts by elements of
`S`, i.e. `Z_S(s + v) = Z_S(v)` for `s ∈ S`, `v ∈ 𝔽`. This is the paper's observation
`Z_S(v) = Z_{S - s}(v) = Z_S(s + v)` (using `S - s = S` since `S` is a subspace): the map
`t ↦ t - s` is a bijection of `S`, so reindexing the defining product of `Z_S(s + v)` by this
bijection recovers exactly the defining product of `Z_S(v)`. -/
theorem vanishingPoly_eval_add_mem [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S]
    (s : S) (v : 𝔽) :
    Polynomial.eval ((s : 𝔽) + v) (vanishingPoly S) = Polynomial.eval v (vanishingPoly S) := by
  simp only [vanishingPoly_eval]
  let e : S ≃ S :=
    { toFun := fun t => ⟨(t : 𝔽) - (s : 𝔽), by simpa using S.sub_mem t.2 s.2⟩
      invFun := fun t => ⟨(t : 𝔽) + (s : 𝔽), by simpa using S.add_mem t.2 s.2⟩
      left_inv := fun t => by ext; simp
      right_inv := fun t => by ext; simp }
  have hterm : ∀ t : S, (s : 𝔽) + v - (t : 𝔽) = v - ((e t : S) : 𝔽) := by
    intro t
    show (s : 𝔽) + v - (t : 𝔽) = v - ((t : 𝔽) - (s : 𝔽))
    ring
  calc
    ∏ t : S, ((s : 𝔽) + v - (t : 𝔽)) = ∏ t : S, (v - ((e t : S) : 𝔽)) :=
      Finset.prod_congr rfl (fun t _ => hterm t)
    _ = ∏ t : S, (v - (t : 𝔽)) := Equiv.prod_comp e (fun t : S => v - (t : 𝔽))

omit [Fintype 𝔹] in
/-- **Proposition 5.3(a)**: `Z_S` is additive, `Z_S(u + v) = Z_S(u) + Z_S(v)`, for `S` a
`𝔹`-linear subspace of `𝔽`.

The paper's proof considers the bivariate polynomial `p(x, y) = Z_S(x + y) - Z_S(x) - Z_S(y)` and a
Schwartz–Zippel zero-counting argument. We instead give a direct univariate argument avoiding
bivariate machinery: fix `v : 𝔽` and consider the *univariate* polynomial (in `x`)
`q_v(x) = Z_S(x + v) - Z_S(x) - Z_S(v)`, realized concretely as `Z_S.comp (X + C v) - Z_S -
C (Z_S(v))`. Since `Z_S` and `Z_S.comp (X + C v)` are both monic of degree `d = |S|`
(`Polynomial.IsMonicOfDegree`, composing with the degree-`1` monic `X + C v`), their difference has
degree `< d`, and subtracting the constant `C (Z_S(v))` does not raise this bound. On the other
hand `q_v` vanishes at every one of the `d = |S|` distinct points of `S`: for `s ∈ S`,
`q_v(s) = Z_S(s + v) - Z_S(s) - Z_S(v) = Z_S(v) - 0 - Z_S(v) = 0`, using the periodicity
`vanishingPoly_eval_add_mem` and `Z_S(s) = 0`. A degree-`< d` polynomial vanishing at `d` distinct
points must be the zero polynomial (`Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`,
the same "few roots" tool used for `frobPow_coeffs_eq_zero_of_eval_eq_zero`). Evaluating `q_v ≡ 0`
at `x = u` gives exactly `Z_S(u + v) = Z_S(u) + Z_S(v)`. -/
theorem vanishingPoly_eval_add [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S]
    (u v : 𝔽) :
    Polynomial.eval (u + v) (vanishingPoly S) =
      Polynomial.eval u (vanishingPoly S) + Polynomial.eval v (vanishingPoly S) := by
  classical
  set d := Fintype.card S with hd
  have hSmd : Polynomial.IsMonicOfDegree (vanishingPoly S) d :=
    ⟨vanishingPoly_natDegree S, vanishingPoly_monic S⟩
  have hd0 : d ≠ 0 := by
    have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨0, S.zero_mem⟩⟩
    omega
  set qv : Polynomial 𝔽 :=
    (vanishingPoly S).comp (Polynomial.X + Polynomial.C v) - vanishingPoly S -
      Polynomial.C (Polynomial.eval v (vanishingPoly S)) with hqv
  have hcompMonic :
      Polynomial.IsMonicOfDegree
        ((vanishingPoly S).comp (Polynomial.X + Polynomial.C v)) d := by
    have h := hSmd.comp (n := 1) (by norm_num) (Polynomial.isMonicOfDegree_X_add_one v)
    simpa using h
  have hsub_lt :
      ((vanishingPoly S).comp (Polynomial.X + Polynomial.C v) - vanishingPoly S).natDegree < d :=
    hcompMonic.natDegree_sub_lt hd0 hSmd
  have hqv_deg : qv.natDegree < d := by
    have hle := Polynomial.natDegree_sub_le
      ((vanishingPoly S).comp (Polynomial.X + Polynomial.C v) - vanishingPoly S)
      (Polynomial.C (Polynomial.eval v (vanishingPoly S)))
    rw [Polynomial.natDegree_C] at hle
    have : qv.natDegree ≤
        max ((vanishingPoly S).comp (Polynomial.X + Polynomial.C v) -
          vanishingPoly S).natDegree 0 := hle
    omega
  have hvanish : ∀ s : S, Polynomial.eval (s : 𝔽) qv = 0 := by
    intro s
    have heval_comp :
        Polynomial.eval (s : 𝔽) ((vanishingPoly S).comp (Polynomial.X + Polynomial.C v)) =
          Polynomial.eval ((s : 𝔽) + v) (vanishingPoly S) := by
      rw [Polynomial.eval_comp]; simp
    have hSzero : Polynomial.eval (s : 𝔽) (vanishingPoly S) = 0 := by
      rw [vanishingPoly_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)
    have hperiod :
        Polynomial.eval ((s : 𝔽) + v) (vanishingPoly S) = Polynomial.eval v (vanishingPoly S) :=
      vanishingPoly_eval_add_mem S s v
    rw [hqv]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, heval_comp, hSzero, hperiod]
    ring
  have hqv0 : qv = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero qv Subtype.coe_injective hvanish
      (by rw [← hd]; exact hqv_deg)
  have hzero : Polynomial.eval u qv = 0 := by rw [hqv0]; simp
  have heval_comp_u :
      Polynomial.eval u ((vanishingPoly S).comp (Polynomial.X + Polynomial.C v)) =
        Polynomial.eval (u + v) (vanishingPoly S) := by
    rw [Polynomial.eval_comp]; simp
  rw [hqv] at hzero
  simp only [Polynomial.eval_sub, Polynomial.eval_C, heval_comp_u] at hzero
  linear_combination hzero

/-- **Proposition 5.3** as a `𝔹`-linear map `𝔽 →ₗ[𝔹] 𝔽`: `Z_S` is `𝔹`-linear on all of `𝔽`,
combining additivity (`vanishingPoly_eval_add`, part (a)) and homogeneity
(`vanishingPoly_eval_smul`, part (b)). This is the form in which Proposition 5.4 applies
Proposition 5.1 to `Z_S`. -/
def vanishingPolyLin [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S] : 𝔽 →ₗ[𝔹] 𝔽 where
  toFun x := Polynomial.eval x (vanishingPoly S)
  map_add' := vanishingPoly_eval_add S
  map_smul' := vanishingPoly_eval_smul S

@[simp] theorem vanishingPolyLin_apply [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S]
    (x : 𝔽) : vanishingPolyLin S x = Polynomial.eval x (vanishingPoly S) := rfl

omit [Fintype 𝔹] in
/-- The `S = ⊤` (i.e. `S = 𝔽`) special case of **Proposition 5.4**: the vanishing polynomial of
the *whole* field `𝔽` is the classical polynomial `Z_𝔽(x) = x^{|𝔽|} - x` (every element of a
finite field is a root of `x^{|𝔽|} - x`, by Fermat's little theorem, and this monic degree-`|𝔽|`
polynomial has exactly `|𝔽|` distinct roots — namely all of `𝔽` — matching its degree, so it must
equal `Z_𝔽`, the unique monic polynomial with that exact root set). -/
theorem vanishingPoly_top_eq [Fintype 𝔽] [DecidableEq 𝔽] [Fintype (⊤ : Submodule 𝔹 𝔽)] :
    vanishingPoly (⊤ : Submodule 𝔹 𝔽) = Polynomial.X ^ (Fintype.card 𝔽) - Polynomial.X := by
  classical
  have hmonic : (Polynomial.X ^ (Fintype.card 𝔽) - Polynomial.X : Polynomial 𝔽).Monic := by
    have h1lt : (Polynomial.X : Polynomial 𝔽).degree <
        (Polynomial.X ^ (Fintype.card 𝔽) : Polynomial 𝔽).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast Fintype.one_lt_card
    exact (Polynomial.monic_X_pow (Fintype.card 𝔽)).sub_of_left h1lt
  have hdeg : (Polynomial.X ^ (Fintype.card 𝔽) - Polynomial.X : Polynomial 𝔽).natDegree =
      Fintype.card 𝔽 := Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card
  have hroots : (Polynomial.X ^ (Fintype.card 𝔽) - Polynomial.X : Polynomial 𝔽).roots =
      (Finset.univ : Finset 𝔽).val := FiniteField.roots_X_pow_card_sub_X 𝔽
  have hcard :
      Multiset.card (Polynomial.X ^ (Fintype.card 𝔽) - Polynomial.X : Polynomial 𝔽).roots =
        (Polynomial.X ^ (Fintype.card 𝔽) - Polynomial.X : Polynomial 𝔽).natDegree := by
    rw [hroots, hdeg]; simp
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [hroots] at hprod
  have hfin : ∏ a : 𝔽, (Polynomial.X - Polynomial.C a) =
      Polynomial.X ^ (Fintype.card 𝔽) - Polynomial.X := by
    rw [Finset.prod, ← hprod]
  rw [vanishingPoly, ← hfin]
  let e : (⊤ : Submodule 𝔹 𝔽) ≃ 𝔽 := (Submodule.topEquiv (R := 𝔹) (M := 𝔽)).toEquiv
  have he : ∀ s : (⊤ : Submodule 𝔹 𝔽), (s : 𝔽) = e s := fun s => (Submodule.topEquiv_apply s).symm
  calc
    ∏ s : (⊤ : Submodule 𝔹 𝔽), (Polynomial.X - Polynomial.C (s : 𝔽))
        = ∏ s : (⊤ : Submodule 𝔹 𝔽), (Polynomial.X - Polynomial.C (e s)) :=
          Finset.prod_congr rfl (fun s _ => by rw [he s])
    _ = ∏ a : 𝔽, (Polynomial.X - Polynomial.C a) :=
          Equiv.prod_comp e (fun a : 𝔽 => Polynomial.X - Polynomial.C a)

omit [Fintype 𝔹] in
/-- Two polynomials of degree `< |𝔽|` that agree at every point of `𝔽` are equal: their
difference has degree `< |𝔽|` and vanishes at all `|𝔽|` points of `𝔽`, hence (by the same "few
roots" tool used throughout this file) is the zero polynomial. -/
theorem poly_eq_of_natDegree_lt_card_of_eval_eq [Fintype 𝔽] {p r : Polynomial 𝔽}
    (hp : p.natDegree < Fintype.card 𝔽) (hr : r.natDegree < Fintype.card 𝔽)
    (h : ∀ x : 𝔽, Polynomial.eval x p = Polynomial.eval x r) : p = r := by
  have hdiff : (p - r).natDegree < Fintype.card 𝔽 := by
    have hle := Polynomial.natDegree_sub_le p r
    omega
  have hzero : p - r = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - r) Function.injective_id
      (fun x => by simp [h x]) hdiff
  exact sub_eq_zero.mp hzero

/-- **Proposition 5.4**: for `S` a `d`-dimensional `𝔹`-subspace of `𝔽`, the vanishing polynomial
`Z_S` itself already has the sparse "Frobenius power" form
`Z_S(x) = x ^ q ^ d + ∑_{i=0}^{d-1} c_i x ^ q ^ i` for some `c_0, …, c_{d-1} ∈ 𝔽`. In the paper
this follows from Proposition 5.1 applied to `Z_S` viewed as a `𝔹`-linear map on all of `𝔽` (via
Proposition 5.3, both parts), plus a degree/agreement argument identifying the low-degree
extension `Ẑ_S` (given by Proposition 5.1) with `Z_S` itself: both are polynomials of degree
`< |𝔽|` agreeing at every point of `𝔽`, hence equal as polynomials, and matching the (already-known)
monic leading term of `Z_S` pins down the top coefficient.

For `S = 𝔽` the form is read off `vanishingPoly_top_eq`. Otherwise Proposition 5.3 gives the
`𝔹`-linear map `vanishingPolyLin`, to which `exists_unique_sparsePolyMap_eq` applies with
`H = ⊤`; then `poly_eq_of_natDegree_lt_card_of_eval_eq` (two polynomials of degree `< |𝔽|`
agreeing everywhere on `𝔽` are equal) identifies the sparse representation with `Z_S`. -/
theorem exists_sparse_vanishingPoly [Fintype 𝔽] [DecidableEq 𝔽] (S : Submodule 𝔹 𝔽) [Fintype S] :
    ∃ c : Fin (Module.finrank 𝔹 S) → 𝔽,
      vanishingPoly S = Polynomial.X ^ (Fintype.card 𝔹) ^ (Module.finrank 𝔹 S) +
        ∑ i, Polynomial.C (c i) * Polynomial.X ^ (Fintype.card 𝔹) ^ (i : ℕ) := by
  classical
  set q := Fintype.card 𝔹 with hq
  set d := Module.finrank 𝔹 S with hdS
  have hq1 : 1 < q := Fintype.one_lt_card
  have hcardS : Fintype.card S = q ^ d := by rw [hdS, hq]; exact Module.card_eq_pow_finrank
  by_cases hStop : S = ⊤
  · -- **Case `S = 𝔽`**: `Z_𝔽(x) = x^{|𝔽|} - x = x^{q^d} - x`, already of the required
    -- sparse form (only the `i = 0` coefficient, `c_0 = -1`, is nonzero).
    subst hStop
    have hcardTop : Fintype.card (⊤ : Submodule 𝔹 𝔽) = Fintype.card 𝔽 :=
      Fintype.card_congr (Submodule.topEquiv (R := 𝔹) (M := 𝔽)).toEquiv
    have hcardF : Fintype.card 𝔽 = q ^ d := by rw [← hcardTop, ← hcardS]
    have hd1 : 0 < d := by
      by_contra hcon
      have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hcardF
      exact absurd hcardF (by have := @Fintype.one_lt_card 𝔽 _ _; omega)
    refine ⟨fun i => if (i : ℕ) = 0 then (-1 : 𝔽) else 0, ?_⟩
    rw [vanishingPoly_top_eq, hcardF]
    have hsum :
        ∑ i : Fin d, Polynomial.C ((if (i : ℕ) = 0 then (-1 : 𝔽) else 0)) *
            Polynomial.X ^ q ^ (i : ℕ) =
          Polynomial.C (-1 : 𝔽) * Polynomial.X ^ q ^ (0 : ℕ) := by
      refine Finset.sum_eq_single (⟨0, hd1⟩ : Fin d) ?_ ?_
      · intro i _ hine
        have hine' : (i : ℕ) ≠ 0 := fun h0 => hine (by ext; simp [h0])
        simp [hine']
      · intro hcontra
        exact absurd (Finset.mem_univ _) hcontra
    rw [hsum]
    simp
    ring
  · -- **Case `S ⊊ 𝔽`**: apply Proposition 5.1 to `Z_S` (as `vanishingPolyLin
    -- S`, restricted to `H = ⊤`) to get a sparse representation of length `f = dim_𝔹 𝔽 > d`, then
    -- collapse it down to length `d` using that `Z_S` has degree exactly `q^d`.
    have hlt : S < ⊤ := lt_top_iff_ne_top.mpr hStop
    have hdf : d < Module.finrank 𝔹 (⊤ : Submodule 𝔹 𝔽) :=
      hdS ▸ Submodule.finrank_lt_finrank_of_lt hlt
    set f := Module.finrank 𝔹 (⊤ : Submodule 𝔹 𝔽) with hfdef
    have hFf : Module.finrank 𝔹 𝔽 = f := (finrank_top 𝔹 𝔽).symm
    have hcardF : Fintype.card 𝔽 = q ^ f := by rw [← hFf, hq]; exact Module.card_eq_pow_finrank
    obtain ⟨c, hc, -⟩ :=
      exists_unique_sparsePolyMap_eq (⊤ : Submodule 𝔹 𝔽) ((vanishingPolyLin S).domRestrict ⊤)
    have hagree : ∀ x : 𝔽,
        Polynomial.eval x (vanishingPoly S) = ∑ i : Fin f, c i * x ^ q ^ (i : ℕ) := by
      intro x
      have hx := congrFun (congrArg (DFunLike.coe (F := (⊤ : Submodule 𝔹 𝔽) →ₗ[𝔹] 𝔽)) hc)
        (⟨x, Submodule.mem_top⟩ : (⊤ : Submodule 𝔹 𝔽))
      simpa [LinearMap.domRestrict_apply] using hx.symm
    set r : Polynomial 𝔽 := ∑ i : Fin f, Polynomial.C (c i) * Polynomial.X ^ q ^ (i : ℕ) with hr
    have hragree : ∀ x : 𝔽, Polynomial.eval x r = ∑ i : Fin f, c i * x ^ q ^ (i : ℕ) := by
      intro x
      simp [hr, Polynomial.eval_finsetSum]
    have hSdeg : (vanishingPoly S).natDegree < Fintype.card 𝔽 := by
      rw [vanishingPoly_natDegree, hcardS, hcardF]
      exact Nat.pow_lt_pow_right hq1 hdf
    have hrdeg : r.natDegree < Fintype.card 𝔽 := by
      rw [hcardF]
      have hle : r.natDegree ≤ q ^ f - 1 := by
        rw [hr, Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        have hN' : q ^ f ≤ N := by omega
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hlti : q ^ (i : ℕ) < q ^ f := Nat.pow_lt_pow_right hq1 i.isLt
        have hne : q ^ (i : ℕ) ≠ N := by omega
        simp [Ne.symm hne]
      have hpos : 0 < q ^ f := by positivity
      omega
    have heq : vanishingPoly S = r :=
      poly_eq_of_natDegree_lt_card_of_eval_eq hSdeg hrdeg (fun x => by rw [hagree x, hragree x])
    -- Extract `c_d = 1` and `c_j = 0` for `j > d` by comparing coefficients of `Z_S = r` at the
    -- exponents `q^j`, `j : Fin f`, using that `Z_S` is monic of degree exactly `q^d`.
    have hcoeff : ∀ j : Fin f, (vanishingPoly S).coeff (q ^ (j : ℕ)) = c j := by
      intro j
      rw [heq, hr]
      have hzero_term : ∀ i : Fin f, i ≠ j →
          (Polynomial.C (c i) * Polynomial.X ^ q ^ (i : ℕ)).coeff (q ^ (j : ℕ)) = 0 := by
        intro i hij
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hival_ne : (i : ℕ) ≠ (j : ℕ) := fun he => hij (Fin.ext he)
        have hne : q ^ (i : ℕ) ≠ q ^ (j : ℕ) := fun he => hival_ne (Nat.pow_right_injective hq1 he)
        simp [Ne.symm hne]
      simp only [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j (fun i _ hij => hzero_term i hij)
        (fun h' => absurd (Finset.mem_univ j) h')]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    have hZSmonic : (vanishingPoly S).Monic := vanishingPoly_monic S
    have hZSdeg : (vanishingPoly S).natDegree = q ^ d := by rw [vanishingPoly_natDegree, hcardS]
    have hcd : c ⟨d, hdf⟩ = 1 := by
      rw [← hcoeff ⟨d, hdf⟩]
      show (vanishingPoly S).coeff (q ^ d) = 1
      rw [← hZSdeg]
      exact hZSmonic.coeff_natDegree
    have hc0 : ∀ j : Fin f, d < (j : ℕ) → c j = 0 := by
      intro j hj
      rw [← hcoeff j]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hZSdeg]
      exact Nat.pow_lt_pow_right hq1 hj
    -- Reassemble `Z_S = X^{q^d} + ∑_{i < d} C(c_i) X^{q^i}` from `Z_S = ∑_{i < f} C(c_i) X^{q^i}`.
    set g : ℕ → Polynomial 𝔽 :=
      fun n => if h : n < f then Polynomial.C (c ⟨n, h⟩) * Polynomial.X ^ q ^ n else 0 with hg
    have hdlef : d ≤ f := le_of_lt hdf
    refine ⟨fun i => c ⟨(i : ℕ), lt_of_lt_of_le i.isLt hdlef⟩, ?_⟩
    rw [heq, hr]
    have hrsum : ∑ i : Fin f, Polynomial.C (c i) * Polynomial.X ^ q ^ (i : ℕ) =
        ∑ n ∈ Finset.range f, g n := by
      rw [← Fin.sum_univ_eq_sum_range g f]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hg, i.isLt]
    have hcsum : ∑ i : Fin d, Polynomial.C (c ⟨(i : ℕ), lt_of_lt_of_le i.isLt hdlef⟩) *
        Polynomial.X ^ q ^ (i : ℕ) = ∑ n ∈ Finset.range d, g n := by
      rw [← Fin.sum_univ_eq_sum_range g d]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hg]
      rw [dite_eq_left (lt_of_lt_of_le i.isLt hdlef)]
    rw [hrsum, hcsum]
    have hsplit : ∑ n ∈ Finset.range (d + 1), g n = ∑ n ∈ Finset.range f, g n := by
      refine Finset.sum_subset
        (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega)))
        fun x hxf hxnotd1 => ?_
      have hxlt : x < f := Finset.mem_range.mp hxf
      have hxd : d < x := by
        simp only [Finset.mem_range, not_lt] at hxnotd1
        omega
      simp only [hg, dite_eq_left hxlt]
      have hcx0 : c ⟨x, hxlt⟩ = 0 := hc0 ⟨x, hxlt⟩ hxd
      rw [hcx0, map_zero, zero_mul]
    have hstep : ∑ n ∈ Finset.range (d + 1), g n = ∑ n ∈ Finset.range d, g n + g d :=
      Finset.sum_range_succ g d
    have hgd : g d = Polynomial.X ^ q ^ d := by
      simp only [hg, dite_eq_left hdf]
      rw [hcd, map_one, one_mul]
    rw [← hsplit, hstep, hgd]
    ring

end

end
end PCP.BGHSV05
