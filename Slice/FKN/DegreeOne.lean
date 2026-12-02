import Slice.FKN.Basic

/-!
# The spectral definition of degree one, and pairwise influence

Reference: Filmus, *FKN theorem for the multislice, with applications*, §2.1 (Definition 2.1)
and §3 (pairwise influence).

## The spectral definition

The paper's Definition 2.1 is stated via the full isotypic decomposition
`ℝ^{U_κ} = ⊕_{λ ⪰ κ} V^λ` of the `S_n`-permutation module, citing the classical facts that
`V^{(n)}` is the constants and `V^{(n-1,1)}` is spanned by the coordinate differences
`x_{j,i1} - x_{j,i2}` (Sagan, Ch. 2). `IsSpectralDegreeOne` is defined directly from that
description: it is membership in `V^{(n)} ⊕ V^{(n-1,1)}` as described by the cited fact, and
Lemma 2.3 is proved for it in both directions. The general Young-rule decomposition used for
Frobenius's eigenvalue formula is in `Slice.FKN.Isoperimetry`.

## Main definitions

* `IsSpectralDegreeOne` — Definition 2.1, restricted to the degree ≤ 1 piece as above.
* `pairInfluence` — `Inf_{j1,j2}[f]`, §3.

## Main results

* `isSpectralDegreeOne_iff_isPolyDegreeOne` — Lemma 2.3, both directions.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-! ## The degree-≤1 spectral space -/

/-- **Spectral degree one** (Definition 2.1, restricted to degree ≤ 1; see the module
docstring). `f` lies in `V^{(n)} ⊕ V^{(n-1,1)}`, i.e. `f` is a constant plus a finite linear
combination of coordinate differences `x_{j,i1} - x_{j,i2}`. -/
def IsSpectralDegreeOne (f : Multislice n c κ → ℝ) : Prop :=
  ∃ (v : ℝ) (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (j : ι → Fin n) (i1 i2 : ι → Fin c),
    f = fun u => v + ∑ t : ι,
      a t * (coordIndicator (j t) (i1 t) u - coordIndicator (j t) (i2 t) u)

theorem isSpectralDegreeOne_const (v : ℝ) :
    IsSpectralDegreeOne (fun _ : Multislice n c κ => v) :=
  ⟨v, Fin 0, inferInstance, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by
    funext u; simp⟩

theorem IsSpectralDegreeOne.add {f g : Multislice n c κ → ℝ}
    (hf : IsSpectralDegreeOne f) (hg : IsSpectralDegreeOne g) :
    IsSpectralDegreeOne (fun u => f u + g u) := by
  obtain ⟨v, ι, _, a, j, i1, i2, rfl⟩ := hf
  obtain ⟨w, ι', _, b, j', i1', i2', rfl⟩ := hg
  refine ⟨v + w, ι ⊕ ι', inferInstance,
    Sum.elim a b, Sum.elim j j', Sum.elim i1 i1', Sum.elim i2 i2', ?_⟩
  funext u
  show v + ∑ t : ι, a t * (coordIndicator (j t) (i1 t) u - coordIndicator (j t) (i2 t) u)
      + (w + ∑ t : ι', b t * (coordIndicator (j' t) (i1' t) u - coordIndicator (j' t) (i2' t) u))
      = v + w + ∑ t : ι ⊕ ι', Sum.elim a b t *
          (coordIndicator (Sum.elim j j' t) (Sum.elim i1 i1' t) u -
            coordIndicator (Sum.elim j j' t) (Sum.elim i2 i2' t) u)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem IsSpectralDegreeOne.smul (r : ℝ) {f : Multislice n c κ → ℝ}
    (hf : IsSpectralDegreeOne f) : IsSpectralDegreeOne (fun u => r * f u) := by
  obtain ⟨v, ι, _, a, j, i1, i2, rfl⟩ := hf
  refine ⟨r * v, ι, inferInstance, fun t => r * a t, j, i1, i2, ?_⟩
  funext u
  show r * (v + ∑ t : ι, a t * (coordIndicator (j t) (i1 t) u - coordIndicator (j t) (i2 t) u))
      = r * v + ∑ t : ι, (r * a t) *
          (coordIndicator (j t) (i1 t) u - coordIndicator (j t) (i2 t) u)
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun t _ => by ring)

theorem isSpectralDegreeOne_sum {ι0 : Type} (s : Finset ι0) (a : ι0 → ℝ)
    (g : ι0 → Multislice n c κ → ℝ) (hg : ∀ t ∈ s, IsSpectralDegreeOne (g t)) :
    IsSpectralDegreeOne (fun u => ∑ t ∈ s, a t * g t u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSpectralDegreeOne_const (0 : ℝ)
  | insert x s hx ih =>
      have hgx : IsSpectralDegreeOne (g x) := hg x (Finset.mem_insert_self x s)
      have hrest : IsSpectralDegreeOne (fun u => ∑ t ∈ s, a t * g t u) :=
        ih (fun t ht => hg t (Finset.mem_insert_of_mem ht))
      have hterm : IsSpectralDegreeOne (fun u => a x * g x u) := hgx.smul (a x)
      have hsum := hterm.add hrest
      simpa [Finset.sum_insert hx] using hsum

/-- `x_{ji} = 1/c + (1/c) ∑_{i'} (x_{ji} - x_{ji'})`, from `∑_{i'} x_{ji'} = 1`. This shows that
every coordinate indicator has spectral degree one. -/
theorem coordIndicator_eq_const_add_sum_diff (j : Fin n) (i : Fin c) (u : Multislice n c κ) :
    coordIndicator j i u
      = 1 / (c : ℝ) + (1 / (c : ℝ)) *
          ∑ i' : Fin c, (coordIndicator j i u - coordIndicator j i' u) := by
  have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast i.pos
  have hsum : ∑ i' : Fin c, (coordIndicator j i u - coordIndicator j i' u)
      = (c : ℝ) * coordIndicator j i u - 1 := by
    rw [Finset.sum_sub_distrib, sum_coordIndicator_colour, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp
  ring

theorem isSpectralDegreeOne_coordIndicator (j : Fin n) (i : Fin c) :
    IsSpectralDegreeOne (fun u : Multislice n c κ => coordIndicator j i u) :=
  ⟨1 / (c : ℝ), Fin c, inferInstance, fun _ => 1 / (c : ℝ), fun _ => j, fun _ => i, id, by
    funext u
    have h := coordIndicator_eq_const_add_sum_diff j i u
    rw [Finset.mul_sum] at h
    exact h⟩

/-- Each coordinate indicator `x_{ji}` has polynomial degree one. -/
theorem isPolyDegreeOne_coordIndicator (j : Fin n) (i : Fin c) :
    IsPolyDegreeOne (fun u : Multislice n c κ => coordIndicator j i u) := by
  have := isPolyDegreeOne_dictator (κ := κ) j (fun i' => if i' = i then (1 : ℝ) else 0)
  simpa [coordIndicator] using this

/-- **Lemma 2.3, forward direction.** Spectral degree one implies polynomial degree one: each
coordinate difference `x_{j,i1} - x_{j,i2}` has polynomial degree one. -/
theorem isPolyDegreeOne_of_isSpectralDegreeOne {f : Multislice n c κ → ℝ}
    (hf : IsSpectralDegreeOne f) : IsPolyDegreeOne f := by
  classical
  obtain ⟨v, ι, _, a, j, i1, i2, rfl⟩ := hf
  have hconst : IsPolyDegreeOne (fun _ : Multislice n c κ => v) := isPolyDegreeOne_const v
  have hterm : ∀ t ∈ (Finset.univ : Finset ι),
      IsPolyDegreeOne (fun u : Multislice n c κ =>
        coordIndicator (j t) (i1 t) u - coordIndicator (j t) (i2 t) u) := by
    intro t _
    have h1 := isPolyDegreeOne_coordIndicator (κ := κ) (j t) (i1 t)
    have h2 := (isPolyDegreeOne_coordIndicator (κ := κ) (j t) (i2 t)).smul (-1)
    have h3 := h1.add h2
    simpa [sub_eq_add_neg, neg_one_mul] using h3
  have hsum := isPolyDegreeOne_sum (Finset.univ : Finset ι) a
    (fun t u => coordIndicator (j t) (i1 t) u - coordIndicator (j t) (i2 t) u) hterm
  exact hconst.add hsum

/-- **Lemma 2.3, converse direction.** Polynomial degree one implies spectral degree
one: each coordinate indicator `x_{ji}` is spectral-degree-one via
`coordIndicator_eq_const_add_sum_diff`, and `IsSpectralDegreeOne` is closed under finite linear
combinations. -/
theorem isSpectralDegreeOne_of_isPolyDegreeOne {f : Multislice n c κ → ℝ}
    (hf : IsPolyDegreeOne f) : IsSpectralDegreeOne f := by
  classical
  obtain ⟨c0, a, rfl⟩ := hf
  have hconst : IsSpectralDegreeOne (fun _ : Multislice n c κ => c0) :=
    isSpectralDegreeOne_const c0
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin c)),
      IsSpectralDegreeOne (fun u : Multislice n c κ => coordIndicator p.1 p.2 u) :=
    fun p _ => isSpectralDegreeOne_coordIndicator p.1 p.2
  have hgrid := isSpectralDegreeOne_sum (Finset.univ : Finset (Fin n × Fin c))
    (fun p => a p.1 p.2) (fun p u => coordIndicator p.1 p.2 u) hterm
  have hsum := hconst.add hgrid
  have heq : (fun u : Multislice n c κ =>
        c0 + ∑ p : Fin n × Fin c, a p.1 p.2 * coordIndicator p.1 p.2 u)
      = fun u => c0 + ∑ j : Fin n, ∑ i : Fin c, a j i * coordIndicator j i u := by
    funext u
    simp [Fintype.sum_prod_type]
  rw [← heq]
  exact hsum

/-- **Lemma 2.3.** A function on the multislice has spectral degree one iff it has
polynomial degree one. -/
theorem isSpectralDegreeOne_iff_isPolyDegreeOne {f : Multislice n c κ → ℝ} :
    IsSpectralDegreeOne f ↔ IsPolyDegreeOne f :=
  ⟨isPolyDegreeOne_of_isSpectralDegreeOne, isSpectralDegreeOne_of_isPolyDegreeOne⟩

/-! ## §3: pairwise influence -/

/-- **Pairwise (transposition) influence** (§3): `Inf_{j1,j2}[f] = E_u[(f(u) - f(u^{(j1 j2)}))²]`. -/
def pairInfluence (j1 j2 : Fin n) (f : Multislice n c κ → ℝ) : ℝ :=
  Probability.avg (fun u => (f u - f (transposeCoords j1 j2 u)) ^ 2)

@[simp] lemma pairInfluence_self (j : Fin n) (f : Multislice n c κ → ℝ) :
    pairInfluence j j f = 0 := by
  unfold pairInfluence Probability.avg
  simp [transposeCoords_self]

lemma pairInfluence_nonneg (j1 j2 : Fin n) (f : Multislice n c κ → ℝ) :
    0 ≤ pairInfluence j1 j2 f := by
  unfold pairInfluence Probability.avg
  classical
  apply div_nonneg
  · exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
  · exact Nat.cast_nonneg _

end Slice.FKN
