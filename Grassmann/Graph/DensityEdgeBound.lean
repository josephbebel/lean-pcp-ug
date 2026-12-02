import Grassmann.Graph.AdjacencyForm

/-!
# A set of density `ε` keeps about an `ε` fraction of its edges

Section 1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), uses, with the proof skipped, the fact that any set of density `ε` in a Grassmann
graph has expansion at most `1 - ε` (before Fact 1.7).  As printed this is false: a single vertex
has density `1/N` but contains no edge, so its expansion is `1` (erratum E22 in
`Grassmann/Pseudorandom/ERRATA.md`).  This file proves the statement with an explicit negative
correction term, without spectral theory.

The proof uses the up–down decomposition of the Grassmann graph.  Counting the pairs `(L, L')`
above a common `(ell - 1)`-dimensional subspace `T` gives, for every `f`,

```
∑_T (∑_{L ⊇ T} f L)² = (2 ^ ell - 1) · ∑_L f L² + ∑_{L ~ L'} f L · f L',
```

because a pair `(L, L')` lies above `2 ^ ell - 1` common such `T` when `L = L'`, above exactly one
when `L ~ L'`, and above none otherwise (`card_pred_between_eq`).  Nonnegativity of the left side,
applied to `f = 1_S - ε`, gives, for `dim V = ell + m`,

```
grInsideMass S ≥ ε - (1 - ε) / (2 ^ (m+1) - 2),
```

which is `grInsideMass_ge_density_sub_exact`.  The subtracted term is the `O(2 ^ (-m))`
correction the paper omits.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section EdgeBound

variable [Fintype V] [DecidableEq V]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The three-case common-hyperplane count.**  Two `ell`-dimensional subspaces sit above
`2 ^ ell - 1` common hyperplanes when equal, above exactly one when adjacent, and above
none otherwise. -/
theorem card_pred_between_eq (hell : 0 < ell) (L L' : GrVertex ell V) :
    (Finset.univ.filter fun T : GrVertex (ell - 1) V =>
        (T : Submodule F2 V) ≤ (L : Submodule F2 V) ∧
          (T : Submodule F2 V) ≤ (L' : Submodule F2 V)).card =
      (if L = L' then 2 ^ ell - 1 else if GrVertex.Adjacent L L' then 1 else 0) := by
  classical
  split_ifs with hLL hadj
  · subst hLL
    simp only [and_self]
    exact card_grVertex_le_eq hell L
  · rw [Finset.card_eq_one]
    have hinf : Module.finrank F2
        ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) = ell - 1 := hadj
    refine ⟨⟨(L : Submodule F2 V) ⊓ (L' : Submodule F2 V), hinf⟩,
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, inf_le_left, inf_le_right⟩, ?_⟩⟩
    intro T hT
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hT
    have hTeq : (T : Submodule F2 V) = (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) :=
      Submodule.eq_of_le_of_finrank_eq (le_inf h1 h2) (by rw [T.2, hinf])
    exact GrVertex.ext hTeq
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro T -
    rintro ⟨h1, h2⟩
    exact hLL (eq_of_not_adjacent_of_le hadj T.2 h1 h2)

/-! ## Up–down positivity -/

omit [DecidableEq V] in
/-- The cast of the hyperplane count into `ℝ`. -/
theorem cast_two_pow_sub_one (ell : ℕ) : ((2 ^ ell - 1 : ℕ) : ℝ) = (2 : ℝ) ^ ell - 1 := by
  have h : (1 : ℕ) ≤ 2 ^ ell := Nat.one_le_two_pow
  rw [Nat.cast_sub h]
  push_cast
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The contribution of a single ordered pair `(L, L')` to the up–down sum, obtained from
`card_pred_between_eq`. -/
theorem sum_pred_between_mul (hell : 0 < ell) (f : GrVertex ell V → ℝ)
    (L L' : GrVertex ell V) :
    (∑ T : GrVertex (ell - 1) V,
        (if (T : Submodule F2 V) ≤ (L : Submodule F2 V) then f L else 0) *
          (if (T : Submodule F2 V) ≤ (L' : Submodule F2 V) then f L' else 0)) =
      (if L = L' then ((2 : ℝ) ^ ell - 1) * (f L * f L') else 0) +
        (if GrVertex.Adjacent L L' then f L * f L' else 0) := by
  classical
  have hterm : ∀ T : GrVertex (ell - 1) V,
      (if (T : Submodule F2 V) ≤ (L : Submodule F2 V) then f L else 0) *
          (if (T : Submodule F2 V) ≤ (L' : Submodule F2 V) then f L' else 0) =
        if (T : Submodule F2 V) ≤ (L : Submodule F2 V) ∧
            (T : Submodule F2 V) ≤ (L' : Submodule F2 V) then f L * f L' else 0 := by
    intro T
    by_cases h1 : (T : Submodule F2 V) ≤ (L : Submodule F2 V) <;>
      by_cases h2 : (T : Submodule F2 V) ≤ (L' : Submodule F2 V) <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun T _ => hterm T, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, card_pred_between_eq hell L L']
  split_ifs with h1 h2
  · subst h1
    exact absurd h2 (GrVertex.not_adjacent_self hell L)
  · rw [cast_two_pow_sub_one, add_zero]
  · rw [Nat.cast_one, one_mul, zero_add]
  · rw [Nat.cast_zero, zero_mul, add_zero]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The up–down expansion.**  Squaring the down-shadow sums and counting the common
hyperplanes of each ordered pair splits into the diagonal and the adjacency form. -/
theorem sum_sq_shadow_eq (hell : 0 < ell) (f : GrVertex ell V → ℝ) :
    (∑ T : GrVertex (ell - 1) V,
        (∑ L ∈ Finset.univ.filter fun L : GrVertex ell V =>
            (T : Submodule F2 V) ≤ (L : Submodule F2 V), f L) ^ 2) =
      ((2 : ℝ) ^ ell - 1) * (∑ L : GrVertex ell V, f L ^ 2) +
        ∑ L : GrVertex ell V, ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), f L * f L' := by
  classical
  have hstep : ∀ T : GrVertex (ell - 1) V,
      (∑ L ∈ Finset.univ.filter fun L : GrVertex ell V =>
          (T : Submodule F2 V) ≤ (L : Submodule F2 V), f L) ^ 2 =
        ∑ L : GrVertex ell V, ∑ L' : GrVertex ell V,
          (if (T : Submodule F2 V) ≤ (L : Submodule F2 V) then f L else 0) *
            (if (T : Submodule F2 V) ≤ (L' : Submodule F2 V) then f L' else 0) := by
    intro T
    rw [sq, Finset.sum_filter, Fintype.sum_mul_sum]
  have hswap : ∀ L : GrVertex ell V,
      (∑ T : GrVertex (ell - 1) V, ∑ L' : GrVertex ell V,
          (if (T : Submodule F2 V) ≤ (L : Submodule F2 V) then f L else 0) *
            (if (T : Submodule F2 V) ≤ (L' : Submodule F2 V) then f L' else 0)) =
        ∑ L' : GrVertex ell V, ∑ T : GrVertex (ell - 1) V,
          (if (T : Submodule F2 V) ≤ (L : Submodule F2 V) then f L else 0) *
            (if (T : Submodule F2 V) ≤ (L' : Submodule F2 V) then f L' else 0) :=
    fun _ => Finset.sum_comm
  rw [Finset.sum_congr rfl fun T _ => hstep T, Finset.sum_comm,
    Finset.sum_congr rfl fun L _ => hswap L,
    Finset.sum_congr rfl fun L _ =>
      Finset.sum_congr rfl fun L' _ => sum_pred_between_mul hell f L L']
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_filter, Finset.mul_sum, ← sq]

omit [DecidableEq V] in
/-- **The up–down positivity.**  Expanding `∑_T (∑_{L ⊇ T} f L)² ≥ 0` with the three-case
count bounds the adjacency form from below. -/
theorem sum_adjacent_mul_ge_neg (hell : 0 < ell) (f : GrVertex ell V → ℝ) :
    -((2 ^ ell - 1 : ℝ) * ∑ L : GrVertex ell V, f L ^ 2) ≤
      ∑ L : GrVertex ell V, ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), f L * f L' := by
  classical
  have hpos : (0 : ℝ) ≤ ∑ T : GrVertex (ell - 1) V,
      (∑ L ∈ Finset.univ.filter fun L : GrVertex ell V =>
        (T : Submodule F2 V) ≤ (L : Submodule F2 V), f L) ^ 2 :=
    Finset.sum_nonneg fun T _ => sq_nonneg _
  rw [sum_sq_shadow_eq hell f] at hpos
  linarith

/-! ## The density bound -/

/-- The rearrangement of the up–down inequality once the density is substituted. -/
theorem inside_ge_of_updown {P N n eps I d : ℝ} (hn : n = eps * N)
    (h : -(P * (n - 2 * eps * n + eps ^ 2 * N)) ≤ I - 2 * eps * (d * n) + eps ^ 2 * (d * N)) :
    eps * d * n - P * n * (1 - eps) ≤ I := by
  subst hn
  have e1 : -(P * (eps * N - 2 * eps * (eps * N) + eps ^ 2 * N)) =
      -(P * (eps * N) * (1 - eps)) := by ring
  have e2 : I - 2 * eps * (d * (eps * N)) + eps ^ 2 * (d * N) = I - eps * d * (eps * N) := by
    ring
  rw [e1, e2] at h
  linarith

/-- The algebraic identity that converts the degree into the `2 ^ (m+1) - 2` denominator. -/
theorem mul_sub_div_eq {P D d n eps : ℝ} (hD : D ≠ 0) (hd : d = P * D) :
    (eps - (1 - eps) / D) * (d * n) = eps * d * n - P * n * (1 - eps) := by
  subst hd
  field_simp

/-- **The density bound, exact form.**  If `dim V = ell + m` with `ell, m > 0`, a nonempty set of
density `ε` has inside mass at least `ε - (1 - ε) / (2 ^ (m+1) - 2)`.  The correction term is
necessary: at `m = 1` the graph is complete and a single vertex has inside mass `0`. -/
theorem grInsideMass_ge_density_sub_exact {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (hell : 0 < ell) (hm : 0 < m) {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    grDensity S - (1 - grDensity S) / ((2 : ℝ) ^ (m + 1) - 2) ≤ grInsideMass m S := by
  classical
  have hN : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    exact_mod_cast card_grVertex_pos (V := V) (ell := ell) (by omega : ell ≤ Module.finrank F2 V)
  have hn : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  have hd : (0 : ℝ) < (grDegree ell m : ℝ) := by
    exact_mod_cast grDegree_pos (ell := ell) hell hm
  have hD : (0 : ℝ) < (2 : ℝ) ^ (m + 1) - 2 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 1) := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
    linarith
  have hcast := cast_grDegree ell m
  have heps : (S.card : ℝ) = grDensity S * (Fintype.card (GrVertex ell V) : ℝ) := by
    rw [grDensity, div_mul_cancel₀ _ hN.ne']
  have hup := sum_adjacent_mul_ge_neg hell
    (fun L => (if L ∈ S then (1 : ℝ) else 0) - grDensity S)
  rw [sum_adj_shift hell hk S (grDensity S), sum_sq_shift S (grDensity S)] at hup
  have hkey := inside_ge_of_updown heps hup
  rw [grInsideMass, le_div_iff₀ (by positivity), mul_sub_div_eq hD.ne' hcast]
  exact hkey

/-- **The density bound.**  If `dim V = ell + m` with `ell, m > 0`, a nonempty set of density `ε`
has inside mass at least `ε - 1/(2 ^ (m+1) - 2)`. -/
theorem grInsideMass_ge_density_sub {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (hell : 0 < ell) (hm : 0 < m) {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    grDensity S - ((2 : ℝ) ^ (m + 1) - 2)⁻¹ ≤ grInsideMass m S := by
  refine le_trans ?_ (grInsideMass_ge_density_sub_exact hk hell hm hS)
  have hD : (0 : ℝ) < (2 : ℝ) ^ (m + 1) - 2 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 1) := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
    linarith
  have hpos : 0 ≤ grDensity S := by
    rw [grDensity]
    positivity
  have hle : (1 - grDensity S) / ((2 : ℝ) ^ (m + 1) - 2) ≤ ((2 : ℝ) ^ (m + 1) - 2)⁻¹ := by
    rw [inv_eq_one_div]
    gcongr
    linarith
  linarith

/-- Expansion form of `grInsideMass_ge_density_sub`: a nonempty set of density `ε` has expansion
at most `1 - ε + 1/(2 ^ (m+1) - 2)`. -/
theorem grExpansion_le_one_sub_density_add {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (hell : 0 < ell) (hm : 0 < m) {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    grExpansion m S ≤ 1 - grDensity S + ((2 : ℝ) ^ (m + 1) - 2)⁻¹ := by
  have h := grInsideMass_ge_density_sub hk hell hm hS
  rw [grExpansion]
  linarith

end EdgeBound

end Grassmann
