import Grassmann.Graph.DensityEdgeBound
import Grassmann.Graph.IntervalSampler
import Grassmann.Graph.IntervalTransport

/-!
# Fact 1.7 of Khot–Minzer–Safra: dense subsets of a slice do not expand fully

Fact 1.7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006):

> Let `S ⊆ Gr_{k,ℓ}[A,B] ⊆ Gr_{k,ℓ}` with `dim A = a`, `codim B = b`, and let the
> density of `S` inside `Gr_{k,ℓ}[A,B]` be `ε`.  Then `Φ(S) ≤ 1 - ε · 2^{-(a+b)}`.

A random neighbour of a random vertex of `S` stays inside the slice with probability
`grStayProb`, and conditionally on staying it lands in `S` with probability at least `ε` minus
the `DensityEdgeBound` correction of the slice graph, which is a Grassmann graph with ambient
space `B ⧸ A`. The isomorphism of Definition 1.6 between the slice and that graph is in
`Grassmann.Graph.IntervalTransport`; the identification of the degree ratio with `grStayProb`
is `grDegree_div_grDegree_eq_grStayProb` below.

**The printed inequality is false.** The paper's `Φ(S) ≤ 1 - ε·2^{-(a+b)}` drops the
`O(2^{-ℓ})` errors; a singleton `S` in the full graph has `Φ(S) = 1` and positive density, which
already refutes it. `not_fact17_printed_form` records this, `fact17` gives the exact finite
inequality, and `fact17_paper_asymptotic_form` gives the paper's shape with the error made
explicit.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## The arithmetic of the two error factors

The exact stay probability `P = grStayProb a b ell (ell + m)` sits between
`q · (1 - u) · (1 - v)` and `q`, where `q = 2^{-(a+b)}` is the paper's idealized value and
`u = 2^{-t}`, `v = 2^{-s}` are its two `O(2^{-ℓ})` error factors.  These three lemmas
convert that sandwich into the additive form the paper prints. -/

section Arithmetic

/-- The multiplicative error factors dominate the additive ones. -/
theorem sub_le_mul_one_sub_mul_one_sub {q u v : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) : q - u - v ≤ q * (1 - u) * (1 - v) := by
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hq1), mul_nonneg hv0 (sub_nonneg.mpr hq1),
    mul_nonneg (mul_nonneg hq0 hu0) hv0]

/-- The arithmetic of `fact17_paper_asymptotic_form` in the case where the corrected density
`d - c` is nonpositive. -/
theorem fact17_error_arith_of_nonpos {P q u v c d : ℝ} (hq1 : q ≤ 1) (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v) (hd0 : 0 ≤ d) (hP1 : P ≤ 1) (hdc : d - c ≤ 0) :
    d * q - u - v - c ≤ P * (d - c) := by
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hq1),
    mul_nonneg (neg_nonneg.mpr hdc) (sub_nonneg.mpr hP1)]

/-- The arithmetic of `fact17_paper_asymptotic_form` in the case where the corrected density
`d - c` is positive. -/
theorem fact17_error_arith_of_pos {P q u v c d : ℝ} (hq1 : q ≤ 1) (hu0 : 0 ≤ u)
    (hv0 : 0 ≤ v) (hc0 : 0 ≤ c) (hd1 : d ≤ 1) (hlow : q - u - v ≤ P) (hdc : 0 < d - c) :
    d * q - u - v - c ≤ P * (d - c) := by
  nlinarith [mul_le_mul_of_nonneg_right hlow (le_of_lt hdc),
    mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ 1 - q + u + v),
    mul_nonneg (by linarith : (0 : ℝ) ≤ u + v) (by linarith : (0 : ℝ) ≤ 1 - d)]

end Arithmetic

section Fact17

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A local density is a density: it never exceeds `1`. -/
theorem grLocalDensity_le_one (S : Finset (GrVertex ell V)) (A B : Submodule F2 V) :
    grLocalDensity S A B ≤ 1 := by
  classical
  rw [grLocalDensity]
  rcases Nat.eq_zero_or_pos (grSlice ell A B).card with h | h
  · rw [h]
    simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

omit [DecidableEq V] in
/-- The zoom-out co-dimension and the ambient co-dimension add up: `m = b + s`. -/
theorem codim_add_of_finrank_eq {B : Submodule F2 V} {b s m : ℕ}
    (hBrank : Module.finrank F2 B = ell + s) (hbcodim : submoduleCodim B = b)
    (hk : Module.finrank F2 V = ell + m) : b + ell + s = ell + m := by
  have hle : Module.finrank F2 B ≤ Module.finrank F2 V := Submodule.finrank_le B
  rw [submoduleCodim, hBrank, hk] at hbcodim
  rw [hBrank, hk] at hle
  omega

/-- Casting `2 ^ (n+1) - 2` out of `ℕ`. -/
theorem cast_two_pow_succ_sub_two (n : ℕ) :
    ((2 ^ (n + 1) - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - 2 := by
  have h : (2 : ℕ) ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  rw [Nat.cast_sub h]
  push_cast
  ring

/-- `2 ≤ 2 ^ n` for `n ≥ 1`. -/
theorem two_le_two_pow_of_pos {n : ℕ} (hn : 0 < n) : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn

omit [DecidableEq V] in
/-- **The degree ratio is the stay probability.** For `ell = a + t`, `m = b + s` and
`0 < t`, `0 < s`, the ratio of the degree of the Grassmann graph with parameters `(t, s)` (the
slice `Gr[A,B]`) to the degree of `Gr_{k,ℓ}` is the Definition 1.6 stay probability
`grStayProb a b ell (ell + m)`. Once the edges inside `S` are transported to the slice graph,
this ratio is the only factor between the two inside masses. -/
theorem grDegree_div_grDegree_eq_grStayProb {a b t s m : ℕ} (hell : ell = a + t)
    (hms : m = b + s) (ht : 0 < t) (hs : 0 < s) :
    (grDegree t s : ℝ) / (grDegree ell m : ℝ) = grStayProb a b ell (ell + m) := by
  have hella : ell - a = t := by omega
  have hkb : ell + m - b = ell + s := by omega
  have hell_pos : 0 < ell := by omega
  have hm_pos : 0 < m := by omega
  have hA : (2 : ℝ) ^ ell - 1 ≠ 0 := by
    have := two_le_two_pow_of_pos hell_pos
    intro hcon
    linarith
  have hB : (2 : ℝ) ^ m * 2 - 2 ≠ 0 := by
    have := two_le_two_pow_of_pos hm_pos
    intro hcon
    linarith
  have hC : (2 : ℝ) ^ ell * 2 ^ m - 2 ^ ell ≠ 0 := by
    have h2 := two_le_two_pow_of_pos hm_pos
    have hpow : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
    intro hcon
    nlinarith
  rw [grDegree, grDegree, grStayProb, hella, hkb, Nat.cast_mul, Nat.cast_mul,
    cast_two_pow_sub_one, cast_two_pow_sub_one, cast_two_pow_succ_sub_two,
    cast_two_pow_succ_sub_two, pow_succ (2 : ℝ) s, pow_succ (2 : ℝ) m,
    pow_add (2 : ℝ) ell s, pow_add (2 : ℝ) ell m]
  field_simp

omit [DecidableEq V] in
/-- **Fact 1.7 of Khot–Minzer–Safra, exact finite form.** For `S ⊆ Gr[A,B]` nonempty with
`dim A = a`, `codim B = b`, `ell = a + t`, `dim B = ell + s` and `0 < t, s, m`,
`Φ(S) ≤ 1 - grStayProb a b ell (ell + m) · (μ_{A,B}(S) - (2 ^ (s+1) - 2)⁻¹)`. The slice is
itself a Grassmann graph with parameters `(t, s)`, and its own density edge bound contributes
the correction `(2 ^ (s+1) - 2)⁻¹`.

The proof is the paper's: transport `S` through the Definition 1.6 isomorphism
`grIntervalEquiv` into `Gr_{t,s}` on `B ⧸ A` (`grInsideMass_grIntervalImage`), apply that
graph's density edge bound (`grInsideMass_ge_density_sub`), and convert back with the degree
ratio, which is the stay probability (`grDegree_div_grDegree_eq_grStayProb`). `0 < t` is
required: at `t = 0` the slice is a single vertex and `grIntervalEquiv_adjacent_iff` fails. -/
theorem fact17 {A B : Submodule F2 V} (hAB : A ≤ B)
    {a b t s m : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (hBrank : Module.finrank F2 B = ell + s) (hbcodim : submoduleCodim B = b)
    (hk : Module.finrank F2 V = ell + m) (ht : 0 < t) (hs : 0 < s) (hm : 0 < m)
    {S : Finset (GrVertex ell V)} (hS : S.Nonempty) (hSsub : S ⊆ grSlice ell A B) :
    grExpansion m S ≤
      1 - grStayProb a b ell (ell + m) *
        (grLocalDensity S A B - ((2 : ℝ) ^ (s + 1) - 2)⁻¹) := by
  classical
  have : Fintype (intervalAmbient A B) := Fintype.ofFinite _
  have hms : m = b + s := by
    have := codim_add_of_finrank_eq hBrank hbcodim hk
    omega
  -- The slice graph is the Grassmann graph `Gr_{t,s}` on `B ⧸ A`.
  have hWrank : Module.finrank F2 (intervalAmbient A B) = t + s := by
    have h := finrank_intervalAmbient hAB
    rw [grCoorder, ha, hbcodim, hk] at h
    omega
  -- The transported set and its inside mass.
  have hcard := card_grIntervalImage hAB ha hell hSsub
  have hS' : (grIntervalImage hAB ha hell S).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Finset.card_pos.2 hS
  have hmass := grInsideMass_grIntervalImage hAB ha hell ht hs hm hS hSsub
  -- The degree ratio is the stay probability.
  rw [grDegree_div_grDegree_eq_grStayProb hell hms ht hs] at hmass
  -- The density edge bound of the slice graph, and the density identity.
  have hdens : grDensity (grIntervalImage hAB ha hell S) = grLocalDensity S A B := by
    rw [grDensity, grLocalDensity, hcard, Finset.inter_eq_left.2 hSsub,
      card_grSlice_eq_card_grVertex hAB ha hell]
  have hlow := grInsideMass_ge_density_sub (V := intervalAmbient A B) hWrank ht hs hS'
  rw [hdens] at hlow
  have hPnn : 0 ≤ grStayProb a b ell (ell + m) := by
    rw [← grDegree_div_grDegree_eq_grStayProb hell hms ht hs]
    positivity
  have := mul_le_mul_of_nonneg_left hlow hPnn
  rw [grExpansion, hmass]
  linarith

omit [DecidableEq V] in
/-- **Fact 1.7 of Khot–Minzer–Safra, the paper's shape with its error term made explicit.**
Under the hypotheses of `fact17`,
`Φ(S) ≤ 1 - μ_{A,B}(S) · 2^{-(a+b)} + (2^{-t} + 2^{-s} + (2^{s+1} - 2)⁻¹)`. -/
theorem fact17_paper_asymptotic_form {A B : Submodule F2 V} (hAB : A ≤ B)
    {a b t s m : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (hBrank : Module.finrank F2 B = ell + s) (hbcodim : submoduleCodim B = b)
    (hk : Module.finrank F2 V = ell + m) (ht : 0 < t) (hs : 0 < s) (hm : 0 < m)
    {S : Finset (GrVertex ell V)} (hS : S.Nonempty) (hSsub : S ⊆ grSlice ell A B) :
    grExpansion m S ≤
      1 - grLocalDensity S A B * ((2 : ℝ) ^ (a + b))⁻¹ +
        (((2 : ℝ) ^ t)⁻¹ + ((2 : ℝ) ^ s)⁻¹ + ((2 : ℝ) ^ (s + 1) - 2)⁻¹) := by
  have hmbs : b + ell + s = ell + m := codim_add_of_finrank_eq hBrank hbcodim hk
  have hfact := fact17 hAB ha hell hBrank hbcodim hk ht hs hm hS hSsub
  -- The sandwich on the exact stay probability.
  have hPlow := inv_two_pow_mul_le_grStayProb (ell := ell) (a := a) (b := b) hell ht hs
  have hPhigh := grStayProb_le_inv_two_pow (ell := ell) (a := a) (b := b) hell ht hs
  rw [hmbs] at hPlow hPhigh
  have hq0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (a + b))⁻¹ := by positivity
  have hq1 : ((2 : ℝ) ^ (a + b))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr (one_le_pow₀ (by norm_num))
  have hu0 : (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ := by positivity
  have hv0 : (0 : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹ := by positivity
  have hcden : (0 : ℝ) ≤ (2 : ℝ) ^ (s + 1) - 2 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using this
  have hc0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (s + 1) - 2)⁻¹ := inv_nonneg.mpr hcden
  have hd0 : (0 : ℝ) ≤ grLocalDensity S A B := grLocalDensity_nonneg S A B
  have hd1 : grLocalDensity S A B ≤ 1 := grLocalDensity_le_one S A B
  have hP1 : grStayProb a b ell (ell + m) ≤ 1 := hPhigh.trans hq1
  -- The additive form of the sandwich.
  have hlow : ((2 : ℝ) ^ (a + b))⁻¹ - ((2 : ℝ) ^ t)⁻¹ - ((2 : ℝ) ^ s)⁻¹ ≤
      grStayProb a b ell (ell + m) :=
    (sub_le_mul_one_sub_mul_one_sub hq0 hq1 hu0 hv0).trans hPlow
  have key : grLocalDensity S A B * ((2 : ℝ) ^ (a + b))⁻¹ - ((2 : ℝ) ^ t)⁻¹ -
      ((2 : ℝ) ^ s)⁻¹ - ((2 : ℝ) ^ (s + 1) - 2)⁻¹ ≤
        grStayProb a b ell (ell + m) *
          (grLocalDensity S A B - ((2 : ℝ) ^ (s + 1) - 2)⁻¹) := by
    rcases le_or_gt (grLocalDensity S A B - ((2 : ℝ) ^ (s + 1) - 2)⁻¹) 0 with hdc | hdc
    · exact fact17_error_arith_of_nonpos (P := grStayProb a b ell (ell + m)) hq1 hu0 hv0 hd0
        hP1 hdc
    · exact fact17_error_arith_of_pos (P := grStayProb a b ell (ell + m)) hq1 hu0 hv0 hc0 hd1
        hlow hdc
  linarith

end Fact17

/-! ## The printed form of Fact 1.7 is false

The paper's displayed inequality `Φ(S) ≤ 1 - ε · 2^{-(a+b)}` is not only off by the
`O(2^{-ℓ})` factor it mentions: it fails outright, already in the degenerate case
`a = b = 0` (`A = ⊥`, `B = ⊤`), where it reduces to the parenthetical claim that "any set
of density `ε` inside a Grassmann graph has at least an `ε²` fraction of the edges inside
it (and hence has expansion at most `1 - ε`)".

A singleton refutes that claim: the Grassmann graph is loopless for `ℓ ≥ 1`, so a
singleton has no edge inside it and expansion exactly `1`, while its density is
`1 / |Gr_{k,ℓ}| > 0`. The correct replacement is `grInsideMass_ge_density_sub`, whose
negative correction `-(2^{m+1} - 2)⁻¹` absorbs this example.
-/

section Refutation

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A singleton has no edge inside it: the Grassmann graph is loopless for `ℓ ≥ 1`. -/
theorem grInsideCount_singleton (hell : 0 < ell) (L : GrVertex ell V) :
    grInsideCount ({L} : Finset (GrVertex ell V)) = 0 := by
  classical
  rw [grInsideCount, Finset.sum_singleton, Finset.filter_singleton,
    ite_eq_right (GrVertex.not_adjacent_self hell L)]
  rfl

omit [DecidableEq V] in
/-- Consequently a singleton has expansion exactly `1`, the worst possible value. -/
theorem grExpansion_singleton {m : ℕ} (hell : 0 < ell) (L : GrVertex ell V) :
    grExpansion m ({L} : Finset (GrVertex ell V)) = 1 := by
  rw [grExpansion, grInsideMass, grInsideCount_singleton hell, Nat.cast_zero, zero_div,
    sub_zero]

omit [DecidableEq V] in
/-- A singleton's density in the whole graph, i.e. in the slice `Gr[⊥, ⊤]`. -/
theorem grLocalDensity_singleton_bot_top (L : GrVertex ell V) :
    grLocalDensity ({L} : Finset (GrVertex ell V)) ⊥ ⊤ =
      ((Fintype.card (GrVertex ell V) : ℝ))⁻¹ := by
  classical
  rw [grLocalDensity, grSlice_bot_top, Finset.inter_univ, Finset.card_singleton,
    Finset.card_univ, Nat.cast_one, inv_eq_one_div]

omit [Fintype V] [DecidableEq V] in
/-- The co-order of the trivial zoom-in/zoom-out pair is `0`. -/
@[simp] theorem grCoorder_bot_top :
    grCoorder (⊥ : Submodule F2 V) (⊤ : Submodule F2 V) = 0 := by
  rw [grCoorder, submoduleCodim_top, finrank_bot]

end Refutation

/-- The plane `F₂ × F₂` has dimension `1 + 1`. -/
theorem finrank_f2_prod_f2 : Module.finrank F2 (F2 × F2) = 1 + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- The line `F₂ × 0` inside the plane `F₂ × F₂`: a vertex of `Gr_{2,1}`. -/
def refutationLine : GrVertex 1 (F2 × F2) :=
  ⟨LinearMap.range (LinearMap.inl F2 F2 F2), by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]⟩

/-- **The printed form of Fact 1.7 is false**, even restricted to Grassmann graphs with
`0 < ℓ`, `0 < m` and to the trivial zoom pair `(⊥, ⊤)`. The witness is a singleton in `Gr_{2,1}`,
which is loopless, so its expansion is `1` while the printed bound is `< 1`.

See `fact17` for the exact finite replacement and `Grassmann/Pseudorandom/ERRATA.md` entry E22. -/
theorem not_fact17_printed_form :
    ¬ ∀ (ell m : ℕ) (V : Type) [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V],
        0 < ell → 0 < m → Module.finrank F2 V = ell + m →
        ∀ (A B : Submodule F2 V) (S : Finset (GrVertex ell V)),
          A ≤ B → S.Nonempty → S ⊆ grSlice ell A B →
          grExpansion m S ≤
            1 - grLocalDensity S A B * ((2 : ℝ) ^ grCoorder A B)⁻¹ := by
  classical
  intro h
  have hcard : 0 < Fintype.card (GrVertex 1 (F2 × F2)) :=
    Fintype.card_pos_iff.mpr ⟨refutationLine⟩
  have hbound :=
    h 1 1 (F2 × F2) one_pos one_pos finrank_f2_prod_f2 ⊥ ⊤ {refutationLine} bot_le
      (Finset.singleton_nonempty _) (by rw [grSlice_bot_top]; exact Finset.subset_univ _)
  rw [grExpansion_singleton one_pos, grLocalDensity_singleton_bot_top, grCoorder_bot_top,
    pow_zero, inv_one, mul_one] at hbound
  have hpos : 0 < ((Fintype.card (GrVertex 1 (F2 × F2)) : ℝ))⁻¹ := by
    simpa using inv_pos.mpr (by exact_mod_cast hcard : (0 : ℝ) < Fintype.card _)
  linarith

end Grassmann.Pseudorandom
