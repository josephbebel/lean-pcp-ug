import Slice.Harmonic.Extension.Filtration

/-!
# Degree bound for harmonic extensions

If `f : Slice n r → ℝ` has no slice Fourier components above degree `d`, then its harmonic
extension is a multilinear polynomial of degree at most `d` (`harmonicExtension_hasDegreeAtMost`).
The main step is `harmonicExtension_degreeProj_hasDegreeAtMost`: the harmonic extension of the
degree-`s` component `degreeProj s f` has degree at most `s` (part of Dunkl's theorem, Lemma 3.1
of Filmus, Kindler, Mossel and Wimmer (FKMW), *Invariance principle on the slice*). The file also
treats the degree-1 case explicitly via coordinate differences `x_i - x_j`.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice
open Boolean

open scoped BigOperators

noncomputable section

/-! ### Coordinate differences: the case `s = 1` of Dunkl's theorem

For s=1, degreeSubspace 1 consists of linear combinations of coordinate indicators. The
centered coordinate indicators `ψ_i - ψ_j = (x_i - r/n) - (x_j - r/n) = x_i - x_j`
lift to the cube coordinate difference `x_i - x_j`, which is:
- Multilinear: linear in each variable
- Harmonic: ∑_k ∂/∂x_k (x_i - x_j) = ∑_k (δ_{ki} - δ_{kj}) = 1 - 1 = 0
- Degree 1: a linear function in the coordinates
-/

/-- Cube coordinate function: the i-th coordinate projection. -/
@[reducible] def cubeCoord (i : Fin n) : (Fin n → ℝ) → ℝ := fun x => x i

/-- Cube coordinate difference: x_i - x_j. On the slice it agrees with
`coordIndicator i - coordIndicator j` (`cubeCoordDiff_agree_on_slice`); it is harmonic,
multilinear and of degree at most 1, so for `1 ≤ min r (n-r)` it is the harmonic extension of
that difference. -/
def cubeCoordDiff (i j : Fin n) : (Fin n → ℝ) → ℝ := fun x => x i - x j

/-- The cube coordinate difference is multilinear. -/
lemma cubeCoordDiff_isMultilinear (i j : Fin n) : IsMultilinearFn (cubeCoordDiff i j) := by
  intro k x t
  unfold cubeCoordDiff
  simp only [Function.update_apply]
  split_ifs <;> ring

/-- The cube coordinate difference is harmonic:
∑_k [(x_i - x_j)[k:=1] - (x_i - x_j)[k:=0]] = 1 - 1 = 0.

Proof: for each coordinate `c`, `∑_k (x[k:=1] c - x[k:=0] c) = 1`, since only `k = c`
contributes; subtract the sums for `c = i` and `c = j`. -/
lemma cubeCoordDiff_isHarmonic (i j : Fin n) : IsHarmonicFn (cubeCoordDiff i j) := by
  intro x
  simp only [cubeCoordDiff]
  have h_rearrange : ∑ k : Fin n, ((Function.update x k 1) i - (Function.update x k 1) j -
      ((Function.update x k 0) i - (Function.update x k 0) j)) =
    ∑ k : Fin n, ((Function.update x k 1) i - (Function.update x k 0) i) -
    ∑ k : Fin n, ((Function.update x k 1) j - (Function.update x k 0) j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h_rearrange]
  -- `∑_k (x[k:=1] c - x[k:=0] c) = 1`: only `k = c` contributes.
  have h_sum_coord : ∀ c : Fin n, ∑ k : Fin n,
      ((Function.update x k 1) c - (Function.update x k 0) c) = 1 := by
    intro c
    have h_term : ∀ k : Fin n, (Function.update x k 1) c - (Function.update x k 0) c =
        if k = c then (1 : ℝ) else 0 := by
      intro k
      by_cases hkc : k = c
      · subst hkc; simp only [Function.update_self, ite_true]; ring
      · simp only [Function.update_of_ne (Ne.symm hkc), hkc, ite_false]; ring
    simp_rw [h_term]
    rw [Finset.sum_ite_eq' Finset.univ c (fun _ => (1 : ℝ))]
    simp
  rw [h_sum_coord i, h_sum_coord j]
  ring

/-- The cube coordinate difference agrees with the slice coordinate difference on slice points.
For S ∈ Slice(n, r), the indicator vector 1_S has (1_S)_k = 1 iff k ∈ S.
So (cubeCoordDiff i j)(1_S) = 1_{i ∈ S} - 1_{j ∈ S} = (coordIndicator i - coordIndicator j)(S). -/
lemma cubeCoordDiff_agree_on_slice (i j : Fin n) (S : Slice n r) :
    cubeCoordDiff i j (fun k => if k ∈ S.val then 1 else 0) =
      coordIndicator i S - coordIndicator j S := by
  simp only [cubeCoordDiff, coordIndicator]

/-- The alternating sum over all subsets of a nonempty set vanishes:
∑_{T ⊆ S} (-1)^{|S|-|T|} = 0 when |S| ≥ 1.

Proof: fix `a ∈ S`; `T ↦ T \ {a}` matches the subsets containing `a` with those that do not,
and matched terms have opposite signs. -/
lemma alternating_sum_subsets_eq_zero {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) = 0 := by
  have hcard_pos : 0 < S.card := Finset.Nonempty.card_pos hS
  obtain ⟨a, ha⟩ := hS
  -- Split sum into T ∋ a and T ∌ a
  have h_split : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) =
      ∑ T ∈ S.powerset.filter (fun T => a ∈ T), (-1 : ℝ) ^ (S.card - T.card) +
      ∑ T ∈ S.powerset.filter (fun T => a ∉ T), (-1 : ℝ) ^ (S.card - T.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun T => a ∈ T)]
  rw [h_split]
  -- Bijection: T ↦ T \ {a} from {T ⊆ S : a ∈ T} to {T ⊆ S : a ∉ T}
  -- The sums are negatives of each other
  have h_neg : ∑ T ∈ S.powerset.filter (fun T => a ∈ T), (-1 : ℝ) ^ (S.card - T.card) =
      - ∑ T ∈ S.powerset.filter (fun T => a ∉ T), (-1 : ℝ) ^ (S.card - T.card) := by
    let f : Finset α → Finset α := fun T => T.erase a
    let g : Finset α → Finset α := fun T => insert a T
    have hf_mem : ∀ T ∈ S.powerset.filter (fun T => a ∈ T), f T ∈ S.powerset.filter (fun T => a ∉ T) := by
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      constructor
      · intro x hx
        rw [Finset.mem_erase] at hx
        exact hT.1 hx.2
      · exact Finset.notMem_erase a T
    have hg_mem : ∀ T ∈ S.powerset.filter (fun T => a ∉ T), g T ∈ S.powerset.filter (fun T => a ∈ T) := by
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      constructor
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact hT.1 hx
      · exact Finset.mem_insert_self a T
    have hfg : ∀ T ∈ S.powerset.filter (fun T => a ∉ T), f (g T) = T := by
      intro T hT
      simp only [Finset.mem_filter] at hT
      simp only [f, g, Finset.erase_insert hT.2]
    have hgf : ∀ T ∈ S.powerset.filter (fun T => a ∈ T), g (f T) = T := by
      intro T hT
      simp only [Finset.mem_filter] at hT
      simp only [f, g, Finset.insert_erase hT.2]
    -- Transform LHS to ∑ over filter(a∉T) with negated summand
    have h_bij : ∑ T ∈ S.powerset.filter (fun T => a ∈ T), (-1 : ℝ) ^ (S.card - T.card) =
        ∑ T ∈ S.powerset.filter (fun T => a ∉ T), - (-1 : ℝ) ^ (S.card - T.card) := by
      refine Finset.sum_bij' (fun T _ => f T) (fun T _ => g T) hf_mem hg_mem hgf hfg ?_
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      -- f T = T.erase a, so |f T| = |T| - 1
      have hf_card : (f T).card = T.card - 1 := Finset.card_erase_of_mem hT.2
      have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨a, hT.2⟩
      have hT_le : T.card ≤ S.card := Finset.card_le_card hT.1
      have h_exp : S.card - (f T).card = S.card - T.card + 1 := by
        rw [hf_card]
        omega
      rw [h_exp]
      have h_pow : (-1 : ℝ) ^ (S.card - T.card + 1) = - (-1 : ℝ) ^ (S.card - T.card) := by
        rw [pow_succ]; ring
      rw [h_pow]; ring
    rw [h_bij, Finset.sum_neg_distrib]
  rw [h_neg]
  ring

/-- For a ∈ S with |S| ≥ 2, the "indicator Möbius sum" vanishes:
∑_{T ⊆ S} (-1)^{|S|-|T|} · 1_{a ∈ T} = 0.

This is because ∑_{T ⊆ S, a ∈ T} (-1)^{|S|-|T|} = ∑_{T' ⊆ S\{a}} (-1)^{|S\{a}|-|T'|} = 0
when |S \ {a}| ≥ 1, i.e., when |S| ≥ 2. -/
lemma indicator_moebius_sum_eq_zero {α : Type*} [DecidableEq α]
    (S : Finset α) (a : α) (ha : a ∈ S) (hS : 2 ≤ S.card) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (if a ∈ T then 1 else 0) = 0 := by
  -- Only subsets containing a contribute
  have h_filter : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (if a ∈ T then 1 else 0) =
      ∑ T ∈ S.powerset.filter (fun T => a ∈ T), (-1 : ℝ) ^ (S.card - T.card) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases haT : a ∈ T <;> simp [haT]
  rw [h_filter]
  -- Bijection: T ↦ T \ {a} from {T ⊆ S : a ∈ T} to powerset of S \ {a}
  let S' := S.erase a
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem ha
  have hS'_nonempty : S'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : S.card - 1 = 0 := by rw [← hS'_card, h, Finset.card_empty]
    omega
  -- Reindex the sum over S'.powerset
  have h_reindex : ∑ T ∈ S.powerset.filter (fun T => a ∈ T), (-1 : ℝ) ^ (S.card - T.card) =
      ∑ T' ∈ S'.powerset, (-1 : ℝ) ^ (S'.card - T'.card) := by
    -- Each T with a ∈ T corresponds to T' = T \ {a} ⊆ S' = S \ {a}
    -- And |S| - |T| = |S| - (|T'| + 1) = (|S| - 1) - |T'| = |S'| - |T'|
    let f : Finset α → Finset α := fun T => T.erase a
    let g : Finset α → Finset α := fun T' => insert a T'
    have hfg : ∀ T' ∈ S'.powerset, f (g T') = T' := by
      intro T' hT'
      rw [Finset.mem_powerset] at hT'
      have hna : a ∉ T' := by
        intro ha'
        have := hT' ha'
        simp [S'] at this
      simp only [f, g, Finset.erase_insert hna]
    have hgf : ∀ T ∈ S.powerset.filter (fun T => a ∈ T), g (f T) = T := by
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      simp only [f, g, Finset.insert_erase hT.2]
    have hg_mem : ∀ T' ∈ S'.powerset, g T' ∈ S.powerset.filter (fun T => a ∈ T) := by
      intro T' hT'
      simp only [Finset.mem_filter, Finset.mem_powerset, g]
      constructor
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact ha
        · rw [Finset.mem_powerset] at hT'
          have := hT' hx
          simp only [S', Finset.mem_erase] at this
          exact this.2
      · exact Finset.mem_insert_self a T'
    have hf_mem : ∀ T ∈ S.powerset.filter (fun T => a ∈ T), f T ∈ S'.powerset := by
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      simp only [Finset.mem_powerset, f, S']
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, hT.1 hx.2⟩
    have h_bij : ∑ T ∈ S.powerset.filter (fun T => a ∈ T), (-1 : ℝ) ^ (S.card - T.card) =
        ∑ T' ∈ S'.powerset, (-1 : ℝ) ^ (S'.card - T'.card) := by
      refine Finset.sum_bij' (fun T _ => f T) (fun T' _ => g T') hf_mem hg_mem hgf hfg ?_
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      -- Show |S| - |T| = |S'| - |f T|
      have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨a, hT.2⟩
      have hT_card : T.card = (f T).card + 1 := by
        simp only [f]
        rw [Finset.card_erase_of_mem hT.2]
        omega
      have hT_le : T.card ≤ S.card := Finset.card_le_card hT.1
      have h_eq : S.card - T.card = S'.card - (f T).card := by
        rw [hS'_card, hT_card]
        omega
      simp only [h_eq]
    rw [h_bij]
  rw [h_reindex]
  exact alternating_sum_subsets_eq_zero S' hS'_nonempty

/-- For a ∉ S, the "indicator Möbius sum" vanishes trivially. -/
lemma indicator_moebius_sum_eq_zero_of_not_mem {α : Type*} [DecidableEq α]
    (S : Finset α) (a : α) (ha : a ∉ S) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (if a ∈ T then 1 else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro T hT
  rw [Finset.mem_powerset] at hT
  have : a ∉ T := fun h => ha (hT h)
  simp [this]

/-- The Möbius coefficient of a coordinate function x_i at a set S with |S| ≥ 2 is zero. -/
lemma moebiusCoeff_coord_eq_zero (i : Fin n) (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      (if i ∈ T then 1 else 0) = 0 := by
  by_cases hi : i ∈ S
  · exact indicator_moebius_sum_eq_zero S i hi hS
  · exact indicator_moebius_sum_eq_zero_of_not_mem S i hi

/-- The polynomial representation of the coordinate difference has degree at most 1: its Möbius
coefficient at every set `S` with `|S| ≥ 2` vanishes. -/
lemma toMultilinearPoly_cubeCoordDiff_hasDegreeAtMost_one (i j : Fin n) :
    (toMultilinearPoly (cubeCoordDiff i j)).hasDegreeAtMost 1 := by
  intro S hS
  simp only [toMultilinearPoly_coeff, cubeCoordDiff]
  -- The coefficient is ∑_{T ⊆ S} (-1)^{|S|-|T|} (1_T(i) - 1_T(j))
  -- = ∑_{T ⊆ S} (-1)^{|S|-|T|} 1_T(i) - ∑_{T ⊆ S} (-1)^{|S|-|T|} 1_T(j)
  -- Both sums are 0 when |S| ≥ 2
  have h_expand : ∀ T : Finset (Fin n),
      indicatorVec T i - indicatorVec T j =
        (if i ∈ T then (1 : ℝ) else 0) - (if j ∈ T then 1 else 0) := by
    intro T
    simp only [indicatorVec]
  have h1 : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (indicatorVec T i - indicatorVec T j) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        ((if i ∈ T then (1 : ℝ) else 0) - (if j ∈ T then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro T _
    rw [h_expand]
  rw [h1]
  have h2 : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      ((if i ∈ T then (1 : ℝ) else 0) - (if j ∈ T then 1 else 0)) =
    ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card) * (if i ∈ T then 1 else 0) -
        (-1 : ℝ) ^ (S.card - T.card) * (if j ∈ T then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [h2]
  rw [Finset.sum_sub_distrib]
  rw [moebiusCoeff_coord_eq_zero i S hS, moebiusCoeff_coord_eq_zero j S hS]
  ring

open Slice.Fourier in
/-- **Dunkl's theorem (structural lemma)**: for `0 < r < n` and `s ≤ maxDeg n r`, the harmonic
extension of a degree-s eigenspace component has polynomial degree at most s.

If `g = degreeProj s f` (the s-th Fourier component of f on the slice), then
`toMultilinearPoly(harmonicExtension g)` has degree at most s.

Functions in the s-th eigenspace of the Johnson walk (with eigenvalue λ_s) thus lift to harmonic
multilinear polynomials of degree at most s. The theorem does not assert pure degree.

**Proof** (FKMW Lemma 3.1): the s-th eigenspace lies in the polynomial filtration
`polyFilt n r s`. Restriction to the slice maps the harmonic multilinear polynomials of degree
`≤ s` injectively into `polyFilt n r s`, and the two spaces have the same dimension, so the
eigenspace component is the restriction of such a polynomial; by uniqueness this polynomial is
its harmonic extension.
-/
lemma harmonicExtension_degreeProj_hasDegreeAtMost (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (s : ℕ) (hs : s ≤ maxDeg n r) :
    (toMultilinearPoly (harmonicExtension (degreeProj s f))).hasDegreeAtMost s := by
  match s with
  | 0 =>
    -- s = 0: constant functions.
    exact harmonicExtension_degreeProj_zero_hasDegreeAtMost hr hrn f
  | s' + 1 =>
    classical
    -- Show that degreeProj (s'+1) f lies in `polyFilt n r (s'+1)` and that restriction from
    -- harmonic cube polynomials of degree ≤ s'+1 surjects onto `polyFilt n r (s'+1)`.
    have hs' : s' + 1 ≤ maxDeg n r := by simpa using hs
    -- Identify the eigenspace with the `polyLayer`, and hence with a subspace of `polyFilt`.
    have hEdeg_eq : _root_.Slice.Fourier.Edeg n r (s' + 1) = polyLayer n r (s' + 1) :=
      Edeg_eq_polyLayer n r (s' + 1) hr hrn (by simpa using hs')
    have hmemE : degreeProj (s' + 1) f ∈ _root_.Slice.Fourier.Edeg n r (s' + 1) :=
      degreeProj_mem_Edeg hr hrn (s' + 1) hs' f
    have hmemPf : degreeProj (s' + 1) f ∈ _root_.Slice.Fourier.polyFilt n r (s' + 1) := by
      have hmemLayer : degreeProj (s' + 1) f ∈ polyLayer n r (s' + 1) := by
        simpa [hEdeg_eq] using hmemE
      exact (polyLayer_le_polyFilt n r (s' + 1)) hmemLayer
    -- Let H be the cube-harmonic polynomials of degree ≤ s'+1.
    let H : Submodule ℝ (MultilinearPoly n) :=
      harmonicSubmodule n ⊓ degreeLeSubmodule n (s' + 1)
    let φ : H →ₗ[ℝ] (Slice n r → ℝ) :=
      (restrictSlice (n := n) (r := r)).comp H.subtype
    -- The range of φ is contained in polyFilt n r (s'+1).
    have hrange_le : LinearMap.range φ ≤ _root_.Slice.Fourier.polyFilt n r (s' + 1) := by
      intro g hg
      rcases hg with ⟨p, rfl⟩
      have hp_mem : (p.1 : MultilinearPoly n) ∈ degreeLeSubmodule n (s' + 1) :=
        (Submodule.mem_inf.mp p.property).2
      have hp_deg : (p.1 : MultilinearPoly n).hasDegreeAtMost (s' + 1) := by
        exact hp_mem
      exact
        restrictSlice_mem_polyFilt_of_hasDegreeAtMost_degree (n := n) (r := r) p.1 (s' + 1) hp_deg
    -- φ is injective (uniqueness of harmonic polynomials of bounded degree from slice restriction).
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      -- `p - q` vanishes on the slice, so it is zero by
      -- `harmonic_multilinear_vanish_on_slice_eq_zero`.
      have hdiff_slice : ∀ S : Slice n r, (p.1 - q.1).eval (indicatorVec S.1) = 0 := by
        intro S
        have h := congrArg (fun g : Slice n r → ℝ => g S) hpq
        have h' : p.1.eval (indicatorVec S.1) = q.1.eval (indicatorVec S.1) := by
          simpa [φ, restrictSlice] using h
        have : p.1.eval (indicatorVec S.1) - q.1.eval (indicatorVec S.1) = 0 := sub_eq_zero.mpr h'
        simpa [eval_sub] using this
      let G : (Fin n → ℝ) → ℝ := (p.1 - q.1).eval
      have hG_multi : IsMultilinearFn G := by
        intro i x t
        simpa [G] using (MultilinearPoly.eval_update (p := p.1 - q.1) (x := x) (i := i) (t := t))
      have hG_harm : IsHarmonicFn G := by
        intro x
        have hp_harm : p.1 ∈ harmonicSubmodule n := (Submodule.mem_inf.mp p.property).1
        have hq_harm : q.1 ∈ harmonicSubmodule n := (Submodule.mem_inf.mp q.property).1
        have hp0 : harmonicOp (n := n) p.1 = 0 := by
          simpa [harmonicSubmodule, LinearMap.mem_ker] using hp_harm
        have hq0 : harmonicOp (n := n) q.1 = 0 := by
          simpa [harmonicSubmodule, LinearMap.mem_ker] using hq_harm
        have hdiff0 : harmonicOp (n := n) (p.1 - q.1) = 0 := by
          calc
            harmonicOp (n := n) (p.1 - q.1)
                = harmonicOp (n := n) p.1 - harmonicOp (n := n) q.1 := by
                    simp [map_sub]
            _ = 0 := by simp [hp0, hq0]
        have hdiff0' : (harmonicOp (n := n) (p.1 - q.1)).eval x = 0 := by
          have := congrArg (fun q : MultilinearPoly n => q.eval x) hdiff0
          simpa [MultilinearPoly.eval] using this
        have h := hdiff0'
        rw [harmonicOp_eval (p := (p.1 - q.1)) (x := x)] at h
        simpa [G] using h
      have hG_deg : ∃ q' : MultilinearPoly n,
          q'.hasDegreeAtMost (min r (n - r)) ∧ ∀ x, q'.eval x = G x := by
        refine ⟨p.1 - q.1, ?_, ?_⟩
        · intro S hS
          -- degree ≤ s'+1 ≤ min r (n-r)
          have hp_deg : p.1.hasDegreeAtMost (s' + 1) := by
            have hp_mem : p.1 ∈ degreeLeSubmodule n (s' + 1) := (Submodule.mem_inf.mp p.property).2
            exact hp_mem
          have hq_deg : q.1.hasDegreeAtMost (s' + 1) := by
            have hq_mem : q.1 ∈ degreeLeSubmodule n (s' + 1) := (Submodule.mem_inf.mp q.property).2
            exact hq_mem
          have hmin : s' + 1 ≤ min r (n - r) := by
            simpa [maxDeg] using hs'
          have hS' : s' + 1 < S.card := lt_of_le_of_lt hmin hS
          simp [hp_deg _ hS', hq_deg _ hS']
        · intro x
          simp [G]
      have hG_slice : ∀ S : Slice n r, G (fun i => if i ∈ S.1 then 1 else 0) = 0 := by
        intro S
        have : (p.1 - q.1).eval (indicatorVec S.1) = 0 := hdiff_slice S
        change (p.1 - q.1).eval (indicatorVec S.1) = 0
        exact this
      have hG_eq : G = 0 :=
        harmonic_multilinear_vanish_on_slice_eq_zero (n := n) (r := r) (Nat.le_of_lt hrn)
          G hG_harm hG_deg hG_slice
      have hpoly_zero : p.1 - q.1 = 0 := by
        -- use Möbius inversion uniqueness
        apply MultilinearPoly.eq_zero_of_eval_indicatorVec_zero
        intro S
        have := congrFun hG_eq (indicatorVec S)
        simpa [G] using this
      have hpq' : p.1 = q.1 := sub_eq_zero.mp hpoly_zero
      exact Subtype.ext hpq'
    -- Since H and polyFilt have the same finrank, range φ = polyFilt.
    have h2s : 2 * (s' + 1) ≤ n := by
      -- (s' + 1) ≤ r and (s' + 1) ≤ n - r
      have hmin : s' + 1 ≤ min r (n - r) := by simpa [maxDeg] using hs'
      have hr' : s' + 1 ≤ r := Nat.le_trans hmin (Nat.min_le_left r (n - r))
      have hnr' : s' + 1 ≤ n - r := Nat.le_trans hmin (Nat.min_le_right r (n - r))
      omega
    have hfinH : Module.finrank ℝ ↥H = Nat.choose n (s' + 1) := by
      simpa [H] using MultilinearPoly.finrank_harmonic_degreeLeSubmodule' n (s' + 1) h2s
    have hfinPf : Module.finrank ℝ (_root_.Slice.Fourier.polyFilt n r (s' + 1)) = Nat.choose n (s' + 1) := by
      have hdm : s' + 1 ≤ r := by
        have hmin : s' + 1 ≤ min r (n - r) := by simpa [maxDeg] using hs'
        exact Nat.le_trans hmin (Nat.min_le_left r (n - r))
      have hsum : s' + 1 + r ≤ n := by
        have hmin : s' + 1 ≤ min r (n - r) := by simpa [maxDeg] using hs'
        have hnr' : s' + 1 ≤ n - r := Nat.le_trans hmin (Nat.min_le_right r (n - r))
        exact Nat.add_le_of_le_sub (le_of_lt hrn) hnr'
      simpa using finrank_polyFilt_eq_choose n r (s' + 1) hdm hsum
    have hfinRange : Module.finrank ℝ (LinearMap.range φ) = Module.finrank ℝ ↥H := by
      simpa using (LinearMap.finrank_range_of_inj (f := φ) hφ_inj)
    have hdimEq :
        Module.finrank ℝ (LinearMap.range φ) = Module.finrank ℝ (_root_.Slice.Fourier.polyFilt n r (s' + 1)) := by
      rw [hfinRange, hfinH, hfinPf]
    have hrange_eq : LinearMap.range φ = _root_.Slice.Fourier.polyFilt n r (s' + 1) :=
      Submodule.eq_of_le_of_finrank_eq hrange_le hdimEq
    -- Find a harmonic polynomial p of degree ≤ s'+1 whose restriction equals degreeProj (s'+1) f.
    have hmemRange : degreeProj (s' + 1) f ∈ LinearMap.range φ := by
      have : degreeProj (s' + 1) f ∈ _root_.Slice.Fourier.polyFilt n r (s' + 1) := hmemPf
      simpa [hrange_eq] using this
    rcases hmemRange with ⟨p, hp⟩
    -- p is in H; it gives an alternative harmonic extension of degree ≤ s'+1.
    have hp_harm : p.1 ∈ harmonicSubmodule n := (Submodule.mem_inf.mp p.property).1
    have hp_deg : p.1 ∈ degreeLeSubmodule n (s' + 1) := (Submodule.mem_inf.mp p.property).2
    have hp_deg' : p.1.hasDegreeAtMost (s' + 1) := by
      exact hp_deg
    -- Build IsHarmonicExtension for p.1.eval.
    have hp_ext : IsHarmonicExtension (degreeProj (s' + 1) f) p.1.eval := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro S
        have h := congrArg (fun g : Slice n r → ℝ => g S) hp
        -- `φ p = degreeProj ...` is exactly the slice restriction equation.
        change p.1.eval (indicatorVec S.1) = f^{=s' + 1} S
        exact h
      · intro i x t
        simpa using (MultilinearPoly.eval_update (p := p.1) (x := x) (i := i) (t := t))
      · intro x
        have hp0 : harmonicOp (n := n) p.1 = 0 := by
          simpa [harmonicSubmodule, LinearMap.mem_ker] using hp_harm
        have hp0' : (harmonicOp (n := n) p.1).eval x = 0 := by
          rw [hp0]
          simp [MultilinearPoly.eval]
        simpa [MultilinearPoly.harmonicOp_eval (p := p.1) (x := x)] using hp0'
      ·
        -- Degree bound as required by `IsHarmonicExtension`.
        have hmin : s' + 1 ≤ min r (n - r) := by simpa [maxDeg] using hs'
        refine ⟨p.1, ?_, ?_⟩
        · intro S hS
          apply hp_deg' S
          exact lt_of_le_of_lt hmin hS
        · intro x
          rfl
    have hcanon : IsHarmonicExtension (degreeProj (s' + 1) f) (harmonicExtension (degreeProj (s' + 1) f)) :=
      harmonicExtension_spec (degreeProj (s' + 1) f)
    have huniq :
        harmonicExtension (degreeProj (s' + 1) f) = p.1.eval :=
      harmonicExtension_unique (n := n) (r := r) (Nat.le_of_lt hrn) (degreeProj (s' + 1) f)
        (harmonicExtension (degreeProj (s' + 1) f)) p.1.eval hcanon hp_ext
    -- By uniqueness, the canonical extension equals `p.1.eval`, so it has degree ≤ s'+1.
    have hto : toMultilinearPoly (harmonicExtension (degreeProj (s' + 1) f)) =
        toMultilinearPoly p.1.eval := by
      simp [huniq]
    rw [hto, toMultilinearPoly_eval_eq p.1]
    exact hp_deg'

open Slice.Fourier in
/-- For `0 < r < n` and `d ≤ min r (n-r)`: if `degreeProj s f = 0` for all `s > d`, then
`harmonicExtension f` has polynomial degree at most `d`. The proof writes the extension as the
sum of the extensions of the components `degreeProj s f`
(`toMultilinearPoly_harmonicExtension_spectral`) and applies
`harmonicExtension_degreeProj_hasDegreeAtMost` to each. -/
lemma harmonicExtension_hasDegreeAtMost_via_spectral (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ min r (n - r))
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    (toMultilinearPoly (harmonicExtension f)).hasDegreeAtMost d := by
  -- Spectral decomposition of the extension.
  rw [toMultilinearPoly_harmonicExtension_spectral hr hrn f]
  -- Terms with s ≤ d have degree ≤ s ≤ d; terms with s > d vanish since degreeProj s f = 0.
  intro S hS
  rw [MultilinearPoly.coeff_sum]
  apply Finset.sum_eq_zero
  intro s hs
  simp only [Finset.mem_range] at hs
  by_cases hsd : s ≤ d
  · -- Case s ≤ d: Dunkl's theorem.
    have hmaxdeg : s ≤ maxDeg n r := by
      unfold maxDeg
      simp only [Nat.min_def]
      split_ifs <;> omega
    have hdeg_s := harmonicExtension_degreeProj_hasDegreeAtMost hr hrn f s hmaxdeg
    exact hdeg_s S (by omega : s < S.card)
  · -- Case s > d: degreeProj s f = 0, so harmonicExtension is 0
    have hzero : degreeProj s f = 0 := hdeg s (by omega : d < s)
    simp only [hzero]
    rw [harmonicExtension_zero (n := n) (r := r) (Nat.le_of_lt hrn)]
    simp only [toMultilinearPoly_zero, coeff_zero]

/-! ### The degree bound in four steps

The degree bound for `harmonicExtension f` follows from four steps:
1. **Spectral decomposition**: `harmonicExtension f = ∑_s harmonicExtension (degreeProj s f)`
2. **Dunkl's theorem**: Each `harmonicExtension (degreeProj s f)` has polynomial degree ≤ s
3. **Zero components vanish**: If `degreeProj s f = 0`, then
   `harmonicExtension (degreeProj s f) = 0`
4. **Degree bound implies coeff vanishing**: If `hasDegreeAtMost p d`, then `coeff S = 0` for
   `|S| > d`

Step 2 is the substantial one; step 4 is the definition of `hasDegreeAtMost`. The lemmas below
restate the four steps under these names.
-/

/-- **Step 1**: Spectral decomposition of harmonicExtension (a restatement of
`harmonicExtension_spectral_decomp`): for `0 < r < n`,
`harmonicExtension f = ∑_s harmonicExtension (degreeProj s f)`. -/
lemma step1_spectral_decomposition (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    harmonicExtension f = fun x =>
      ∑ s ∈ Finset.range (maxDeg n r + 1), harmonicExtension (degreeProj s f) x :=
  harmonicExtension_spectral_decomp hr hrn f

/-- **Step 2**: Dunkl's theorem (a restatement of `harmonicExtension_degreeProj_hasDegreeAtMost`):
for `0 < r < n` and `s ≤ maxDeg n r`, the s-th eigenspace component lifts to a polynomial of
degree at most s. -/
lemma step2_dunkl_theorem (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (s : ℕ) (hs : s ≤ maxDeg n r) :
    (toMultilinearPoly (harmonicExtension (degreeProj s f))).hasDegreeAtMost s :=
  harmonicExtension_degreeProj_hasDegreeAtMost hr hrn f s hs

/-- **Step 3**: Zero eigenspace components contribute nothing.

If `degreeProj s f = 0`, then `harmonicExtension (degreeProj s f) = 0`, so the
corresponding term in the spectral sum vanishes. -/
lemma step3_zero_component_vanishes
    (hrn : r ≤ n) (f : Slice n r → ℝ) (s : ℕ) (hs : degreeProj s f = 0) :
    harmonicExtension (degreeProj s f) = 0 := by
  simp only [hs]
  exact harmonicExtension_zero (n := n) (r := r) hrn

/-- **Step 4**: Degree bound implies coefficient vanishing.

If a polynomial has degree at most d, then all coefficients for sets of size > d are zero
(the definition of `hasDegreeAtMost`). -/
lemma step4_degree_bound_implies_coeff_zero {n : ℕ} (p : MultilinearPoly n)
    (d : ℕ) (hdeg : p.hasDegreeAtMost d) (S : Finset (Fin n)) (hS : d < S.card) :
    p.coeff S = 0 :=
  hdeg S hS

/-! ### Main degree bound -/

/-- If f has no Fourier components above degree d on the slice (`degreeProj s f = 0` for
`s > d`) and `d ≤ min r (n-r)`, then the coefficients of `toMultilinearPoly (harmonicExtension f)`
vanish on sets of size > d.

For `0 < r < n` this is `harmonicExtension_hasDegreeAtMost_via_spectral`. In the degenerate
cases `r = 0` and `r ≥ n` the bound `min r (n-r)` is `0`, so `d = 0` and the degree bound in
`harmonicExtension_spec` already gives degree `0`.
-/
lemma harmonicExtension_coeff_zero_of_high_degree
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (S : Finset (Fin n)) (hS : d < S.card) :
    (toMultilinearPoly (harmonicExtension f)).coeff S = 0 := by
  classical
  by_cases hrn : r < n
  · by_cases hr0 : 0 < r
    · have hd' : d ≤ min r (n - r) := by
        simpa [harmonicExtensionDegree] using hd
      have hdegAtMost :=
        harmonicExtension_hasDegreeAtMost_via_spectral (n := n) (r := r) hr0 hrn f d hd' hdeg
      exact hdegAtMost S hS
    · -- r = 0, so d = 0 and the extension has degree 0
      have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
      subst hr0'
      have hd0 : d = 0 := by
        simpa [harmonicExtensionDegree] using hd
      subst hd0
      obtain ⟨p, hpdeg, hpeval⟩ := (harmonicExtension_spec f).degree_le
      have hpdeg0 : p.hasDegreeAtMost 0 := by
        simpa using (by simpa [harmonicExtensionDegree] using hpdeg : p.hasDegreeAtMost 0)
      have hpoly :
          toMultilinearPoly (harmonicExtension f) = p := by
        have hagree :
            ∀ x : Fin n → Bool,
              harmonicExtension f (fun i => if x i then 1 else 0) =
                p.eval (fun i => if x i then 1 else 0) := by
          intro x
          simpa using (hpeval (fun i => if x i then 1 else 0)).symm
        have h1 := toMultilinearPoly_eq_of_agree_on_bool (n := n) (F := harmonicExtension f) (G := p.eval) hagree
        simpa [toMultilinearPoly_eval_eq p] using h1
      have : (toMultilinearPoly (harmonicExtension f)).hasDegreeAtMost 0 := by
        rw [hpoly]
        exact hpdeg0
      exact this S (by simpa using hS)
  · -- r ≥ n, so n - r = 0 and d = 0
    have hr_ge : n ≤ r := Nat.le_of_not_gt hrn
    have hd0 : d = 0 := by
      have : harmonicExtensionDegree f = 0 := by
        simp [harmonicExtensionDegree, Nat.sub_eq_zero_of_le hr_ge]
      have : d ≤ 0 := by
        simpa [this] using hd
      exact Nat.le_zero.mp this
    subst hd0
    -- As above: the degree bound from `harmonicExtension_spec` is `min r (n-r) = 0`.
    obtain ⟨p, hpdeg, hpeval⟩ := (harmonicExtension_spec f).degree_le
    have hpdeg0 : p.hasDegreeAtMost 0 := by
      simp [Nat.sub_eq_zero_of_le hr_ge] at hpdeg
      simpa using hpdeg
    have hpoly :
        toMultilinearPoly (harmonicExtension f) = p := by
      have hagree :
          ∀ x : Fin n → Bool,
            harmonicExtension f (fun i => if x i then 1 else 0) =
              p.eval (fun i => if x i then 1 else 0) := by
        intro x
        simpa using (hpeval (fun i => if x i then 1 else 0)).symm
      have h1 := toMultilinearPoly_eq_of_agree_on_bool (n := n) (F := harmonicExtension f) (G := p.eval) hagree
      simpa [toMultilinearPoly_eval_eq p] using h1
    have : (toMultilinearPoly (harmonicExtension f)).hasDegreeAtMost 0 := by
      rw [hpoly]
      exact hpdeg0
    exact this S (by simpa using hS)

/-- **Main theorem**: if `d ≤ min r (n-r)` and f has slice Fourier degree ≤ d
(`degreeProj s f = 0` for all `s > d`), then `toMultilinearPoly (harmonicExtension f)` has
polynomial degree ≤ d. -/
theorem harmonicExtension_hasDegreeAtMost
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    (toMultilinearPoly (harmonicExtension f)).hasDegreeAtMost d := by
  intro S hS
  exact harmonicExtension_coeff_zero_of_high_degree f d hd hdeg S hS

end
end Slice
