import Slice.BKM.Gap.JuntaWalkBound
import Slice.BKM.Gap.EquivariantCompression

/-!
# The isoperimetric comparison: junta degree versus the transposition Dirichlet form

This file proves the comparison used in the proof of Theorem B of the notes on the
Braverman–Khot–Minzer (BKM) balanced multislice (see `Slice.BKM.Gap.Basic`),

`h ⊥ V_{≤m}  ⟹  D(h) ≥ c (m/N) ‖h‖²`,

where `D` is the transposition Dirichlet form (`dirichlet_ge_of_perp_lowDegE`).  Together with
the level bound of Section 6 it gives the Dirichlet-form estimate `walkE_ge_sub_dirichlet` of
`Slice.BKM.Gap.TheoremBHalf`.

The proof is elementary and needs no representation theory.  It rests on an *exact* identity for
completely degenerate juntas: if `g` is a `J`-junta with `|J| = k` orthogonal to every
`(k-1)`-junta, and `i ∈ J`, then

`∑_{j ∉ J∖{i}} g(x with coordinates i and j swapped) = 0`   for every vertex `x`,

because as `j` ranges over the complement of `J∖{i}` the swapped words sample the fibre of `x`
over `J∖{i}` with exactly the fibre's own colour frequencies (`FillCount.fiber_one_point`), and
`g` has vanishing conditional sums on that fibre.  Splitting the transposition average by whether
each coordinate lies in `J` then gives

`D(g) ≥ 2k(N-k+1)/N² · ‖g‖²`,

which is the sharp Frobenius eigenvalue bound, obtained by counting.  Compression
(`Slice.BKM.Gap.EquivariantCompression`, applied to `τ̄ + I`) transports it from juntas to the
whole level space, and a downward induction along the filtration finishes.

The degeneration of `2k(N-k+1)/N²` as `k → N` never happens: `(lowDegE n (4n))ᗮ = ⊥`, because a
vertex is *determined* by its restriction to the complement of its own colour-`0` set, which has
`4n` elements.  So all levels satisfy `k ≤ 4n`, i.e. `N - k + 1 ≥ 2n + 1` -- the combinatorial
form of "only partitions with at most three rows occur".
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators InnerProductSpace

/-! ### Vertices as fillings -/

/-- The balanced colour profile: `2n` coordinates of each of the three colours. -/
def vertexProfile (n : ℕ) : Fin 3 → ℕ := fun _ => 2 * n

lemma mem_fills_vertexProfile {n : ℕ} {z : Fin (6 * n) → Fin 3} :
    z ∈ fills (Fin (6 * n)) (vertexProfile n)
      ↔ ∀ a : Fin 3, (Finset.univ.filter (fun i => z i = a)).card = 2 * n := by
  rw [mem_fills]
  rfl

lemma card_filter_vertex_eq {n : ℕ} (Q : (Fin (6 * n) → Fin 3) → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun z : MultiSlice n => Q z.1)).card
      = ((fills (Fin (6 * n)) (vertexProfile n)).filter Q).card := by
  classical
  refine Finset.card_bij' (fun z _ => z.1)
    (fun z hz => (⟨z, mem_fills_vertexProfile.mp (Finset.mem_of_mem_filter _ hz)⟩ : MultiSlice n))
    ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_filter.mpr ⟨mem_fills_vertexProfile.mpr z.2, (Finset.mem_filter.mp hz).2⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  · intro z _
    rfl
  · intro z _
    rfl

/-! ### The exact swap identity for a completely degenerate junta -/

/-- Grouping a sum whose summand factors through a statistic. -/
lemma sum_group_const {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (m : ι → κ) (F : ι → ℝ) (H : κ → ℝ)
    (hF : ∀ a ∈ S, F a = H (m a)) :
    ∑ a ∈ S, F a = ∑ c : κ, ((S.filter (fun a => m a = c)).card : ℝ) * H c := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset κ))
    (g := m) (f := F) (fun a _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hconst : ∀ a ∈ S.filter (fun a => m a = c), F a = H c := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [hF a ha.1, ha.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- **The exact swap identity.**  For a completely degenerate `k`-junta `g` and `i ∈ J`, summing
`g` over the words obtained from `x` by swapping coordinate `i` with any coordinate outside
`J ∖ {i}` gives zero. -/
theorem degenJunta_swap_sum_erase {n k : ℕ} (J : Finset (Fin (6 * n))) (hJ : J.card = k)
    (g : FnSpace n) (hg : g ∈ degenJuntaE n J k)
    (i : Fin (6 * n)) (hi : i ∈ J) (x : MultiSlice n) :
    ∑ j ∈ (J.erase i)ᶜ, (WithLp.ofLp g) (coordAct n (Equiv.swap i j) x) = 0 := by
  classical
  set K : Finset (Fin (6 * n)) := J.erase i with hK
  set f : MultiSlice n → ℝ := WithLp.ofLp g with hf
  have hgJ : IsJunta n J f := mem_juntaE.mp hg.1
  have hKcard : K.card = k - 1 := by rw [hK, Finset.card_erase_of_mem hi, hJ]
  -- the fibre of `x` over `K`
  set F : Finset (MultiSlice n) :=
    Finset.univ.filter (fun z : MultiSlice n => ∀ l ∈ K, z.1 l = x.1 l) with hF
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l _ => rfl⟩
  have hFzero : ∑ z ∈ F, f z = 0 := by
    have := sum_pattern_eq_zero hg.2 K (by omega) x.1
    exact this
  -- the constant value of `f` on the colour classes of the fibre
  set H : Fin 3 → ℝ := fun c =>
    if (F.filter (fun z : MultiSlice n => z.1 i = c)).card = 0 then 0
    else (∑ z ∈ F.filter (fun z : MultiSlice n => z.1 i = c), f z)
      / ((F.filter (fun z : MultiSlice n => z.1 i = c)).card : ℝ) with hH
  have hHval : ∀ (c : Fin 3) (z : MultiSlice n), z ∈ F → z.1 i = c → f z = H c := by
    intro c z hz hzc
    set S := F.filter (fun w : MultiSlice n => w.1 i = c) with hS
    have hmem : z ∈ S := Finset.mem_filter.mpr ⟨hz, hzc⟩
    have hcard : S.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hmem
      exact absurd hmem (Finset.notMem_empty z)
    have hconst : ∀ w ∈ S, f w = f z := by
      intro w hw
      rw [hS, Finset.mem_filter] at hw
      refine hgJ w z (fun l hl => ?_)
      by_cases hli : l = i
      · subst hli
        rw [hw.2, hzc]
      · have hlK : l ∈ K := Finset.mem_erase.mpr ⟨hli, hl⟩
        rw [(Finset.mem_filter.mp hw.1).2 l hlK, (Finset.mem_filter.mp hz).2 l hlK]
    rw [hH]
    simp only [← hS, ite_eq_right hcard]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    field_simp
  -- the swapped words lie in the fibre, with the swapped colour at `i`
  have hswapF : ∀ j ∈ Kᶜ, coordAct n (Equiv.swap i j) x ∈ F := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l hl => ?_⟩
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    have hlj : l ≠ j := by
      intro hcon
      rw [Finset.mem_compl] at hj
      exact hj (hcon ▸ hl)
    show x.1 ((Equiv.swap i j).symm l) = x.1 l
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hli hlj]
  have hswapc : ∀ j : Fin (6 * n), (coordAct n (Equiv.swap i j) x).1 i = x.1 j := by
    intro j
    show x.1 ((Equiv.swap i j).symm i) = x.1 j
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
  -- both sums, grouped by colour
  have hLHS : ∑ j ∈ Kᶜ, f (coordAct n (Equiv.swap i j) x)
      = ∑ c : Fin 3, ((Kᶜ.filter (fun j => x.1 j = c)).card : ℝ) * H c := by
    refine sum_group_const Kᶜ (fun j => x.1 j) _ H (fun j hj => ?_)
    exact hHval (x.1 j) _ (hswapF j hj) (hswapc j)
  have hRHS : ∑ z ∈ F, f z
      = ∑ c : Fin 3, ((F.filter (fun z : MultiSlice n => z.1 i = c)).card : ℝ) * H c := by
    refine sum_group_const F (fun z : MultiSlice n => z.1 i) _ H (fun z hz => ?_)
    exact hHval (z.1 i) z hz rfl
  -- the proportionality of the two colour counts
  have hprop : ∀ c : Fin 3,
      ((6 * n - K.card) : ℕ) * (F.filter (fun z : MultiSlice n => z.1 i = c)).card
        = (Kᶜ.filter (fun j => x.1 j = c)).card * F.card := by
    intro c
    have hM : ∀ p : Fin 3,
        (Kᶜ.filter (fun j => x.1 j = p)).card + (K.filter (fun l => x.1 l = p)).card
          = vertexProfile n p := by
      intro p
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun l : Fin (6 * n) => x.1 l = p)) (p := fun l => l ∈ K)
      have h1 : (Finset.univ.filter (fun l : Fin (6 * n) => x.1 l = p)).filter (fun l => l ∈ K)
          = K.filter (fun l => x.1 l = p) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      have h2 : (Finset.univ.filter (fun l : Fin (6 * n) => x.1 l = p)).filter
          (fun l => ¬ l ∈ K) = Kᶜ.filter (fun j => x.1 j = p) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [h1, h2] at hsplit
      have hx2 : (Finset.univ.filter (fun l : Fin (6 * n) => x.1 l = p)).card = 2 * n := x.2 p
      show (Kᶜ.filter (fun j => x.1 j = p)).card + (K.filter (fun l => x.1 l = p)).card = 2 * n
      omega
    have hMsum : ∑ p : Fin 3, (Kᶜ.filter (fun j => x.1 j = p)).card
        = Fintype.card (Fin (6 * n)) - K.card := by
      have hcompl : ∑ p : Fin 3, (Kᶜ.filter (fun j => x.1 j = p)).card = Kᶜ.card := by
        have := Finset.card_eq_sum_card_fiberwise
          (s := Kᶜ) (t := (Finset.univ : Finset (Fin 3))) (f := fun j => x.1 j)
          (fun j _ => Finset.mem_univ _)
        exact this.symm
      rw [hcompl, Finset.card_compl]
    have hone := fiber_one_point (α := Fin (6 * n)) (vertexProfile n)
      (fun p => (Kᶜ.filter (fun j => x.1 j = p)).card) K x.1 hM hMsum i
      (by simp [hK]) c
    have hcard : Fintype.card (Fin (6 * n)) = 6 * n := by simp
    rw [hcard] at hone
    convert hone using 2
    · have e : (F.filter (fun z : MultiSlice n => z.1 i = c))
          = Finset.univ.filter (fun z : MultiSlice n =>
              (∀ a ∈ K, z.1 a = x.1 a) ∧ z.1 i = c) := by
        ext z
        simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e, card_filter_vertex_eq (fun φ => (∀ a ∈ K, φ a = x.1 a) ∧ φ i = c)]
      congr 1
      ext φ
      simp only [Finset.mem_filter]
    · have e : F = Finset.univ.filter (fun z : MultiSlice n => ∀ a ∈ K, z.1 a = x.1 a) := by
        ext z
        simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e, card_filter_vertex_eq (fun φ => ∀ a ∈ K, φ a = x.1 a)]
      congr 1
      ext φ
      simp only [Finset.mem_filter]
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨x, hxF⟩
  have hFposR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFpos
  have hkey : (F.card : ℝ) * ∑ j ∈ Kᶜ, f (coordAct n (Equiv.swap i j) x)
      = ((6 * n - K.card : ℕ) : ℝ) * ∑ z ∈ F, f z := by
    rw [hLHS, hRHS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have h := hprop c
    have hR : (((6 * n - K.card : ℕ) : ℝ)) *
        ((F.filter (fun z : MultiSlice n => z.1 i = c)).card : ℝ)
        = ((Kᶜ.filter (fun j => x.1 j = c)).card : ℝ) * (F.card : ℝ) := by
      exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) h
    calc (F.card : ℝ) * (((Kᶜ.filter (fun j => x.1 j = c)).card : ℝ) * H c)
        = (((Kᶜ.filter (fun j => x.1 j = c)).card : ℝ) * (F.card : ℝ)) * H c := by ring
      _ = ((((6 * n - K.card : ℕ) : ℝ)) *
            ((F.filter (fun z : MultiSlice n => z.1 i = c)).card : ℝ)) * H c := by rw [hR]
      _ = ((6 * n - K.card : ℕ) : ℝ) *
            (((F.filter (fun z : MultiSlice n => z.1 i = c)).card : ℝ) * H c) := by ring
  rw [hFzero, mul_zero] at hkey
  exact (mul_eq_zero.mp hkey).resolve_left (ne_of_gt hFposR)

/-- The complement form: summing over the coordinates *outside* `J` gives `-g x`. -/
theorem degenJunta_swap_sum_compl {n k : ℕ} (J : Finset (Fin (6 * n))) (hJ : J.card = k)
    (g : FnSpace n) (hg : g ∈ degenJuntaE n J k)
    (i : Fin (6 * n)) (hi : i ∈ J) (x : MultiSlice n) :
    ∑ j ∈ Jᶜ, (WithLp.ofLp g) (coordAct n (Equiv.swap i j) x) = -(WithLp.ofLp g) x := by
  classical
  have hset : (J.erase i)ᶜ = insert i Jᶜ := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and]
    constructor
    · intro h
      by_cases hj : j = i
      · exact Or.inl hj
      · exact Or.inr (fun hcon => hj (by
          exact absurd hcon (fun hjJ => (h (fun hc => hj hc)) hjJ)))
    · rintro (rfl | hj)
      · intro hne
        exact absurd rfl hne
      · intro _
        exact hj
  have hnot : i ∉ Jᶜ := by simp [hi]
  have h0 := degenJunta_swap_sum_erase J hJ g hg i hi x
  rw [hset, Finset.sum_insert hnot] at h0
  have hself : coordAct n (Equiv.swap i i) x = x := by
    apply Subtype.ext
    funext l
    show x.1 ((Equiv.swap i i).symm l) = x.1 l
    simp
  rw [hself] at h0
  linarith

/-! ### The transposition average as an operator on the Euclidean space

The transposition average `transAvgOp` is defined in `Slice.BKM.Gap.DirichletForm`, which imports
this file; the same operator is introduced here as `swapAvg`. -/

/-- The lazy transposition average of a function, as a plain function. -/
def swapAvg (n : ℕ) (h : MultiSlice n → ℝ) : MultiSlice n → ℝ :=
  fun x => Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
    h (coordAct n (Equiv.swap p.1 p.2) x))

lemma swapAvg_add (n : ℕ) (f g : MultiSlice n → ℝ) :
    swapAvg n (f + g) = swapAvg n f + swapAvg n g := by
  funext x
  show swapAvg n (f + g) x = swapAvg n f x + swapAvg n g x
  rw [swapAvg, swapAvg, swapAvg, ← Probability.avg_add]
  rfl

lemma swapAvg_smul (n : ℕ) (c : ℝ) (f : MultiSlice n → ℝ) :
    swapAvg n (c • f) = c • swapAvg n f := by
  funext x
  show swapAvg n (c • f) x = c * swapAvg n f x
  have hp : ∀ p : Fin (6 * n) × Fin (6 * n),
      (c • f) (coordAct n (Equiv.swap p.1 p.2) x)
        = c * f (coordAct n (Equiv.swap p.1 p.2) x) := fun _ => rfl
  rw [swapAvg, swapAvg, Probability.avg, Probability.avg, Finset.sum_congr rfl (fun p _ => hp p),
    ← Finset.mul_sum, mul_div_assoc]

/-- `τ̄` as a linear map on the Euclidean function space. -/
def transE (n : ℕ) : FnSpace n →ₗ[ℝ] FnSpace n where
  toFun v := (WithLp.toLp 2 (swapAvg n (WithLp.ofLp v)) : FnSpace n)
  map_add' u v := congrArg (WithLp.toLp 2) (swapAvg_add n (WithLp.ofLp u) (WithLp.ofLp v))
  map_smul' c v := congrArg (WithLp.toLp 2) (swapAvg_smul n c (WithLp.ofLp v))

@[simp] lemma transE_apply (n : ℕ) (v : FnSpace n) (x : MultiSlice n) :
    transE n v x = swapAvg n (WithLp.ofLp v) x := rfl

/-- The coordinate action of an involution reindexes a pairing. -/
lemma sum_coordAct_swap_symm (n : ℕ) (i j : Fin (6 * n)) (u v : MultiSlice n → ℝ) :
    ∑ x : MultiSlice n, u (coordAct n (Equiv.swap i j) x) * v x
      = ∑ x : MultiSlice n, u x * v (coordAct n (Equiv.swap i j) x) := by
  classical
  have hinv : ∀ x : MultiSlice n,
      coordAct n (Equiv.swap i j) (coordAct n (Equiv.swap i j) x) = x := by
    intro x
    apply Subtype.ext
    funext l
    show x.1 ((Equiv.swap i j).symm ((Equiv.swap i j).symm l)) = x.1 l
    rw [Equiv.symm_swap, Equiv.swap_apply_self]
  refine Fintype.sum_equiv (coordActAverageEquiv n (Equiv.swap i j)) _ _ (fun x => ?_)
  show u (coordAct n (Equiv.swap i j) x) * v x
    = u (coordAct n (Equiv.swap i j) x) * v (coordAct n (Equiv.swap i j)
        (coordAct n (Equiv.swap i j) x))
  rw [hinv x]

lemma transE_symmetric (n : ℕ) : (transE n).IsSymmetric := by
  classical
  intro u v
  have hinner : ∀ a b : FnSpace n, ⟪a, b⟫_ℝ = ∑ x : MultiSlice n, a x * b x := by
    intro a b
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner, hinner]
  have hL : ∑ x : MultiSlice n, transE n u x * v x
      = (∑ p : Fin (6 * n) × Fin (6 * n), ∑ x : MultiSlice n,
          (WithLp.ofLp u) (coordAct n (Equiv.swap p.1 p.2) x) * (WithLp.ofLp v) x)
        / (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) := by
    have hx : ∀ x : MultiSlice n, transE n u x * v x
        = (∑ p : Fin (6 * n) × Fin (6 * n),
            (WithLp.ofLp u) (coordAct n (Equiv.swap p.1 p.2) x) * (WithLp.ofLp v) x)
          / (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) := by
      intro x
      show swapAvg n (WithLp.ofLp u) x * (WithLp.ofLp v) x = _
      rw [swapAvg, Probability.avg, div_mul_eq_mul_div, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun x _ => hx x), ← Finset.sum_div]
    congr 1
    exact Finset.sum_comm
  have hR : ∑ x : MultiSlice n, u x * transE n v x
      = (∑ p : Fin (6 * n) × Fin (6 * n), ∑ x : MultiSlice n,
          (WithLp.ofLp u) x * (WithLp.ofLp v) (coordAct n (Equiv.swap p.1 p.2) x))
        / (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) := by
    have hx : ∀ x : MultiSlice n, u x * transE n v x
        = (∑ p : Fin (6 * n) × Fin (6 * n),
            (WithLp.ofLp u) x * (WithLp.ofLp v) (coordAct n (Equiv.swap p.1 p.2) x))
          / (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) := by
      intro x
      show (WithLp.ofLp u) x * swapAvg n (WithLp.ofLp v) x = _
      rw [swapAvg, Probability.avg, mul_div_assoc', Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x _ => hx x), ← Finset.sum_div]
    congr 1
    exact Finset.sum_comm
  rw [hL, hR]
  congr 1
  exact Finset.sum_congr rfl
    (fun p _ => sum_coordAct_swap_symm n p.1 p.2 (WithLp.ofLp u) (WithLp.ofLp v))

/-! ### Equivariance and level preservation -/

lemma coordAct_mul (n : ℕ) (τ ρ : Equiv.Perm (Fin (6 * n))) (x : MultiSlice n) :
    coordAct n τ (coordAct n ρ x) = coordAct n (τ * ρ) x := by
  apply Subtype.ext
  funext l
  show x.1 (ρ.symm (τ.symm l)) = x.1 ((τ * ρ).symm l)
  rfl

lemma actOnFun_swapAvg_comm (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (h : MultiSlice n → ℝ) :
    actOnFun n σ (swapAvg n h) = swapAvg n (actOnFun n σ h) := by
  classical
  funext x
  show swapAvg n h (coordAct n σ x)
    = Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
        (actOnFun n σ h) (coordAct n (Equiv.swap p.1 p.2) x))
  rw [swapAvg, Probability.avg, Probability.avg]
  congr 1
  refine (Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ (fun p => ?_)).symm
  show h (coordAct n σ (coordAct n (Equiv.swap p.1 p.2) x))
    = h (coordAct n (Equiv.swap (σ p.1) (σ p.2)) (coordAct n σ x))
  rw [coordAct_mul, coordAct_mul]
  congr 2
  rw [Equiv.swap_apply_apply]
  group

lemma actE_transE_comm (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n) :
    actE n σ (transE n v) = transE n (actE n σ v) :=
  congrArg (WithLp.toLp 2) (actOnFun_swapAvg_comm n σ (WithLp.ofLp v))

lemma transE_mem_lowDegE (n d : ℕ) (v : FnSpace n) (hv : v ∈ lowDegE n d) :
    transE n v ∈ lowDegE n d :=
  lowDegE_map_of_equivariant n (transE n) (fun σ w => actE_transE_comm n σ w) d v hv

/-- A symmetric operator preserves the orthogonal complement of an invariant subspace. -/
lemma mem_orthogonal_of_symm_invariant (n : ℕ) (R : FnSpace n →ₗ[ℝ] FnSpace n)
    (hsymm : R.IsSymmetric) (S : Submodule ℝ (FnSpace n))
    (hS : ∀ w ∈ S, R w ∈ S) (v : FnSpace n) (hv : v ∈ Sᗮ) : R v ∈ Sᗮ := by
  intro w hw
  have h := hsymm w v
  rw [← h]
  exact hv (R w) (hS w hw)

lemma transE_mem_levelE (n k : ℕ) (v : FnSpace n) (hv : v ∈ levelE n k) :
    transE n v ∈ levelE n k :=
  ⟨transE_mem_lowDegE n k v hv.1,
    mem_orthogonal_of_symm_invariant n (transE n) (transE_symmetric n) (lowDegE n (k - 1))
      (fun w hw => transE_mem_lowDegE n (k - 1) w hw) v hv.2⟩

/-! ### The Dirichlet form of a completely degenerate junta -/

lemma inner_eq_sum' {n : ℕ} (a b : FnSpace n) :
    ⟪a, b⟫_ℝ = ∑ x : MultiSlice n, a x * b x := inner_eq_sum a b

lemma inner_actE_eq_sum {n : ℕ} (a b : FnSpace n) (σ : Equiv.Perm (Fin (6 * n))) :
    ⟪a, actE n σ b⟫_ℝ
      = ∑ x : MultiSlice n, (WithLp.ofLp a) x * (WithLp.ofLp b) (coordAct n σ x) :=
  inner_eq_sum a (actE n σ b)

lemma inner_transE_eq (n : ℕ) (hn : 1 ≤ n) (u v : FnSpace n) :
    ⟪u, transE n v⟫_ℝ * ((6 * n : ℝ) ^ 2)
      = ∑ p : Fin (6 * n) × Fin (6 * n), ⟪u, actE n (Equiv.swap p.1 p.2) v⟫_ℝ := by
  classical
  have hcard : (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) = (6 * n : ℝ) ^ 2 := by
    simp [sq]
  have hx : ∀ x : MultiSlice n, u x * transE n v x
      = (∑ p : Fin (6 * n) × Fin (6 * n),
          (WithLp.ofLp u) x * (WithLp.ofLp v) (coordAct n (Equiv.swap p.1 p.2) x))
        / ((6 * n : ℝ) ^ 2) := by
    intro x
    show (WithLp.ofLp u) x * swapAvg n (WithLp.ofLp v) x = _
    rw [swapAvg, Probability.avg, hcard, mul_div_assoc', Finset.mul_sum]
  rw [inner_eq_sum', Finset.sum_congr rfl (fun x _ => hx x), ← Finset.sum_div,
    div_mul_cancel₀]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => (inner_actE_eq_sum u v _).symm)
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity

/-- **The Dirichlet lower bound on a completely degenerate junta.**  For `g` a `J`-junta with
`|J| = k` orthogonal to every `(k-1)`-junta,
`⟪g, τ̄ g⟫ · N² ≤ ((N-k)² + k² - 2k) ‖g‖² = (N² - 2k(N-k+1)) ‖g‖²` with `N = 6n`.  The proof
splits the coordinate pairs into four regions by membership in `J` and uses the exact swap
identity on the mixed ones. -/
theorem degenJunta_transE_bound {n k : ℕ} (hn : 1 ≤ n) (J : Finset (Fin (6 * n)))
    (hJ : J.card = k) (g : FnSpace n) (hg : g ∈ degenJuntaE n J k) :
    ⟪g, transE n g⟫_ℝ * ((6 * n : ℝ) ^ 2)
      ≤ (((6 * n : ℝ) - (k : ℝ)) ^ 2 + (k : ℝ) ^ 2 - 2 * (k : ℝ)) * ‖g‖ ^ 2 := by
  classical
  have hgJ : IsJunta n J (WithLp.ofLp g) := mem_juntaE.mp hg.1
  set F : Fin (6 * n) → Fin (6 * n) → ℝ :=
    fun i j => ⟪g, actE n (Equiv.swap i j) g⟫_ℝ with hFdef
  have hnormsq : ‖g‖ ^ 2 = ∑ x : MultiSlice n, ((WithLp.ofLp g) x) ^ 2 := norm_sq_eq_sum g
  -- the mixed region
  have hA : ∀ i ∈ J, ∑ j ∈ Jᶜ, F i j = -‖g‖ ^ 2 := by
    intro i hi
    have hstep : ∑ j ∈ Jᶜ, F i j
        = ∑ x : MultiSlice n, (WithLp.ofLp g) x *
            ∑ j ∈ Jᶜ, (WithLp.ofLp g) (coordAct n (Equiv.swap i j) x) := by
      rw [Finset.sum_congr rfl (fun j _ => inner_actE_eq_sum g g (Equiv.swap i j)),
        Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
    rw [hstep]
    have hpt : ∀ x : MultiSlice n,
        (WithLp.ofLp g) x * ∑ j ∈ Jᶜ, (WithLp.ofLp g) (coordAct n (Equiv.swap i j) x)
          = -((WithLp.ofLp g) x) ^ 2 := by
      intro x
      rw [degenJunta_swap_sum_compl J hJ g hg i hi x]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), hnormsq, ← Finset.sum_neg_distrib]
  -- the far region
  have hD : ∀ i ∈ Jᶜ, ∀ j ∈ Jᶜ, F i j = ‖g‖ ^ 2 := by
    intro i hi j hj
    rw [Finset.mem_compl] at hi hj
    have hpt : ∀ x : MultiSlice n,
        (WithLp.ofLp g) (coordAct n (Equiv.swap i j) x) = (WithLp.ofLp g) x := by
      intro x
      refine hgJ _ x (fun l hl => ?_)
      have hli : l ≠ i := fun hc => hi (hc ▸ hl)
      have hlj : l ≠ j := fun hc => hj (hc ▸ hl)
      show x.1 ((Equiv.swap i j).symm l) = x.1 l
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hli hlj]
    show ⟪g, actE n (Equiv.swap i j) g⟫_ℝ = ‖g‖ ^ 2
    rw [inner_actE_eq_sum g g (Equiv.swap i j), hnormsq]
    exact Finset.sum_congr rfl (fun x _ => by rw [hpt x]; ring)
  -- the crude bound
  have hC : ∀ i j, F i j ≤ ‖g‖ ^ 2 := by
    intro i j
    have h1 : |⟪g, actE n (Equiv.swap i j) g⟫_ℝ| ≤ ‖g‖ * ‖actE n (Equiv.swap i j) g‖ :=
      abs_real_inner_le_norm _ _
    have h2 : ‖actE n (Equiv.swap i j) g‖ = ‖g‖ := (actE n (Equiv.swap i j)).norm_map g
    rw [h2] at h1
    have := le_of_abs_le h1
    nlinarith [this]
  have hswapF : ∀ i j, F i j = F j i := by
    intro i j
    rw [hFdef]
    simp only [Equiv.swap_comm]
  -- decompose the double sum
  have hsplit : ∑ p : Fin (6 * n) × Fin (6 * n), F p.1 p.2
      = (∑ i ∈ J, ∑ j ∈ J, F i j) + (∑ i ∈ J, ∑ j ∈ Jᶜ, F i j)
        + ((∑ i ∈ Jᶜ, ∑ j ∈ J, F i j) + ∑ i ∈ Jᶜ, ∑ j ∈ Jᶜ, F i j) := by
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_add_sum_compl J (fun i => ∑ j : Fin (6 * n), F i j)]
    have hi : ∀ i : Fin (6 * n), ∑ j : Fin (6 * n), F i j
        = ∑ j ∈ J, F i j + ∑ j ∈ Jᶜ, F i j :=
      fun i => (Finset.sum_add_sum_compl J (F i)).symm
    rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_congr rfl (fun i _ => hi i),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- evaluate the four regions
  have hJc : Jᶜ.card = 6 * n - k := by rw [Finset.card_compl, hJ]; simp
  have hkle : k ≤ 6 * n := by
    rw [← hJ]
    have := Finset.card_le_univ J
    simpa using this
  have hJcR : (Jᶜ.card : ℝ) = (6 * n : ℝ) - (k : ℝ) := by
    rw [hJc]
    have : ((6 * n - k : ℕ) : ℝ) = (6 * n : ℝ) - (k : ℝ) := by
      push_cast [Nat.cast_sub hkle]
      ring
    exact this
  have e1 : ∑ i ∈ J, ∑ j ∈ Jᶜ, F i j = -((k : ℝ) * ‖g‖ ^ 2) := by
    rw [Finset.sum_congr rfl hA, Finset.sum_const, nsmul_eq_mul, hJ]
    ring
  have e2 : ∑ i ∈ Jᶜ, ∑ j ∈ J, F i j = -((k : ℝ) * ‖g‖ ^ 2) := by
    rw [← e1, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hswapF j i))
  have e3 : ∑ i ∈ Jᶜ, ∑ j ∈ Jᶜ, F i j = ((6 * n : ℝ) - (k : ℝ)) ^ 2 * ‖g‖ ^ 2 := by
    have : ∀ i ∈ Jᶜ, ∑ j ∈ Jᶜ, F i j = (Jᶜ.card : ℝ) * ‖g‖ ^ 2 := by
      intro i hi
      rw [Finset.sum_congr rfl (hD i hi), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hJcR]
    ring
  have e4 : ∑ i ∈ J, ∑ j ∈ J, F i j ≤ (k : ℝ) ^ 2 * ‖g‖ ^ 2 := by
    have hb : ∀ i ∈ J, ∑ j ∈ J, F i j ≤ (k : ℝ) * ‖g‖ ^ 2 := by
      intro i _
      have := Finset.sum_le_sum (fun j (_ : j ∈ J) => hC i j)
      rw [Finset.sum_const, nsmul_eq_mul, hJ] at this
      exact this
    have := Finset.sum_le_sum hb
    rw [Finset.sum_const, nsmul_eq_mul, hJ] at this
    calc ∑ i ∈ J, ∑ j ∈ J, F i j ≤ (k : ℝ) * ((k : ℝ) * ‖g‖ ^ 2) := this
      _ = (k : ℝ) ^ 2 * ‖g‖ ^ 2 := by ring
  rw [inner_transE_eq n hn, hsplit, e1, e2, e3]
  nlinarith [e4]

/-! ### From juntas to levels, by compression -/

lemma inner_transE_ge_neg (n : ℕ) (hn : 1 ≤ n) (g : FnSpace n) :
    -‖g‖ ^ 2 ≤ ⟪g, transE n g⟫_ℝ := by
  classical
  have hkey := inner_transE_eq n hn g g
  have hterm : ∀ p : Fin (6 * n) × Fin (6 * n),
      -‖g‖ ^ 2 ≤ ⟪g, actE n (Equiv.swap p.1 p.2) g⟫_ℝ := by
    intro p
    have h1 : |⟪g, actE n (Equiv.swap p.1 p.2) g⟫_ℝ| ≤ ‖g‖ * ‖actE n (Equiv.swap p.1 p.2) g‖ :=
      abs_real_inner_le_norm _ _
    rw [(actE n (Equiv.swap p.1 p.2)).norm_map g] at h1
    have h2 := neg_abs_le (⟪g, actE n (Equiv.swap p.1 p.2) g⟫_ℝ)
    nlinarith [h1, h2]
  have hsum : (-(‖g‖ ^ 2)) * ((6 * n : ℝ) ^ 2)
      ≤ ∑ p : Fin (6 * n) × Fin (6 * n), ⟪g, actE n (Equiv.swap p.1 p.2) g⟫_ℝ := by
    have hle := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset
      (Fin (6 * n) × Fin (6 * n)))) => hterm p)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    have hc : (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) = (6 * n : ℝ) ^ 2 := by simp [sq]
    rw [hc] at hle
    linarith
  rw [← hkey] at hsum
  have hpos : (0 : ℝ) < ((6 * n : ℝ) ^ 2) := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  exact le_of_mul_le_mul_right (by linarith [hsum]) hpos

/-- **The level bound for the transposition average.**  For `k ≥ 1` and `h` in the level-`k`
space, `⟪h, τ̄ h⟫ ≤ ((N-k)² + k² - 2k)/N² · ‖h‖²` with `N = 6n`.  Compression transports the junta
bound `degenJunta_transE_bound` to the whole level. -/
theorem transE_levelE_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : FnSpace n)
    (hh : h ∈ levelE n k) :
    ⟪h, transE n h⟫_ℝ
      ≤ ((((6 * n : ℝ) - (k : ℝ)) ^ 2 + (k : ℝ) ^ 2 - 2 * (k : ℝ)) / ((6 * n : ℝ) ^ 2))
          * ‖h‖ ^ 2 := by
  classical
  set N : ℝ := (6 * n : ℝ) with hN
  set c : ℝ := (((N - (k : ℝ)) ^ 2 + (k : ℝ) ^ 2 - 2 * (k : ℝ)) / (N ^ 2)) with hc
  set R : FnSpace n →ₗ[ℝ] FnSpace n := transE n + LinearMap.id with hR
  have hNpos : (0 : ℝ) < N := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hN]; positivity
  have hRapply : ∀ v : FnSpace n, R v = transE n v + v := fun v => rfl
  have hcomm : ∀ (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n),
      actE n σ (R v) = R (actE n σ v) := by
    intro σ v
    rw [hRapply, hRapply, map_add, actE_transE_comm]
  have hsymm : R.IsSymmetric := by
    intro u v
    rw [hRapply, hRapply, inner_add_left, inner_add_right, transE_symmetric n u v]
  have hRlev : ∀ w ∈ levelE n k, R w ∈ levelE n k := by
    intro w hw
    rw [hRapply]
    exact (levelE n k).add_mem (transE_mem_levelE n k w hw) hw
  have hinnerR : ∀ v : FnSpace n, ⟪v, R v⟫_ℝ = ⟪v, transE n v⟫_ℝ + ‖v‖ ^ 2 := by
    intro v
    rw [hRapply, inner_add_right, real_inner_self_eq_norm_sq]
  have hβ : ∀ (J : Finset (Fin (6 * n))) (g : FnSpace n), J.card = k →
      g ∈ degenJuntaE n J k → |⟪g, R g⟫_ℝ| ≤ (1 + c) * ‖g‖ ^ 2 := by
    intro J g hJ hgm
    have hup := degenJunta_transE_bound hn J hJ g hgm
    have hlow := inner_transE_ge_neg n hn g
    have hupc : ⟪g, transE n g⟫_ℝ ≤ c * ‖g‖ ^ 2 := by
      rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith [hup]
    rw [hinnerR]
    rw [abs_le]
    constructor <;> nlinarith [hlow, hupc, sq_nonneg ‖g‖]
  have hmain := levelE_bound_of_comm n k hk R hcomm hsymm hRlev (1 + c) hβ h hh
  rw [hinnerR] at hmain
  have := (abs_le.mp hmain).2
  linarith

/-! ### Every level has `k ≤ 4n`

A vertex is determined by its restriction to the complement of its own colour-`0` set, which has
`4n` coordinates.  So a function orthogonal to all `4n`-juntas vanishes. -/

theorem orthogonal_lowDegE_four_eq_bot (n : ℕ) : (lowDegE n (4 * n))ᗮ = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hzero : ∀ y : MultiSlice n, (WithLp.ofLp v) y = 0 := by
    intro y
    set R : Finset (Fin (6 * n)) := Finset.univ.filter (fun i => y.1 i = 0) with hR
    have hRcard : R.card = 2 * n := y.2 0
    have hKcard : (Rᶜ).card ≤ 4 * n := by
      rw [Finset.card_compl, hRcard]
      simp
      omega
    have hsum := sum_pattern_eq_zero hv Rᶜ hKcard y.1
    have hfilter : Finset.univ.filter (fun z : MultiSlice n => ∀ i ∈ Rᶜ, z.1 i = y.1 i) = {y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hz
        have hsub : Finset.univ.filter (fun i => z.1 i = 0) ⊆ R := by
          intro i hi
          rw [Finset.mem_filter] at hi
          by_contra hcon
          have hiK : i ∈ Rᶜ := Finset.mem_compl.mpr hcon
          have h1 : z.1 i = y.1 i := hz i hiK
          have h2 : y.1 i ≠ 0 := by
            intro h0
            exact hcon (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          exact h2 (by rw [← h1]; exact hi.2)
        have hzcard : (Finset.univ.filter (fun i => z.1 i = 0)).card = 2 * n := z.2 0
        have heq : Finset.univ.filter (fun i => z.1 i = 0) = R :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hRcard, hzcard])
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ R
        · have hiy : y.1 i = 0 := (Finset.mem_filter.mp hi).2
          have hiz : z.1 i = 0 := by
            have : i ∈ Finset.univ.filter (fun i => z.1 i = 0) := by rw [heq]; exact hi
            exact (Finset.mem_filter.mp this).2
          rw [hiz, hiy]
        · exact hz i (Finset.mem_compl.mpr hi)
      · intro hz
        subst hz
        exact fun i _ => rfl
    rw [hfilter, Finset.sum_singleton] at hsum
    exact hsum
  have h0 : (WithLp.ofLp v) = (0 : MultiSlice n → ℝ) := funext hzero
  have := congrArg (WithLp.toLp 2) h0
  simpa using this

lemma eq_zero_of_perp_lowDegE_ge (n m : ℕ) (hm : 4 * n ≤ m) (v : FnSpace n)
    (hv : v ∈ (lowDegE n m)ᗮ) : v = 0 := by
  have hle : lowDegE n (4 * n) ≤ lowDegE n m := lowDegE_mono n hm
  have hmem : v ∈ (lowDegE n (4 * n))ᗮ := Submodule.orthogonal_le hle hv
  rw [orthogonal_lowDegE_four_eq_bot n] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

lemma transE_level_coeff_le (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 4 * n) :
    ((((6 * n : ℝ) - (k : ℝ)) ^ 2 + (k : ℝ) ^ 2 - 2 * (k : ℝ)) / ((6 * n : ℝ) ^ 2))
      ≤ 1 - 2 * (k : ℝ) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (k : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < ((6 * n : ℝ) ^ 2) := by positivity
  rw [div_le_iff₀ hpos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
  nlinarith [hkR, hk0, hnR]

/-! ### The isoperimetric comparison -/

/-- The isoperimetric comparison in operator form: if `v` is orthogonal to every `m`-junta, then
`⟪v, τ̄ v⟫ ≤ (1 - 2(m+1)(2n+1)/(6n)²) ‖v‖²`.  Stated for all `m` with `4n ≤ m + t` and proved by
induction on `t`; the base case uses `(lowDegE n (4n))ᗮ = ⊥`. -/
theorem transE_le_of_perp_lowDegE (n : ℕ) (hn : 1 ≤ n) :
    ∀ (t m : ℕ), 4 * n ≤ m + t → ∀ v : FnSpace n, v ∈ (lowDegE n m)ᗮ →
      ⟪v, transE n v⟫_ℝ
        ≤ (1 - 2 * ((m : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)) * ‖v‖ ^ 2 := by
  intro t
  induction t with
  | zero =>
    intro m hm v hv
    have hv0 : v = 0 := eq_zero_of_perp_lowDegE_ge n m (by omega) v hv
    subst hv0
    simp
  | succ t ih =>
    intro m hm v hv
    by_cases hmb : 4 * n ≤ m
    · have hv0 : v = 0 := eq_zero_of_perp_lowDegE_ge n m hmb v hv
      subst hv0
      simp
    · set S : Submodule ℝ (FnSpace n) := lowDegE n (m + 1) with hS
      set w : FnSpace n := S.starProjection v with hw
      set u : FnSpace n := v - w with hu
      have hwS : w ∈ S := Submodule.coe_mem _
      have huS : u ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have hvwu : v = w + u := by rw [hu]; abel
      have hwu : ⟪w, u⟫_ℝ = 0 := huS w hwS
      have hwperp : w ∈ (lowDegE n m)ᗮ := by
        intro x hx
        have hxS : x ∈ S := lowDegE_mono n (Nat.le_succ m) hx
        have h1 : ⟪x, v⟫_ℝ = 0 := hv x hx
        have h2 : ⟪x, u⟫_ℝ = 0 := huS x hxS
        rw [hvwu, inner_add_right, h2, add_zero] at h1
        exact h1
      have hwlev : w ∈ levelE n (m + 1) := ⟨hwS, hwperp⟩
      have htu : transE n u ∈ Sᗮ :=
        mem_orthogonal_of_symm_invariant n (transE n) (transE_symmetric n) S
          (fun z hz => transE_mem_lowDegE n (m + 1) z hz) u huS
      have htw : transE n w ∈ S := transE_mem_lowDegE n (m + 1) w hwS
      have hcross : ⟪v, transE n v⟫_ℝ = ⟪w, transE n w⟫_ℝ + ⟪u, transE n u⟫_ℝ := by
        rw [hvwu, map_add, inner_add_left, inner_add_right, inner_add_right]
        have e1 : ⟪w, transE n u⟫_ℝ = 0 := htu w hwS
        have e2 : ⟪u, transE n w⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact huS (transE n w) htw
        rw [e1, e2]
        ring
      have hnormsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 + ‖u‖ ^ 2 := by
        rw [hvwu, norm_add_sq_real, hwu]
        ring
      -- bound the level part
      have hkle : m + 1 ≤ 4 * n := by omega
      have hlevel := transE_levelE_bound (n := n) (k := m + 1) hn (by omega) w hwlev
      have hcoeff := transE_level_coeff_le n (m + 1) hn hkle
      have hw2 : (0 : ℝ) ≤ ‖w‖ ^ 2 := sq_nonneg _
      have hbw : ⟪w, transE n w⟫_ℝ
          ≤ (1 - 2 * ((m : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)) * ‖w‖ ^ 2 := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hcoeff hlevel
        nlinarith [hlevel, hcoeff, hw2]
      -- bound the high part by the induction hypothesis
      have hbu := ih (m + 1) (by omega) u huS
      have hu2 : (0 : ℝ) ≤ ‖u‖ ^ 2 := sq_nonneg _
      have hmono : (1 - 2 * (((m : ℝ) + 1) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2))
          ≤ (1 - 2 * ((m : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)) := by
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpos : (0 : ℝ) < ((6 * n : ℝ) ^ 2) := by positivity
        have : (0 : ℝ) ≤ 2 * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2) := by positivity
        have hsplit : 2 * (((m : ℝ) + 1) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)
            = 2 * ((m : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)
              + 2 * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2) := by
          field_simp
        rw [hsplit]
        linarith
      have hbu' : ⟪u, transE n u⟫_ℝ
          ≤ (1 - 2 * ((m : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)) * ‖u‖ ^ 2 := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hbu
        nlinarith [hbu, hmono, hu2]
      rw [hcross, hnormsq]
      nlinarith [hbw, hbu']

/-- **The isoperimetric comparison.**  A function orthogonal to every `m`-junta has transposition
Dirichlet form at least `2(m+1)(2n+1)/(6n)²` times its squared norm. -/
theorem dirichlet_ge_of_perp_lowDegE (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (v : FnSpace n)
    (hv : v ∈ (lowDegE n m)ᗮ) :
    (2 * ((m : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)) * ‖v‖ ^ 2
      ≤ ‖v‖ ^ 2 - ⟪v, transE n v⟫_ℝ := by
  have h := transE_le_of_perp_lowDegE n hn (4 * n) m (by omega) v hv
  nlinarith [h]

end Slice.BKM.Gap
