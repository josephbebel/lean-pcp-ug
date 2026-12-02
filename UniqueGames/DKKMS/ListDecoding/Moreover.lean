import UniqueGames.DKKMS.ListDecoding.LocalAgreement

/-!
# A local function that is matched often is matched identically

The last step of the proof of the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*,
establishes the claim `∃ i, f|_{W_i} = g_i` by the following observation.  Having produced
global functions `f_1, …, f_k` on `W` and shown that a `τ²/8` fraction of the `L ⊆ W_i` satisfy
`g_i|_L ∈ {f_1|_L, …, f_k|_L}`, the paper concludes that `g_i` must *be* one of the
`f_j|_{W_i}`:

> otherwise `g_i` would agree with any `f_j|_{W_i}` for at most a `2^{-ℓ}` fraction of
> `L ⊆ W_i` and then one could take a union bound over `1 ≤ j ≤ k`.

The `2^{-ℓ}` is the hyperplane estimate: two distinct local functions on `W_i` agree exactly on
the `L` inside the kernel of their difference, a subspace of codimension one.  That is
`avgOn_zoom_below_le` at `c = 1`, once the kernel, which lives in `↥W_i`, is pushed forward to
a subspace of the ambient space (`ambientKer`).  The conclusion is `exists_eq_of_lt_avgOn`.

Everything here is about a single ambient window `U`; the sunflower plays no role.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open scoped BigOperators
open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## The kernel of a local function, as an ambient subspace -/

/-- The kernel of `u : LocalFun U`, pushed forward into the ambient space. -/
def ambientKer (U : Submodule F2 V) (u : LocalFun U) : Submodule F2 V :=
  Submodule.map U.subtype (LinearMap.ker u)

omit [Finite V] [Module.Finite F2 V] in
theorem ambientKer_le (U : Submodule F2 V) (u : LocalFun U) : ambientKer U u ≤ U :=
  Submodule.map_subtype_le _ _

omit [Finite V] in
/-- A nonzero local function has an ambient kernel of codimension one in its window. -/
theorem finrank_ambientKer_add_one {U : Submodule F2 V} {u : LocalFun U} (hu : u ≠ 0) :
    Module.finrank F2 (ambientKer U u) + 1 = Module.finrank F2 U := by
  rw [ambientKer, Submodule.finrank_map_subtype_eq]
  exact Grassmann.Counting.finrank_ker_add_one hu

omit [Finite V] [Module.Finite F2 V] in
/-- **Membership in the ambient kernel is vanishing of the restriction.** -/
theorem le_ambientKer_iff {U : Submodule F2 V} {u : LocalFun U} {L : Submodule F2 V}
    (h : L ≤ U) : L ≤ ambientKer U u ↔ resLE h u = 0 := by
  constructor
  · intro hle
    ext x
    obtain ⟨y, hy, hxy⟩ := hle x.2
    have : (⟨(x : V), h x.2⟩ : U) = y := Subtype.ext hxy.symm
    rw [resLE_apply, this]
    simpa using hy
  · intro hzero x hx
    refine ⟨⟨(x : V), h hx⟩, ?_, rfl⟩
    have := congrArg (fun f => f ⟨x, hx⟩) hzero
    simpa using this

/-! ## The hyperplane estimate inside a window -/

open Boolean Grassmann
open Classical in
/-- **Two distinct local functions on `U` agree on at most a `2^{-ℓ}` fraction of `Gr(U,ℓ)`.** -/
theorem avgOn_zoom_agree_ne_le {U : Submodule F2 V} {u v : LocalFun U} (huv : u ≠ v) :
    Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
        (fun L : GrVertex ell V =>
          if ∀ h : (L : Submodule F2 V) ≤ U, resLE h u = resLE h v then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ ell := by
  classical
  have hne : u - v ≠ 0 := sub_ne_zero.2 huv
  have hcongr : ∀ L ∈ zoom ell (⊥ : Submodule F2 V) U,
      (if ∀ h : (L : Submodule F2 V) ≤ U, resLE h u = resLE h v then (1 : ℝ) else 0)
        = (if (L : Submodule F2 V) ≤ ambientKer U (u - v) then (1 : ℝ) else 0) := by
    intro L hL
    have hLU : (L : Submodule F2 V) ≤ U := (mem_zoom.1 hL).2
    have hiff : (∀ h : (L : Submodule F2 V) ≤ U, resLE h u = resLE h v)
        ↔ (L : Submodule F2 V) ≤ ambientKer U (u - v) := by
      have hsub : resLE hLU (u - v) = resLE hLU u - resLE hLU v := by
        ext x
        simp [resLE]
      rw [le_ambientKer_iff hLU, hsub, sub_eq_zero]
      exact ⟨fun hh => hh hLU, fun hh _ => hh⟩
    by_cases hc : (L : Submodule F2 V) ≤ ambientKer U (u - v)
    · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
    · rw [ite_eq_right (fun hh => hc (hiff.1 hh)), ite_eq_right hc]
  rw [avgOn_congr _ hcongr]
  have h := avgOn_zoom_below_le (ell := ell) (q := 0) (c := 1)
    (Q := (⊥ : Submodule F2 V)) (U := ambientKer U (u - v)) (W := U)
    bot_le (ambientKer_le U _) (by simp) (Nat.zero_le _) (finrank_ambientKer_add_one hne)
  simpa using h

/-! ## The union bound -/

omit [Finite V] [Module.Finite F2 V] in
/-- An average of a finite sum is the sum of the averages. -/
theorem avgOn_sum {α β : Type*} [DecidableEq α] (s : Finset α) (J : Finset β) (f : β → α → ℝ) :
    Probability.avgOn s (fun x => ∑ j ∈ J, f j x) = ∑ j ∈ J, Probability.avgOn s (f j) := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]
    symm
    exact Finset.sum_eq_zero fun j _ => dite_eq_left hc
  · simp only [dite_eq_right hc]
    rw [Finset.sum_comm, Finset.sum_div]

omit [Finite V] [Module.Finite F2 V] in
/-- The indicator of an existential is at most the sum of the indicators. -/
theorem indicator_exists_le_sum {α β : Type*} (J : Finset β) (p : β → α → Prop)
    [∀ j x, Decidable (p j x)] [∀ x, Decidable (∃ j ∈ J, p j x)] (x : α) :
    (if ∃ j ∈ J, p j x then (1 : ℝ) else 0)
      ≤ ∑ j ∈ J, if p j x then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∃ j ∈ J, p j x
  · obtain ⟨j, hj, hpj⟩ := h
    rw [ite_eq_left ⟨j, hj, hpj⟩]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j => if p j x then (1 : ℝ) else 0) (fun j _ => by positivity) hj)
    rw [ite_eq_left hpj]
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun j _ => by positivity

open Boolean Grassmann
open Classical in
/-- **A local function matched often is one of the family.**  If more than a `|J|·2^{-ℓ}`
fraction of the `ℓ`-spaces inside `U` see `g` matching *some* member of a finite family `f`,
then `g = f j` for some `j ∈ J`.

Contrapositive of the union bound: were `g` distinct from every `f j`, each would be matched on
at most a `2^{-ℓ}` fraction. -/
theorem exists_eq_of_lt_avgOn {U : Submodule F2 V} (g : LocalFun U)
    {β : Type*} (J : Finset β) (f : β → LocalFun U)
    (hlarge : (J.card : ℝ) / 2 ^ ell
      < Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
          (fun L : GrVertex ell V =>
            if ∃ j ∈ J, ∀ h : (L : Submodule F2 V) ≤ U, resLE h g = resLE h (f j) then
              (1 : ℝ) else 0)) :
    ∃ j ∈ J, g = f j := by
  classical
  by_contra hcon
  push Not at hcon
  -- each `j` contributes at most `2^{-ℓ}`
  have hterm : ∀ j ∈ J, Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
      (fun L : GrVertex ell V =>
        if ∀ h : (L : Submodule F2 V) ≤ U, resLE h g = resLE h (f j) then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ ell := fun j hj => avgOn_zoom_agree_ne_le (hcon j hj)
  -- and the existential is dominated by the sum
  have hsum := ThreeLin.avgOn_le_avgOn (zoom ell (⊥ : Submodule F2 V) U)
    (f := fun L : GrVertex ell V =>
      if ∃ j ∈ J, ∀ h : (L : Submodule F2 V) ≤ U, resLE h g = resLE h (f j) then (1 : ℝ) else 0)
    (g := fun L : GrVertex ell V => ∑ j ∈ J,
      if ∀ h : (L : Submodule F2 V) ≤ U, resLE h g = resLE h (f j) then (1 : ℝ) else 0)
    (fun L _ => indicator_exists_le_sum J
      (fun j L => ∀ h : (L : Submodule F2 V) ≤ U, resLE h g = resLE h (f j)) L)
  rw [avgOn_sum] at hsum
  have hbound : ∑ j ∈ J, Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
      (fun L : GrVertex ell V =>
        if ∀ h : (L : Submodule F2 V) ≤ U, resLE h g = resLE h (f j) then (1 : ℝ) else 0)
      ≤ (J.card : ℝ) / 2 ^ ell := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [mul_one_div]
  linarith

end UniqueGames.DKKMS
