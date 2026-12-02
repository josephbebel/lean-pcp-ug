import Games.BVY.MultiRound

/-!
# Parallel repetition of a fortified concatenated game

This file proves the classical half of Theorem 3.4 of Bavarian–Vidick–Yuen, *Parallel repetition
via fortification: analytic view and the quantum case* (arXiv:1603.05349), as
`value_tensorPowE_le`:

> Let `G'` be a concatenated game `(ε, δ)`-weakly fortified against classical substrategies with
> inner game `G`.  If `δ · (m − 1) · |Σ_G|^{m−1} ≤ η` then `val(G'^{⊗m}) ≤ (val(G) + ε)^m + η`.

The additive error is controlled by the alphabet of the **inner** game `G`, not by that of the
fortified game `G'` (which grows exponentially as `δ` shrinks).  This is what makes
fortification-based gap amplification work for general two-player games.

The `m`-fold product `G'^{⊗m}` is `tensorPowE`, built by iterating `EGame.tensor`.  The induction
runs on `ConcatData.pow`: **the `m`-fold product of a concatenated game is the concatenated game
whose inner game is `G^{⊗m}`** (`simPow`), so the one-step bound `Games.BVY.value_tensor_le`
(Proposition 4.1) applies at every step, always paying `δ · |Σ_G|^k` rather than the outer
alphabet.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

universe u

/-- Any distribution on a subsingleton type puts all its mass on the unique point. -/
theorem FDist.subsingleton_apply {α : Type*} [Fintype α] [Subsingleton α] (μ : FDist α) (a : α) :
    ((μ.p a : NNReal) : ℝ) = 1 := by
  classical
  have huniv : (Finset.univ : Finset α) = {a} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ a, fun x _ => Subsingleton.elim x a⟩
  have hm := μ.mass_one
  rw [huniv, Finset.sum_singleton] at hm
  rw [hm]
  norm_num

/-! ## The trivial game, and tensor powers of hidden-edge games -/

/-- The one-point hidden-edge game that always accepts: the empty repetition `E^{⊗0}`. -/
def trivialEGame : EGame PUnit PUnit PUnit PUnit PUnit where
  q := FDist.pure PUnit.unit
  left := fun _ => PUnit.unit
  right := fun _ => PUnit.unit
  accept := fun _ _ _ => True

section Pow

variable {Ω W Z A B : Type u}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]

/-- **The `k`-fold product of a hidden-edge game** (parallel repetition), built by iterating
`EGame.tensor`. -/
def tensorPowE (E : EGame Ω W Z A B) :
    (k : ℕ) → EGame (PowType Ω k) (PowType W k) (PowType Z k) (PowType A k) (PowType B k)
  | 0 => trivialEGame
  | k + 1 => (tensorPowE E k).tensor E

@[simp] theorem tensorPowE_zero (E : EGame Ω W Z A B) : tensorPowE E 0 = trivialEGame := rfl

@[simp] theorem tensorPowE_succ (E : EGame Ω W Z A B) (k : ℕ) :
    tensorPowE E (k + 1) = (tensorPowE E k).tensor E := rfl

end Pow

/-! ## Powers of concatenation data -/

/-- The one-point concatenation. -/
def ConcatData.trivialData :
    ConcatData PUnit PUnit PUnit PUnit PUnit PUnit PUnit PUnit PUnit PUnit where
  ρ₁ := FDist.pure PUnit.unit
  ρ₂ := FDist.pure PUnit.unit
  leftQ := fun _ _ => PUnit.unit
  rightQ := fun _ _ => PUnit.unit
  readA := fun _ _ _ => PUnit.unit
  readB := fun _ _ _ => PUnit.unit

section ConcatPow

variable {X Y A B S T W Z C D : Type u}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype S] [Fintype T] [Fintype W] [Fintype Z] [Fintype C] [Fintype D]

/-- **The `k`-fold product of a concatenation**, a concatenation with inner game `G^{⊗k}`. -/
def ConcatData.pow (c : ConcatData X Y A B S T W Z C D) :
    (k : ℕ) → ConcatData (PowType X k) (PowType Y k) (PowType A k) (PowType B k)
      (PowType S k) (PowType T k) (PowType W k) (PowType Z k) (PowType C k) (PowType D k)
  | 0 => ConcatData.trivialData
  | k + 1 => (ConcatData.pow c k).tensor c

@[simp] theorem ConcatData.pow_succ (c : ConcatData X Y A B S T W Z C D) (k : ℕ) :
    c.pow (k + 1) = (c.pow k).tensor c := rfl

end ConcatPow

/-! ## Relabelling is compatible with products -/

section SimTensorLeft

variable {Ω₁ Ω₂ Ω₃ W₁ Z₁ A₁ B₁ W₃ Z₃ A₃ B₃ : Type*}
variable [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃] [Fintype W₁] [Fintype Z₁] [Fintype A₁]
variable [Fintype B₁] [Fintype W₃] [Fintype Z₃] [Fintype A₃] [Fintype B₃]

/-- Relabelling the hidden edge of one factor relabels the hidden edge of the product. -/
def ESim.tensorLeft {E₁ : EGame Ω₁ W₁ Z₁ A₁ B₁} {E₁' : EGame Ω₂ W₁ Z₁ A₁ B₁}
    (s : ESim E₁ E₁') (E₂ : EGame Ω₃ W₃ Z₃ A₃ B₃) :
    ESim (E₁.tensor E₂) (E₁'.tensor E₂) where
  e := s.e.prodCongr (Equiv.refl Ω₃)
  hq := by
    intro ω
    show (((E₁'.q.prod E₂.q).p (s.e ω.1, ω.2) : NNReal) : ℝ) =
      (((E₁.q.prod E₂.q).p ω : NNReal) : ℝ)
    rw [FDist.prod_apply, FDist.prod_apply]
    push_cast
    rw [s.hq ω.1]
  hl := by
    intro ω
    show ((E₁'.left (s.e ω.1), E₂.left ω.2) : W₁ × W₃) = (E₁.left ω.1, E₂.left ω.2)
    rw [s.hl ω.1]
  hr := by
    intro ω
    show ((E₁'.right (s.e ω.1), E₂.right ω.2) : Z₁ × Z₃) = (E₁.right ω.1, E₂.right ω.2)
    rw [s.hr ω.1]
  hacc := by
    intro ω a b
    exact and_congr (s.hacc ω.1 a.1 b.1) Iff.rfl

end SimTensorLeft

/-! ## The `m`-fold product of a concatenated game is a concatenated game -/

section SimPow

variable {X Y A B S T W Z C D : Type u}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype S] [Fintype T] [Fintype W] [Fintype Z] [Fintype C] [Fintype D]
variable [DecidableEq X] [DecidableEq Y]

/-- The base case: two one-point games. -/
def simTrivial (c : ConcatData X Y A B S T W Z C D) (G : Game X Y A B) :
    ESim (tensorPowE (c.game G) 0) ((c.pow 0).game (tensorPow G 0)) where
  e :=
    { toFun := fun _ => ((PUnit.unit, PUnit.unit), (PUnit.unit, PUnit.unit))
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  hq := by
    intro ω
    rw [FDist.subsingleton_apply, FDist.subsingleton_apply]
  hl := fun _ => rfl
  hr := fun _ => rfl
  hacc := fun _ _ _ => Iff.rfl

variable [DecidableEq A] [DecidableEq B]

/-- **The `m`-fold product of a concatenated game is the concatenated game of the `m`-fold
product of the inner game**, up to relabelling of the hidden edge. -/
def simPow (c : ConcatData X Y A B S T W Z C D) (G : Game X Y A B) :
    (k : ℕ) → ESim (tensorPowE (c.game G) k) ((c.pow k).game (tensorPow G k))
  | 0 => simTrivial c G
  | k + 1 =>
      ((simPow c G k).tensorLeft (c.game G)).trans
        (ConcatData.simTensor (c.pow k) c (tensorPow G k) G)

end SimPow

/-! ## The value of a concatenated game is at most the value of its inner game -/

section ValueLe

variable {X Y A B S T W Z C D : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype S] [Fintype T] [Fintype W] [Fintype Z] [Fintype C] [Fintype D]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] in
/-- The substrategy value of a `Game` is its `EGame` substrategy value. -/
theorem valSub_eq_valSubE (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    valSub G f g = valSubE (EGame.ofGame G) f g := by
  classical
  rw [valSub_eq_wsum]
  unfold valSubE wvalE wsum
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1

/-- **Substrategies do not help**, at the `Game` level. -/
theorem valSub_le_value (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    valSub G f g ≤ G.value := by
  rw [valSub_eq_valSubE]
  have h := valSubE_le_value (EGame.ofGame G) f g
  rwa [EGame.value_ofGame] at h

variable [Nonempty C] [Nonempty D] [DecidableEq C] [DecidableEq D]

/-- The value of a concatenated game is at most the value of its inner game.  This holds for every
`ConcatData`; for neighbourhood concatenations the two values are equal
(`Games.Fortification.value_concatGame`). -/
theorem value_game_le (c : ConcatData X Y A B S T W Z C D) (G : Game X Y A B) :
    (c.game G).value ≤ G.value := by
  classical
  refine EGame.value_le_of_forall_strategy _ fun τ => ?_
  rw [← valSubE_pureSub _ τ.1 τ.2, ConcatData.valSubE_game]
  exact valSub_le_value G _ _

end ValueLe

/-! ## Unfolding the recursion -/

/-- **Unfolding the recursion with a sharp base case.**

If `v 1 ≤ c` (no additive error at the first round) and `v (k+1) ≤ v k · c + e k`, with `e k ≤ d`
for every `k < m`, then `v (n+1) ≤ c^(n+1) + n · d` for `n + 1 ≤ m`.  The factor `n` rather than
`n + 1` is the paper's `(m − 1)`. -/
theorem recursion_bound_shift {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (v e : ℕ → ℝ) (m : ℕ) (h1 : v 1 ≤ c)
    (hstep : ∀ k, v (k + 1) ≤ v k * c + e k)
    (he : ∀ k, k < m → e k ≤ d) :
    ∀ n, n + 1 ≤ m → v (n + 1) ≤ c ^ (n + 1) + n * d := by
  intro n
  induction n with
  | zero =>
      intro _
      simpa using h1
  | succ n ih =>
      intro hle
      have hn : n + 1 ≤ m := by omega
      have ihn := ih hn
      have hs := hstep (n + 1)
      have hen : e (n + 1) ≤ d := he (n + 1) (by omega)
      have hnd : (0 : ℝ) ≤ (n : ℝ) * d := mul_nonneg (Nat.cast_nonneg n) hd
      have h2 : v (n + 1) * c ≤ (c ^ (n + 1) + (n : ℝ) * d) * c :=
        mul_le_mul_of_nonneg_right ihn hc0
      have h3 : (c ^ (n + 1) + (n : ℝ) * d) * c = c ^ (n + 1 + 1) + ((n : ℝ) * d) * c := by ring
      have h4 : ((n : ℝ) * d) * c ≤ (n : ℝ) * d := by nlinarith
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hfin : v (n + 1 + 1) ≤ c ^ (n + 1 + 1) + (n : ℝ) * d + d := by
        rw [h3] at h2
        linarith
      calc v (n + 1 + 1) ≤ c ^ (n + 1 + 1) + (n : ℝ) * d + d := hfin
        _ = c ^ (n + 1 + 1) + ((n : ℝ) + 1) * d := by ring

/-! ## Theorem 3.4 -/

section Main

variable {X Y A B S T W Z C D : Type u}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype S] [Fintype T] [Fintype W] [Fintype Z] [Fintype C] [Fintype D]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable [DecidableEq W] [DecidableEq Z] [DecidableEq C] [DecidableEq D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
variable (c : ConcatData X Y A B S T W Z C D) (G : Game X Y A B)

/-- The one-step recursion for `tensorPowE`. -/
theorem value_tensorPowE_succ_le {ε δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hfort : IsWeaklyFortifiedE (c.game G) G.value ε δ) (k : ℕ) :
    (tensorPowE (c.game G) (k + 1)).value ≤
      (tensorPowE (c.game G) k).value * (G.value + ε) +
        δ * ((Fintype.card A : ℝ) ^ k * (Fintype.card B : ℝ) ^ k) := by
  classical
  have hv : 0 ≤ G.value + ε := by
    have := G.value_nonneg
    linarith
  have hsim : (tensorPowE (c.game G) (k + 1)).value =
      (((c.pow k).tensor c).game ((tensorPow G k).tensor G)).value :=
    (simPow c G (k + 1)).value_eq
  have hsimk : (tensorPowE (c.game G) k).value = ((c.pow k).game (tensorPow G k)).value :=
    (simPow c G k).value_eq
  rw [hsim, hsimk]
  have hstep := value_tensor_le (c.pow k) c (tensorPow G k) G hδ hv hfort
  have hcard : ((Fintype.card (PowType A k) : ℝ) * (Fintype.card (PowType B k) : ℝ)) =
      (Fintype.card A : ℝ) ^ k * (Fintype.card B : ℝ) ^ k := by
    rw [card_powType, card_powType]
    push_cast
    ring
  rw [hcard] at hstep
  linarith [hstep]

/-- **Theorem 3.4 of [BVY]** (classical half).

If `G' = c.game G` is a concatenated game with inner game `G`, weakly `(ε, δ)`-fortified against
classical substrategies, `0 ≤ ε`, `0 ≤ δ`, and `δ · m · |Σ_G|^m ≤ η`, then

`val(G'^{⊗(m+1)}) ≤ (val(G) + ε)^(m+1) + η`,

with `|Σ_G| = |A| · |B|` the **inner** game's alphabet.  (The index shift `m ↦ m + 1` writes the
paper's `δ · (m − 1) · |Σ_G|^{m−1}` without truncated subtraction.) -/
theorem value_tensorPowE_le {ε δ η : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hfort : IsWeaklyFortifiedE (c.game G) G.value ε δ) (m : ℕ)
    (hη : δ * (m : ℝ) * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m) ≤ η) :
    (tensorPowE (c.game G) (m + 1)).value ≤ (G.value + ε) ^ (m + 1) + η := by
  classical
  set d : ℝ := δ * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m) with hdd
  have hAB1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    have hA : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := A)
    have hB : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := B)
    nlinarith
  have hd0 : 0 ≤ d := by
    have : (0 : ℝ) ≤ ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m := by positivity
    exact mul_nonneg hδ this
  have hηnn : 0 ≤ η := by
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have : 0 ≤ δ * (m : ℝ) * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m) := by
      have hp : (0 : ℝ) ≤ ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m := by positivity
      exact mul_nonneg (mul_nonneg hδ hmnn) hp
    linarith
  by_cases hc1 : G.value + ε ≤ 1
  · -- The case `val(G) + ε ≤ 1`.
    have hv0 : 0 ≤ G.value + ε := by
      have := G.value_nonneg
      linarith
    have hbase : (tensorPowE (c.game G) 1).value ≤ G.value + ε := by
      have h1 : (tensorPowE (c.game G) 1).value ≤ (c.game G).value := by
        show ((tensorPowE (c.game G) 0).tensor (c.game G)).value ≤ (c.game G).value
        exact value_tensor_le_right _ _
      have h2 : (c.game G).value ≤ G.value := value_game_le c G
      linarith
    have hres := recursion_bound_shift (c := G.value + ε) (d := d) hv0 hc1 hd0
      (fun k => (tensorPowE (c.game G) k).value)
      (fun k => δ * ((Fintype.card A : ℝ) ^ k * (Fintype.card B : ℝ) ^ k))
      (m + 1) hbase
      (fun k => value_tensorPowE_succ_le c G hδ hε hfort k)
      (fun k hk => by
        have hkm : k ≤ m := by omega
        have hpow : ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ k ≤
            ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m :=
          pow_le_pow_right₀ hAB1 hkm
        have hsplit : (Fintype.card A : ℝ) ^ k * (Fintype.card B : ℝ) ^ k =
            ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ k := by
          rw [mul_pow]
        rw [hsplit, hdd]
        exact mul_le_mul_of_nonneg_left hpow hδ)
      m (le_refl (m + 1))
    have hfinal : ((m : ℝ)) * d ≤ η := by
      rw [hdd]
      calc (m : ℝ) * (δ * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m))
          = δ * (m : ℝ) * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m) := by ring
        _ ≤ η := hη
    linarith [hres]
  · -- `val(G) + ε > 1`: the bound is trivial.
    push Not at hc1
    have hle1 : (tensorPowE (c.game G) (m + 1)).value ≤ 1 := EGame.value_le_one _
    have hpow : (1 : ℝ) ≤ (G.value + ε) ^ (m + 1) := one_le_pow₀ (by linarith)
    linarith

end Main

end

end Games.BVY
