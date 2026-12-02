import UniqueGames.AKKSTV.Basic
import Probability.FDist.Conditioning
import Mathlib.Data.ZMod.Basic

/-!
# AKKSTV Lemma 3.1: the shift-invariant embedding

For a shift-invariant vector solution of a translation game and a labeling `Λ`, Lemma 3.1 of
Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding Constraint Graphs
are Easy*, uses the profile `Z_u = √k · u_{Λ(u)}` of unit vectors (`shiftInvariantProfile`).  It
dominates correlation distance, `ρ(u,v) ≤ ½‖Z_u − Z_v‖²`, and if `Λ` has value `1 − ε` its edge
energy satisfies `E_e ½‖Z_u − Z_v‖² ≤ η + 2ε` (`lemma_3_1`).

The paper's unit vectors are `√k` times the vectors used here, whose squared norms sum to one at
each vertex.  The edge-energy bound charges each edge `η_e`, plus `2` if `Λ` violates it, and sums
the charges against the edge distribution (see `UniqueGames/AKKSTV/ERRATA.md` E231).
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace
open Probability

noncomputable section

variable {V H : Type*} {k : ℕ} [Fintype V] [NeZero k]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shift invariance of a vector solution over `ZMod k`, assumed in Section 3:
`⟪u_{i+s}, v_{j+s}⟫ = ⟪u_i, v_j⟫` for all vertices `u, v`, labels `i, j` and shifts `s`. -/
def IsShiftInvariant (L : VectorLabeling V (ZMod k) H) : Prop :=
  ∀ u v i j s, ⟪L.vec u (i + s), L.vec v (j + s)⟫_ℝ =
    ⟪L.vec u i, L.vec v j⟫_ℝ

/-- The instance is a Γ-Max-2-Lin game: on every edge of positive weight the constraint commutes
with label shifts, `π(i + s) = π(i) + s`, so it is a translation of `ZMod k`. -/
def IsTranslationGame (U : UGInstance V (ZMod k)) : Prop :=
  ∀ u v, 0 < U.edges.p (u, v) →
    ∀ i s, U.perm u v (i + s) = U.perm u v i + s

/-- The profile `Z_u = √k · u_{Λ(u)}` of Lemma 3.1, a unit vector for a shift-invariant
solution. -/
def shiftInvariantProfile (L : VectorLabeling V (ZMod k) H)
    (Λ : V → ZMod k) (u : V) : H :=
  Real.sqrt (k : ℝ) • L.vec u (Λ u)

/-- For a shift-invariant solution all summands of `∑ᵢ ‖uᵢ − v_{i + (b − a)}‖²` are equal, and the
sum is `‖√k u_a − √k v_b‖²`. -/
theorem shiftInvariant_translation_sum
    (L : VectorLabeling V (ZMod k) H) (hshift : IsShiftInvariant L)
    (u v : V) (a b : ZMod k) :
    (∑ i : ZMod k, ‖L.vec u i - L.vec v (i + (b - a))‖ ^ 2) =
      ‖Real.sqrt (k : ℝ) • L.vec u a - Real.sqrt (k : ℝ) • L.vec v b‖ ^ 2 := by
  have hdist (i j s : ZMod k) :
      ‖L.vec u (i + s) - L.vec v (j + s)‖ ^ 2 =
        ‖L.vec u i - L.vec v j‖ ^ 2 := by
    simp only [norm_sub_sq_real]
    simp only [← real_inner_self_eq_norm_sq]
    rw [hshift u u i i s, hshift u v i j s, hshift v v j j s]
  have heq (i : ZMod k) :
      ‖L.vec u i - L.vec v (i + (b - a))‖ ^ 2 =
        ‖L.vec u a - L.vec v b‖ ^ 2 := by
    have h := hdist a b (i - a)
    rw [show a + (i - a) = i by ring,
      show b + (i - a) = i + (b - a) by ring] at h
    exact h
  rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ZMod.card]
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg k)]

/-- **Lemma 3.1 of AKKSTV.**  For a shift-invariant solution `L` of a translation game and a
labeling `Λ` of value `1 − ε`, the profile `Z = shiftInvariantProfile L Λ` satisfies
`ρ(u,v) ≤ ½‖Z_u − Z_v‖²` for all `u, v`, and `∑ₑ pₑ · ½‖Z_u − Z_v‖² ≤ η + 2ε`. -/
theorem lemma_3_1 (U : UGInstance V (ZMod k))
    (L : VectorLabeling V (ZMod k) H) (hshift : IsShiftInvariant L)
    (hgame : IsTranslationGame U) (Λ : V → ZMod k) {ε : ℝ}
    (hvalue : U.value Λ = 1 - ε) :
    (∀ u v, L.rho u v ≤ ‖shiftInvariantProfile L Λ u -
      shiftInvariantProfile L Λ v‖ ^ 2 / 2) ∧
    (∑ e : V × V, (U.edges.p e : ℝ) *
      (‖shiftInvariantProfile L Λ e.1 - shiftInvariantProfile L Λ e.2‖ ^ 2 / 2)) ≤
      U.sdpDefect L + 2 * ε := by
  constructor
  · intro u v
    have h := L.rho_le_half_sum_dist_sq u v (Equiv.addRight (Λ v - Λ u))
    change L.rho u v ≤ (1 / 2 : ℝ) *
      ∑ i : ZMod k, ‖L.vec u i - L.vec v (i + (Λ v - Λ u))‖ ^ 2 at h
    rw [shiftInvariant_translation_sum L hshift u v (Λ u) (Λ v)] at h
    dsimp [shiftInvariantProfile]
    linarith
  · have hnorm (u : V) : ‖shiftInvariantProfile L Λ u‖ ^ 2 = 1 := by
      have heq (i : ZMod k) : ‖L.vec u i‖ ^ 2 = ‖L.vec u (Λ u)‖ ^ 2 := by
        have h := hshift u u (Λ u) (Λ u) (i - Λ u)
        simp only [show Λ u + (i - Λ u) = i by ring,
          real_inner_self_eq_norm_sq] at h
        exact h
      have h := L.unit u
      rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ZMod.card] at h
      dsimp [shiftInvariantProfile]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg k)]
      exact h
    have hnormOne (u : V) : ‖shiftInvariantProfile L Λ u‖ = 1 := by
      nlinarith only [hnorm u, norm_nonneg (shiftInvariantProfile L Λ u)]
    have hupper (u v : V) :
        ‖shiftInvariantProfile L Λ u - shiftInvariantProfile L Λ v‖ ^ 2 / 2 ≤ 2 := by
      have h := norm_sub_le (shiftInvariantProfile L Λ u) (shiftInvariantProfile L Λ v)
      rw [hnormOne u, hnormOne v] at h
      nlinarith only [h, norm_nonneg (shiftInvariantProfile L Λ u - shiftInvariantProfile L Λ v)]
    have hcharge (e : V × V) :
        (U.edges.p e : ℝ) *
          (‖shiftInvariantProfile L Λ e.1 - shiftInvariantProfile L Λ e.2‖ ^ 2 / 2) ≤
        (U.edges.p e : ℝ) * (U.edgeDefect L e +
          if U.perm e.1 e.2 (Λ e.1) = Λ e.2 then 0 else 2) := by
      by_cases hp : 0 < U.edges.p e
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        by_cases hs : U.perm e.1 e.2 (Λ e.1) = Λ e.2
        · simp only [hs, ite_true, add_zero]
          have hperm : U.perm e.1 e.2 = Equiv.addRight (Λ e.2 - Λ e.1) := by
            ext i
            have h := hgame e.1 e.2 hp (Λ e.1) (i - Λ e.1)
            rw [show Λ e.1 + (i - Λ e.1) = i by ring, hs] at h
            change U.perm e.1 e.2 i = i + (Λ e.2 - Λ e.1)
            rw [h]
            ring
          unfold UGInstance.edgeDefect
          rw [← L.half_sum_dist_sq e.1 e.2 (U.perm e.1 e.2), hperm]
          change _ ≤ (1 / 2 : ℝ) *
            ∑ i : ZMod k, ‖L.vec e.1 i - L.vec e.2 (i + (Λ e.2 - Λ e.1))‖ ^ 2
          rw [shiftInvariant_translation_sum L hshift e.1 e.2 (Λ e.1) (Λ e.2)]
          dsimp [shiftInvariantProfile]
          linarith
        · simp only [hs, ite_false]
          have he := U.edgeDefect_nonneg L e
          have hu := hupper e.1 e.2
          linarith
      · have hp0 : U.edges.p e = 0 := le_antisymm (le_of_not_gt hp) zero_le
        simp only [hp0, NNReal.coe_zero, zero_mul, le_refl]
    calc
      _ ≤ ∑ e : V × V, (U.edges.p e : ℝ) * (U.edgeDefect L e +
          if U.perm e.1 e.2 (Λ e.1) = Λ e.2 then 0 else 2) :=
        Finset.sum_le_sum fun e _ => hcharge e
      _ = U.sdpDefect L + 2 *
          U.edges.prob (fun e => ¬ (U.perm e.1 e.2 (Λ e.1) = Λ e.2)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        change U.sdpDefect L + _ = U.sdpDefect L + _
        congr 1
        unfold FDist.prob FDist.probNNReal
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hs : U.perm e.1 e.2 (Λ e.1) = Λ e.2 <;> simp [hs, mul_comm]
      _ = U.sdpDefect L + 2 * ε := by
        rw [FDist.prob_not_eq_one_sub_prob]
        change U.sdpDefect L + 2 * (1 - U.value Λ) = _
        rw [hvalue]
        ring

end
end UniqueGames.AKKSTV
