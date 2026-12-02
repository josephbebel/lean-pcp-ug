import PCP.BSVW03.CayleyMixing

/-!
# Counting form of the Cayley expander mixing lemma

`PCP.BSVW03.mixing_of_bias` states the expander mixing lemma for the Cayley graph of a family of
directions in a finite abelian group `G`, in *probabilistic* form: the deviation of the edge
density from the product of the two vertex densities is at most `λ √(μ ν)`.

The blow-up in `UniqueGames.DKKMS.Applications.QuasirandomBlowup` needs it in *counting* form,
for a `Finset (G × G)` of edges: the Cayley edge set `edgeSetOf T := {(x, y) : y - x ∈ T}` of a
connection **set** `T ⊆ G`.  This file performs that translation (`cayley_mixing_count`), and
records the elementary fact about `edgeSetOf` the blow-up construction needs: its cardinality is
`|G| * |T|`.
-/

namespace Expanders.Cayley

open scoped BigOperators
open Codes Probability PCP.BSVW03 Codes Probability Codes Probability Codes Probability
open PCP

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The Cayley edge set of a connection set `T ⊆ G`: all pairs `(x, y)` with `y - x ∈ T`. -/
def edgeSetOf (T : Finset G) : Finset (G × G) :=
  Finset.univ.filter (fun p : G × G => p.2 - p.1 ∈ T)

/-- Fixing the first coordinate, the fibre of `edgeSetOf T` over `x` is the translate `x + T`. -/
theorem card_filter_edgeSetOf (T : Finset G) (P : G × G → Prop) [DecidablePred P] :
    ((edgeSetOf T).filter P).card = ∑ x : G, (T.filter (fun t => P (x, x + t))).card := by
  classical
  have h1 : ((edgeSetOf T).filter P).card
      = ∑ p : G × G, (if p.2 - p.1 ∈ T ∧ P p then 1 else 0) := by
    rw [edgeSetOf, Finset.filter_filter, Finset.card_filter]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hre : ∑ y : G, (if y - x ∈ T ∧ P (x, y) then (1 : ℕ) else 0)
      = ∑ t : G, (if t ∈ T ∧ P (x, x + t) then (1 : ℕ) else 0) := by
    refine (Equiv.sum_comp (Equiv.addLeft x)
      (fun y : G => if y - x ∈ T ∧ P (x, y) then (1 : ℕ) else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  rw [hre, Finset.card_filter]
  rw [← Finset.sum_subset (Finset.subset_univ T) (by intro t _ ht; simp [ht])]
  exact Finset.sum_congr rfl (by intro t ht; simp [ht])

/-- The Cayley edge set has exactly `|G| * |T|` edges. -/
theorem card_edgeSetOf (T : Finset G) :
    (edgeSetOf T).card = Fintype.card G * T.card := by
  classical
  have h := card_filter_edgeSetOf T (fun _ : G × G => True)
  simpa using h

omit [AddCommGroup G] in
/-- `eventProb` of membership in a `Finset` is its relative density. -/
theorem eventProb_mem (A : Finset G) :
    eventProb (fun x : G => x ∈ A) = (A.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  unfold eventProb Probability.avg
  congr 1
  have hstep : ∀ x : G, x ∈ (Finset.univ : Finset G) →
      @ite ℝ (x ∈ A) (Classical.propDecidable (x ∈ A)) 1 0
        = (if x ∈ A then (1 : ℝ) else 0) := by
    intro x _
    by_cases h : x ∈ A <;> simp [h]
  rw [Finset.sum_congr rfl hstep, Finset.sum_boole]
  simp

/-- The left-hand side of `PCP.BSVW03.mixing_of_bias`, for the family of directions given by the
elements of the connection set `T`, is the edge count of `edgeSetOf T` inside `A × B`, normalized
by the total number `|G| * |T|` of edges. -/
theorem ustAvg_pair_eq_card_div (T : Finset G) (A B : Finset G) :
    Probability.avg (fun s : G × {t : G // t ∈ T} =>
        Agreement.propIndicator (s.1 ∈ A) *
          Agreement.propIndicator (s.1 + (s.2 : G) ∈ B))
      = (((edgeSetOf T).filter (fun p : G × G => p.1 ∈ A ∧ p.2 ∈ B)).card : ℝ)
          / ((Fintype.card G : ℝ) * (T.card : ℝ)) := by
  classical
  unfold Probability.avg
  have hcard : (Fintype.card (G × {t : G // t ∈ T}) : ℝ)
      = (Fintype.card G : ℝ) * (T.card : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_coe]
    push_cast
    ring
  rw [hcard]
  congr 1
  rw [card_filter_edgeSetOf T (fun p : G × G => p.1 ∈ A ∧ p.2 ∈ B)]
  rw [Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcast : ((T.filter (fun t => x ∈ A ∧ x + t ∈ B)).card : ℝ)
      = ∑ t ∈ T, (if x ∈ A ∧ x + t ∈ B then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hcast, ← Finset.sum_coe_sort T (fun t => (if x ∈ A ∧ x + t ∈ B then (1 : ℝ) else 0))]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : x ∈ A <;> by_cases h2 : x + (y : G) ∈ B <;>
    simp [Agreement.propIndicator, h1, h2]

/-- **The expander mixing lemma in counting form.**

If the nonempty connection set `T ⊆ G` is `lam`-biased (every nontrivial additive character
sums to at most `lam * |T|` on it, with `0 ≤ lam`), then for all `A, B ⊆ G` the number of Cayley
edges from `A` to `B` exceeds the expected number `|T| |A| |B| / |G|` by at most
`lam |T| √(|A| |B|)`.  Only this upper bound is stated. -/
theorem cayley_mixing_count (T : Finset G) (hT : T.Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hbias : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ t ∈ T, ψ t‖ ≤ lam * (T.card : ℝ))
    (A B : Finset G) :
    (((edgeSetOf T).filter (fun p : G × G => p.1 ∈ A ∧ p.2 ∈ B)).card : ℝ)
      ≤ (T.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) / (Fintype.card G : ℝ)
        + lam * (T.card : ℝ) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  classical
  have : Nonempty {t : G // t ∈ T} := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hTc : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  have hGc : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hbias' : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
      ‖complexAvg (fun y : {t : G // t ∈ T} => ψ ((y : G)))‖ ≤ lam := by
    intro ψ hψ
    have hsum : complexAvg (fun y : {t : G // t ∈ T} => ψ ((y : G)))
        = (∑ t ∈ T, ψ t) / (T.card : ℂ) := by
      unfold complexAvg
      rw [Finset.sum_coe_sort T (fun t => ψ t), Fintype.card_coe]
    rw [hsum, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hTc]
    exact hbias ψ hψ
  have hmix := mixing_of_bias (G := G) (Y := {t : G // t ∈ T})
    (fun x : G => x ∈ A) (fun x : G => x ∈ B) (fun y => (y : G)) hlam hbias'
  rw [ustAvg_pair_eq_card_div T A B, eventProb_mem A, eventProb_mem B] at hmix
  have habs := (abs_le.mp hmix).2
  set C : ℝ := (((edgeSetOf T).filter (fun p : G × G => p.1 ∈ A ∧ p.2 ∈ B)).card : ℝ) with hC
  have hkey : C / ((Fintype.card G : ℝ) * (T.card : ℝ))
      ≤ (A.card : ℝ) / (Fintype.card G : ℝ) * ((B.card : ℝ) / (Fintype.card G : ℝ))
        + lam * Real.sqrt ((A.card : ℝ) / (Fintype.card G : ℝ) *
            ((B.card : ℝ) / (Fintype.card G : ℝ))) := by
    linarith [habs]
  have hmul := mul_le_mul_of_nonneg_left hkey
    (le_of_lt (mul_pos hGc hTc))
  rw [mul_div_cancel₀ _ (ne_of_gt (mul_pos hGc hTc))] at hmul
  refine hmul.trans (le_of_eq ?_)
  have hsq : Real.sqrt ((A.card : ℝ) / (Fintype.card G : ℝ) *
      ((B.card : ℝ) / (Fintype.card G : ℝ)))
      = Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) / (Fintype.card G : ℝ) := by
    rw [div_mul_div_comm, Real.sqrt_div' _ (by positivity)]
    · rw [Real.sqrt_mul_self (le_of_lt hGc)]
  rw [hsq]
  field_simp

end

end Expanders.Cayley
