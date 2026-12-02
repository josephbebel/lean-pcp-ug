import Expanders.Cayley.MixingCount

/-!
# Aggregating the Cayley mixing bound over colour rectangles

`Expanders.Cayley.cayley_mixing_count` controls the number of Cayley edges between *two* vertex
sets.  The quasirandomness the blow-up construction needs
(`UniqueGames.DKKMS.QuasirandomBlowup.mixing`) is stated for an arbitrary pair of *colourings*
`f : G → Fin sA`, `g : G → Fin sB` and an arbitrary accepting relation `R`, i.e. for the union of
the `≤ sA * sB` rectangles `f ⁻¹' {σ} × g ⁻¹' {τ}` with `R σ τ`.

Summing the per-rectangle bound costs `∑_{σ,τ} √(|A σ| |B τ|)`, and Cauchy–Schwarz turns that
into `√(sA |G|) √(sB |G|) = |G| √(sA sB)` because the colour classes *partition* `G`.  The
resulting bound is uniform in `f`, `g` and `R`, which is what soundness of the blow-up needs.
-/

namespace Expanders.Cayley

open scoped BigOperators
open PCP PCP.BSVW03 PCP.MRLowDegree DHK

noncomputable section

/-- The colour class of `σ` under a colouring `f`. -/
def colourClass {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ} (f : α → Fin s) (σ : Fin s) :
    Finset α :=
  Finset.univ.filter (fun x : α => f x = σ)

/-- The colour classes partition the ground type. -/
theorem sum_card_colourClass {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ} (f : α → Fin s) :
    ∑ σ : Fin s, (colourClass f σ).card = Fintype.card α := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset (Fin s))) (fun x _ => Finset.mem_univ (f x))
  rw [Finset.card_univ] at h
  exact h.symm

/-- **Cauchy–Schwarz over the colour classes.**  The colour classes of `f : α → Fin s` partition
`α`, so the sum of the square roots of their sizes is at most `√(s |α|)`. -/
theorem sum_sqrt_colourClass_le {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ}
    (f : α → Fin s) :
    ∑ σ : Fin s, Real.sqrt (((colourClass f σ).card : ℝ))
      ≤ Real.sqrt ((s : ℝ) * (Fintype.card α : ℝ)) := by
  classical
  have hsq : (∑ σ : Fin s, Real.sqrt (((colourClass f σ).card : ℝ))) ^ 2
      ≤ (s : ℝ) * (Fintype.card α : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s)))
      (f := fun σ => Real.sqrt (((colourClass f σ).card : ℝ)))
    have hsimp : (∑ σ : Fin s, Real.sqrt (((colourClass f σ).card : ℝ)) ^ 2)
        = ((Fintype.card α : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (fun σ _ => Real.sq_sqrt (Nat.cast_nonneg
        ((colourClass f σ).card)))]
      rw [← Nat.cast_sum, sum_card_colourClass]
    rw [hsimp, Finset.card_univ, Fintype.card_fin] at hcs
    exact hcs
  have hnn : (0 : ℝ) ≤ ∑ σ : Fin s, Real.sqrt (((colourClass f σ).card : ℝ)) :=
    Finset.sum_nonneg fun σ _ => Real.sqrt_nonneg _
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn] at this

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Splitting an edge count by the pair of colours at its endpoints. -/
theorem card_filter_eq_sum_rect (T : Finset G) {sA sB : ℕ}
    (f : G → Fin sA) (g : G → Fin sB) (R : Fin sA → Fin sB → Bool) :
    ((edgeSetOf T).filter (fun p : G × G => R (f p.1) (g p.2))).card
      = ∑ q ∈ (Finset.univ : Finset (Fin sA × Fin sB)).filter (fun q => R q.1 q.2),
          ((edgeSetOf T).filter
            (fun p : G × G => p.1 ∈ colourClass f q.1 ∧ p.2 ∈ colourClass g q.2)).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : G × G => (f p.1, g p.2))
    (s := (edgeSetOf T).filter (fun p : G × G => R (f p.1) (g p.2)))
    (t := (Finset.univ : Finset (Fin sA × Fin sB)).filter (fun q => R q.1 q.2))
    (by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
  rw [h]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hR : R q.1 q.2 = true := by simpa using (Finset.mem_filter.mp hq).2
  congr 1
  ext p
  simp only [Finset.mem_filter, colourClass, Finset.mem_univ, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨⟨hp, _⟩, h1, h2⟩; exact ⟨hp, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    refine ⟨⟨hp, ?_⟩, h1, h2⟩
    rw [h1, h2]; exact hR

omit [AddCommGroup G] in
/-- The same splitting for the full product `G × G`. -/
theorem card_filter_univ_eq_sum_rect {sA sB : ℕ}
    (f : G → Fin sA) (g : G → Fin sB) (R : Fin sA → Fin sB → Bool) :
    ((Finset.univ : Finset (G × G)).filter (fun p : G × G => R (f p.1) (g p.2))).card
      = ∑ q ∈ (Finset.univ : Finset (Fin sA × Fin sB)).filter (fun q => R q.1 q.2),
          (colourClass f q.1).card * (colourClass g q.2).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : G × G => (f p.1, g p.2))
    (s := (Finset.univ : Finset (G × G)).filter (fun p : G × G => R (f p.1) (g p.2)))
    (t := (Finset.univ : Finset (Fin sA × Fin sB)).filter (fun q => R q.1 q.2))
    (by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
  rw [h]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hR : R q.1 q.2 = true := by simpa using (Finset.mem_filter.mp hq).2
  rw [← Finset.card_product]
  congr 1
  ext p
  simp only [Finset.mem_filter, colourClass, Finset.mem_univ, true_and, Prod.ext_iff,
    Finset.mem_product]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    rw [h1, h2]; exact hR

/-- The rectangle sum of `√(|A σ| |B τ|)` is at most `|G| √(sA sB)`. -/
theorem sum_sqrt_rect_le {sA sB : ℕ} (f : G → Fin sA) (g : G → Fin sB)
    (Q : Finset (Fin sA × Fin sB)) :
    ∑ q ∈ Q, Real.sqrt (((colourClass f q.1).card : ℝ) * ((colourClass g q.2).card : ℝ))
      ≤ (Fintype.card G : ℝ) * Real.sqrt ((sA : ℝ) * (sB : ℝ)) := by
  classical
  have hGc : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hsub : ∑ q ∈ Q,
      Real.sqrt (((colourClass f q.1).card : ℝ) * ((colourClass g q.2).card : ℝ))
      ≤ ∑ q : Fin sA × Fin sB,
          Real.sqrt (((colourClass f q.1).card : ℝ) * ((colourClass g q.2).card : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    intro q _ _
    exact Real.sqrt_nonneg _
  refine hsub.trans ?_
  have hsplit : ∑ q : Fin sA × Fin sB,
      Real.sqrt (((colourClass f q.1).card : ℝ) * ((colourClass g q.2).card : ℝ))
      = (∑ σ : Fin sA, Real.sqrt (((colourClass f σ).card : ℝ))) *
          ∑ τ : Fin sB, Real.sqrt (((colourClass g τ).card : ℝ)) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg ((colourClass f σ).card))]
  rw [hsplit]
  have hA := sum_sqrt_colourClass_le (α := G) f
  have hB := sum_sqrt_colourClass_le (α := G) g
  have hBnn : (0 : ℝ) ≤ ∑ τ : Fin sB, Real.sqrt (((colourClass g τ).card : ℝ)) :=
    Finset.sum_nonneg fun τ _ => Real.sqrt_nonneg _
  have hmul : (∑ σ : Fin sA, Real.sqrt (((colourClass f σ).card : ℝ))) *
      (∑ τ : Fin sB, Real.sqrt (((colourClass g τ).card : ℝ)))
      ≤ Real.sqrt ((sA : ℝ) * (Fintype.card G : ℝ)) *
          Real.sqrt ((sB : ℝ) * (Fintype.card G : ℝ)) :=
    mul_le_mul hA hB hBnn (Real.sqrt_nonneg _)
  refine hmul.trans (le_of_eq ?_)
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ (sA : ℝ) * (Fintype.card G : ℝ))]
  rw [show ((sA : ℝ) * (Fintype.card G : ℝ)) * ((sB : ℝ) * (Fintype.card G : ℝ))
      = ((Fintype.card G : ℝ) ^ 2) * ((sA : ℝ) * (sB : ℝ)) by ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hGc)]

/-- **The per-edge quasirandomness bound.**

For a `lam`-biased connection set `T`, the number of Cayley edges accepted by *any* pair of
colourings and *any* accepting relation exceeds the count expected from the full product
`G × G` by at most `lam √(sA sB)` times the total number `|G| |T|` of edges. -/
theorem edge_rectangle_bound (T : Finset G) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbias : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ t ∈ T, ψ t‖ ≤ lam * (T.card : ℝ))
    {sA sB : ℕ} (f : G → Fin sA) (g : G → Fin sB) (R : Fin sA → Fin sB → Bool) :
    (((edgeSetOf T).filter (fun p : G × G => R (f p.1) (g p.2))).card : ℝ)
      ≤ (T.card : ℝ) *
          ((((Finset.univ : Finset (G × G)).filter
              (fun p : G × G => R (f p.1) (g p.2))).card : ℝ) / (Fintype.card G : ℝ))
        + lam * Real.sqrt ((sA : ℝ) * (sB : ℝ)) * ((Fintype.card G : ℝ) * (T.card : ℝ)) := by
  classical
  have hGc : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  rcases T.eq_empty_or_nonempty with hT | hT
  · have hzero : (edgeSetOf (T : Finset G)) = ∅ := by
      subst hT; ext p; simp [edgeSetOf]
    rw [hzero, hT]
    have : (0 : ℝ) ≤ (Finset.univ.filter (fun p : G × G => R (f p.1) (g p.2))).card := by
      positivity
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.card_empty]
    positivity
  rw [card_filter_eq_sum_rect T f g R, card_filter_univ_eq_sum_rect f g R]
  push_cast
  refine (Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset (Fin sA × Fin sB)).filter
      (fun q => R q.1 q.2)) => cayley_mixing_count T hT hlam hbias
        (colourClass f q.1) (colourClass g q.2))).trans ?_
  rw [Finset.sum_add_distrib]
  have hfirst : ∑ q ∈ (Finset.univ : Finset (Fin sA × Fin sB)).filter (fun q => R q.1 q.2),
      (T.card : ℝ) * (((colourClass f q.1).card : ℝ) * ((colourClass g q.2).card : ℝ))
        / (Fintype.card G : ℝ)
      = (T.card : ℝ) *
          ((∑ q ∈ (Finset.univ : Finset (Fin sA × Fin sB)).filter (fun q => R q.1 q.2),
            ((colourClass f q.1).card : ℝ) * ((colourClass g q.2).card : ℝ))
              / (Fintype.card G : ℝ)) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rw [hfirst]
  refine add_le_add le_rfl ?_
  rw [← Finset.mul_sum]
  calc lam * (T.card : ℝ) *
        ∑ q ∈ (Finset.univ : Finset (Fin sA × Fin sB)).filter (fun q => R q.1 q.2),
          Real.sqrt (((colourClass f q.1).card : ℝ) * ((colourClass g q.2).card : ℝ))
      ≤ lam * (T.card : ℝ) * ((Fintype.card G : ℝ) * Real.sqrt ((sA : ℝ) * (sB : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_rect_le f g _) (by positivity)
    _ = lam * Real.sqrt ((sA : ℝ) * (sB : ℝ)) * ((Fintype.card G : ℝ) * (T.card : ℝ)) := by ring

end

end Expanders.Cayley
