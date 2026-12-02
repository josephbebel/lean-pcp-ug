import PCP.ALMSS.BestPoly

/-!
# ALMSS Lemma 66: the corrected table is close to `f`

`Δ(f, fhat) ≤ 2·δ`, where `δ` is the line-point failure rate of the best line oracle and `fhat` is
the corrected point table of `PCP.ALMSS.fhat` (Lemma 66 of Arora–Lund–Motwani–Sudan–Szegedy,
*Proof Verification and the Hardness of Approximation Problems*).

The proof has two halves:

* **Markov half** (`dist_fhat_le_two_basepointFailRate`): the corrected table
  `fhat x = plurality_h P_{x,h}(0)` differs from `f x` only where at least half the directions
  `h` disagree with `f x` at the basepoint, so `Δ(f, fhat) ≤ 2·(basepoint disagreement mass)`.
  This uses `PCP.ALMSS.eventProb_eq_le_half_of_pluralityValue_ne` and a Markov average.

* **Shear half** (`basepointFailRate_eq_lineFailRate`): the basepoint disagreement mass equals
  the full line-point failure rate, via the measure-preserving shear `(x,h,t) ↦ (x+t·h, h, t)`.
-/

namespace PCP.ALMSS
section

open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The basepoint disagreement mass `Pr_{x,h}[ P_{x,h}(0) ≠ f x ]`. -/
def basepointFailRate (f : (Fin m → F) → F) (r : ℕ) : ℝ :=
  eventProb (fun p : (Fin m → F) × (Fin m → F) =>
    (bestLinePoly f r p.1 p.2).eval 0 ≠ f p.1)

/-- Scalar factors out of the uniform average. -/
private theorem avg_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (g : Ω → ℝ) :
    Probability.avg (fun x => c * g x) = c * Probability.avg g := by
  unfold Probability.avg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Monotonicity of the uniform average. -/
private theorem avg_mono {Ω : Type*} [Fintype Ω] {a b : Ω → ℝ}
    (h : ∀ ω, a ω ≤ b ω) : Probability.avg a ≤ Probability.avg b := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

/-- **Markov half of ALMSS Lemma 66.**  The corrected table differs from `f` with
mass at most twice the basepoint disagreement mass. -/
theorem dist_fhat_le_two_basepointFailRate (f : (Fin m → F) → F) (r : ℕ) :
    dist f (fhat f r) ≤ 2 * basepointFailRate f r := by
  classical
  -- η x = Pr_h[ P_{x,h}(0) ≠ f x ];  basepointFailRate = avg_x η x.
  set η : (Fin m → F) → ℝ :=
    fun x => eventProb (fun h : Fin m → F => (bestLinePoly f r x h).eval 0 ≠ f x) with hη
  have hbase : basepointFailRate f r = Probability.avg η := by
    rw [basepointFailRate, eventProb_prod_eq_avg_right]
  -- E x = (f x ≠ fhat x);  on E, η x ≥ 1/2.
  set E : (Fin m → F) → Prop := fun x => f x ≠ fhat f r x with hE
  have hEhalf : ∀ x, E x → (1 / 2 : ℝ) ≤ η x := by
    intro x hx
    have hne : pluralityValue (fun h : Fin m → F => (bestLinePoly f r x h).eval 0) ≠ f x := by
      simpa [fhat] using (Ne.symm hx)
    have hhalf := eventProb_eq_le_half_of_pluralityValue_ne
      (fun h : Fin m → F => (bestLinePoly f r x h).eval 0) hne
    have hsplit :
        eventProb (fun h : Fin m → F => (bestLinePoly f r x h).eval 0 ≠ f x)
          = 1 - eventProb (fun h : Fin m → F => (bestLinePoly f r x h).eval 0 = f x) :=
      eventProb_not_eq_one_sub _
    rw [hη]; simp only; rw [hsplit]; linarith
  -- Markov: eventProb E ≤ 2 · avg η.
  have hpoint : ∀ x, (if E x then (1 / 2 : ℝ) else 0) ≤ η x := by
    intro x
    by_cases hx : E x
    · simp only [hx, ite_true]; exact hEhalf x hx
    · simp only [hx, ite_false]; exact eventProb_nonneg _
  have havg : Probability.avg (fun x => if E x then (1 / 2 : ℝ) else 0) = (1 / 2) * eventProb E := by
    unfold eventProb
    rw [← avg_const_mul]
    exact Probability.avg_eq_of_const (fun x => by by_cases hx : E x <;> simp [hx])
  have hmarkov : (1 / 2 : ℝ) * eventProb E ≤ Probability.avg η := by
    rw [← havg]; exact avg_mono hpoint
  rw [dist, hbase]
  -- `dist f (fhat f r) = eventProb E` and `2·avg η ≥ eventProb E`.
  have hdist : eventProb (fun x => f x ≠ fhat f r x) = eventProb E := rfl
  rw [hdist]; linarith

/-- An event over a product depending only on the first coordinate has the same
probability over the marginal. -/
theorem eventProb_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (Q : A → Prop) :
    eventProb (fun ω : A × B => Q ω.1) = eventProb Q := by
  rw [eventProb_prod_eq_avg_right]
  show Probability.avg (fun a : A => eventProb (fun _ : B => Q a))
      = Probability.avg (fun a : A => propIndicator (Q a))
  exact Probability.avg_eq_of_const (fun a => eventProb_const (Q a))

/-- The measure-preserving shear `((x,h),t) ↦ ((x+t·h, h), t)` on the line-point
sample space. -/
def shearEquiv (m : ℕ) :
    ((((Fin m → F) × (Fin m → F)) × F)) ≃ ((((Fin m → F) × (Fin m → F)) × F)) where
  toFun := fun p => ((lineMap p.1.1 p.1.2 p.2, p.1.2), p.2)
  invFun := fun p => ((lineMap p.1.1 p.1.2 (-p.2), p.1.2), p.2)
  left_inv := fun p => by
    obtain ⟨⟨x, h⟩, t⟩ := p
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i; simp only [lineMap]; ring
  right_inv := fun p => by
    obtain ⟨⟨x, h⟩, t⟩ := p
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i; simp only [lineMap]; ring

/-- **Shear half of ALMSS Lemma 66.**  The basepoint disagreement mass equals the
full line-point failure rate of the best line oracle.

Under the measure-preserving shear `((x,h),t) ↦ ((x+t·h, h), t)` the
test `P_{x,h}(t) = f(x+t·h)` reparameterizes to the basepoint test
`P_{x+t·h,h}(0) = f(x+t·h)`.  The reparameterization is a pointwise identity because
the best oracle is indexed by the geometric line (`bestLineOracle_shear`). -/
theorem basepointFailRate_eq_lineFailRate (f : (Fin m → F) → F) (r : ℕ) :
    basepointFailRate f r = lineFailRate f (bestLineOracle f r) := by
  have hiff : ∀ ω : ((Fin m → F) × (Fin m → F)) × F,
      ((bestLineOracle f r ω.1).eval ω.2 ≠ f (lineMap ω.1.1 ω.1.2 ω.2))
        ↔ ((bestLineOracle f r (shearEquiv m ω).1).eval 0 ≠ f (shearEquiv m ω).1.1) := by
    intro ω
    obtain ⟨⟨x, h⟩, t⟩ := ω
    show ((bestLineOracle f r (x, h)).eval t ≠ f (lineMap x h t))
       ↔ ((bestLineOracle f r (lineMap x h t, h)).eval 0 ≠ f (lineMap x h t))
    rw [bestLineOracle_shear f r x h t]
  rw [lineFailRate,
    eventProb_equiv (shearEquiv m)
      (fun p => (bestLineOracle f r p.1).eval p.2 ≠ f (lineMap p.1.1 p.1.2 p.2))
      (fun p => (bestLineOracle f r p.1).eval 0 ≠ f p.1.1) hiff,
    eventProb_prod_fst (Q := fun l : (Fin m → F) × (Fin m → F) =>
      (bestLineOracle f r l).eval 0 ≠ f l.1),
    basepointFailRate]
  simp only [bestLinePoly, Prod.mk.eta]

/-- **ALMSS Lemma 66.** The corrected table is close to `f`:
`Δ(f, fhat) ≤ 2 · lineFailRate f (bestLineOracle f r)`. -/
theorem dist_fhat_le_two_lineFailRate (f : (Fin m → F) → F) (r : ℕ) :
    dist f (fhat f r) ≤ 2 * lineFailRate f (bestLineOracle f r) := by
  rw [← basepointFailRate_eq_lineFailRate]
  exact dist_fhat_le_two_basepointFailRate f r

end

end
end PCP.ALMSS
