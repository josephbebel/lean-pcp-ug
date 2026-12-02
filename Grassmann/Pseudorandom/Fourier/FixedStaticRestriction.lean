import Grassmann.Pseudorandom.Fourier.PrefixRestriction
import Grassmann.Pseudorandom.Fourier.Inversion
import Grassmann.Pseudorandom.AppendixA.Inequalities
import Grassmann.Pseudorandom.Fourier.Product

/-!
# Fourier coefficients of restrictions with fixed static coordinates

Step 1 of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). Split the tuple coordinates into a "static" block and a
"live" block. When the static block is fixed to a value `s` rather than averaged, the Fourier
coefficient over the live coordinates is the sum over static frequencies of the full Fourier
coefficient, weighted by the static character `hCharacter B staticFreq s`
(`fourierCoeff_restrict_fixedStatic`, and `fourierCoeff_restrict_fixedStatic_sum` for an index
of the form `S ⊕ L`).

The static characters are signs. They cancel after averaging over `s`, which gives Parseval
identities for the restricted coefficients and an exact formula for shifted autocorrelations;
they are bounded by `1` in absolute value, which gives the triangle-inequality bounds
`abs_fourierCoeff_restrict_fixedStatic_le` and the Cauchy–Schwarz bounds on shifted
autocorrelations.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/--
Frequency-sum character orthogonality in un-normalized form: the character
double-sum over all frequencies collapses to `card · [x = y]`.  This is the
`∑` (rather than `card⁻¹ · ∑`) restatement of
`inv_card_mul_sum_hCharacter_mul_hCharacter_eq_if_eq`.
-/
theorem sum_hCharacter_mul_hCharacter_eq_card_mul_if
    {ι : Type u} {V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (x y : HVertex ι V) :
    (∑ T : ι → V, hCharacter B T x * hCharacter B T y) =
      (Fintype.card (HVertex ι V) : ℝ) * (if x = y then 1 else 0) := by
  have h := inv_card_mul_sum_hCharacter_mul_hCharacter_eq_if_eq B hB x y
  have hc : (Fintype.card (HVertex ι V) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (HVertex ι V) ≠ 0)
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/--
Fourier restriction with fixed static coordinates: fixing the prefix to `s` and taking the
Fourier coefficient over the tail at `liveFreq` gives
`∑_{staticFreq} Ĝ(staticFreq, liveFreq) · χ_{staticFreq}(s)`.
-/
theorem fourierCoeff_restrict_fixedStatic {t m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (Fin (t + m)) V → ℝ) (s : HVertex (Fin t) V)
    (liveFreq : Fin m → V) :
    fourierCoeff B (fun y : HVertex (Fin m) V => G (Fin.append s y)) liveFreq =
      ∑ staticFreq : Fin t → V,
        fourierCoeff B G (Fin.append staticFreq liveFreq) *
          hCharacter B staticFreq s := by
  classical
  have : Nonempty (HVertex (Fin t) V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex (Fin m) V) := ⟨fun _ => 0⟩
  -- Step 1: rewrite each summand as an average over split (static, live) pairs.
  have hsummand : ∀ sf : Fin t → V,
      fourierCoeff B G (Fin.append sf liveFreq) * hCharacter B sf s =
        Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
          G (Fin.append p.1 p.2) * hCharacter B liveFreq p.2 *
            (hCharacter B sf p.1 * hCharacter B sf s)) := by
    intro sf
    have h1 : fourierCoeff B G (Fin.append sf liveFreq) =
        Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
          G (Fin.append p.1 p.2) * hCharacter B liveFreq p.2 *
            hCharacter B sf p.1) := by
      unfold fourierCoeff
      calc
        Probability.avg (fun z : HVertex (Fin (t + m)) V =>
            G z * hCharacter B (Fin.append sf liveFreq) z)
            = Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
                G (Fin.append p.1 p.2) *
                  hCharacter B (Fin.append sf liveFreq) (Fin.append p.1 p.2)) := by
              exact (avg_comp_equiv (Fin.appendEquiv t m)
                (fun z : HVertex (Fin (t + m)) V =>
                  G z * hCharacter B (Fin.append sf liveFreq) z)).symm
        _ = Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
              G (Fin.append p.1 p.2) * hCharacter B liveFreq p.2 *
                hCharacter B sf p.1) := by
              apply Probability.avg_eq_of_const
              intro p
              rw [hCharacter_append]
              simp
              ring
    rw [h1, mul_comm, ← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro p
    ring
  -- Step 2: swap the finite sum with the average, apply orthogonality, collapse the delta.
  set cardT : ℝ := (Fintype.card (HVertex (Fin t) V) : ℝ) with hcardT
  have hcTne : cardT ≠ 0 := by
    rw [hcardT]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (HVertex (Fin t) V) ≠ 0)
  symm
  calc
    (∑ staticFreq : Fin t → V,
        fourierCoeff B G (Fin.append staticFreq liveFreq) *
          hCharacter B staticFreq s)
        = ∑ sf : Fin t → V,
            Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
              G (Fin.append p.1 p.2) * hCharacter B liveFreq p.2 *
                (hCharacter B sf p.1 * hCharacter B sf s)) := by
          apply Finset.sum_congr rfl
          intro sf _
          exact hsummand sf
    _ = Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
          ∑ sf : Fin t → V,
            G (Fin.append p.1 p.2) * hCharacter B liveFreq p.2 *
              (hCharacter B sf p.1 * hCharacter B sf s)) := by
          rw [← Probability.avg_sum_comm]
    _ = Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
          G (Fin.append p.1 p.2) * hCharacter B liveFreq p.2 *
            (cardT * (if p.1 = s then 1 else 0))) := by
          apply Probability.avg_eq_of_const
          intro p
          rw [← Finset.mul_sum]
          rw [sum_hCharacter_mul_hCharacter_eq_card_mul_if B hB p.1 s, ← hcardT]
    _ = Probability.avg (fun x : HVertex (Fin t) V =>
          Probability.avg (fun y : HVertex (Fin m) V =>
            G (Fin.append x y) * hCharacter B liveFreq y *
              (cardT * (if x = s then 1 else 0)))) := by
          rw [Probability.avg_prod_eq_avg_avg
            (fun (x : HVertex (Fin t) V) (y : HVertex (Fin m) V) =>
              G (Fin.append x y) * hCharacter B liveFreq y *
                (cardT * (if x = s then 1 else 0)))]
    _ = fourierCoeff B (fun y : HVertex (Fin m) V => G (Fin.append s y)) liveFreq := by
          -- Inner: pull the (x-only) constant out of the y-average.
          have hinner : ∀ x : HVertex (Fin t) V,
              Probability.avg (fun y : HVertex (Fin m) V =>
                G (Fin.append x y) * hCharacter B liveFreq y *
                  (cardT * (if x = s then 1 else 0))) =
                cardT * (if x = s then 1 else 0) *
                  Probability.avg (fun y : HVertex (Fin m) V =>
                    G (Fin.append x y) * hCharacter B liveFreq y) := by
            intro x
            rw [← Probability.avg_mul_left]
            apply Probability.avg_eq_of_const
            intro y
            ring
          -- Outer: the delta collapses the x-average onto x = s.
          have hcollapse : ∀ g : HVertex (Fin t) V → ℝ,
              Probability.avg (fun x : HVertex (Fin t) V =>
                cardT * (if x = s then 1 else 0) * g x) = g s := by
            intro g
            have hrw : (fun x : HVertex (Fin t) V =>
                cardT * (if x = s then 1 else 0) * g x)
                = (fun x : HVertex (Fin t) V => cardT * (if x = s then g x else 0)) := by
              funext x; by_cases hx : x = s <;> simp [hx]
            rw [hrw, Probability.avg_mul_left]
            unfold Probability.avg
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ite_true]
            rw [hcardT] at hcTne ⊢
            field_simp
          simp only [hinner]
          rw [hcollapse (fun x : HVertex (Fin t) V =>
            Probability.avg (fun y : HVertex (Fin m) V =>
              G (Fin.append x y) * hCharacter B liveFreq y))]
          unfold fourierCoeff
          rfl

/--
Character split over a `Sum` index: fixing the static block `x` and the live
block `z` factors the tuple character into the static and live characters.
-/
theorem hCharacter_sumElim {S L : Type*} {V : Type*}
    [Fintype S] [Fintype L] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T : S ⊕ L → V) (x : HVertex S V) (z : HVertex L V) :
    hCharacter B T (Sum.elim x z) =
      hCharacter B (fun a => T (Sum.inl a)) x *
        hCharacter B (fun b => T (Sum.inr b)) z := by
  classical
  unfold hCharacter
  rw [Fintype.prod_sum_type]
  simp

/--
Fourier restriction with fixed static coordinates, for an index of the form `S ⊕ L`: the same
identity as `fourierCoeff_restrict_fixedStatic`, with the static/live split given by a `Sum` of
finite index types instead of a `Fin` prefix and tail. Coordinates split by the Section 5.5
equivalence `blockSplitEquiv` have this form: `CleanKVariableIndex` holds the live variables (the
`K₁, …, K₄` variables of Section 7, Fourier-expanded) and `CleanKAmbientStaticIndex` the static
ones (`g, r, v`, `Δtail, Ω₁, Ω₂`, `Γ, Γ̄, w, Ψ₇b`, held fixed).
-/
theorem fourierCoeff_restrict_fixedStatic_sum {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ) (s : HVertex S V) (liveFreq : L → V) :
    fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq =
      ∑ staticFreq : S → V,
        fourierCoeff B G (Sum.elim staticFreq liveFreq) *
          hCharacter B staticFreq s := by
  classical
  have : Nonempty (HVertex S V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex L V) := ⟨fun _ => 0⟩
  have hsummand : ∀ sf : S → V,
      fourierCoeff B G (Sum.elim sf liveFreq) * hCharacter B sf s =
        Probability.avg (fun p : HVertex S V × HVertex L V =>
          G (Sum.elim p.1 p.2) * hCharacter B liveFreq p.2 *
            (hCharacter B sf p.1 * hCharacter B sf s)) := by
    intro sf
    have h1 : fourierCoeff B G (Sum.elim sf liveFreq) =
        Probability.avg (fun p : HVertex S V × HVertex L V =>
          G (Sum.elim p.1 p.2) * hCharacter B liveFreq p.2 *
            hCharacter B sf p.1) := by
      unfold fourierCoeff
      calc
        Probability.avg (fun z : HVertex (S ⊕ L) V =>
            G z * hCharacter B (Sum.elim sf liveFreq) z)
            = Probability.avg (fun p : HVertex S V × HVertex L V =>
                G (Sum.elim p.1 p.2) *
                  hCharacter B (Sum.elim sf liveFreq) (Sum.elim p.1 p.2)) := by
              exact (avg_comp_equiv (Equiv.sumArrowEquivProdArrow S L V).symm
                (fun z : HVertex (S ⊕ L) V =>
                  G z * hCharacter B (Sum.elim sf liveFreq) z)).symm
        _ = Probability.avg (fun p : HVertex S V × HVertex L V =>
              G (Sum.elim p.1 p.2) * hCharacter B liveFreq p.2 *
                hCharacter B sf p.1) := by
              apply Probability.avg_eq_of_const
              intro p
              rw [hCharacter_sumElim]
              simp
              ring
    rw [h1, mul_comm, ← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro p
    ring
  set cardT : ℝ := (Fintype.card (HVertex S V) : ℝ) with hcardT
  have hcTne : cardT ≠ 0 := by
    rw [hcardT]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (HVertex S V) ≠ 0)
  symm
  calc
    (∑ staticFreq : S → V,
        fourierCoeff B G (Sum.elim staticFreq liveFreq) *
          hCharacter B staticFreq s)
        = ∑ sf : S → V,
            Probability.avg (fun p : HVertex S V × HVertex L V =>
              G (Sum.elim p.1 p.2) * hCharacter B liveFreq p.2 *
                (hCharacter B sf p.1 * hCharacter B sf s)) := by
          apply Finset.sum_congr rfl
          intro sf _
          exact hsummand sf
    _ = Probability.avg (fun p : HVertex S V × HVertex L V =>
          ∑ sf : S → V,
            G (Sum.elim p.1 p.2) * hCharacter B liveFreq p.2 *
              (hCharacter B sf p.1 * hCharacter B sf s)) := by
          rw [← Probability.avg_sum_comm]
    _ = Probability.avg (fun p : HVertex S V × HVertex L V =>
          G (Sum.elim p.1 p.2) * hCharacter B liveFreq p.2 *
            (cardT * (if p.1 = s then 1 else 0))) := by
          apply Probability.avg_eq_of_const
          intro p
          rw [← Finset.mul_sum]
          rw [sum_hCharacter_mul_hCharacter_eq_card_mul_if B hB p.1 s, ← hcardT]
    _ = Probability.avg (fun x : HVertex S V =>
          Probability.avg (fun y : HVertex L V =>
            G (Sum.elim x y) * hCharacter B liveFreq y *
              (cardT * (if x = s then 1 else 0)))) := by
          rw [Probability.avg_prod_eq_avg_avg
            (fun (x : HVertex S V) (y : HVertex L V) =>
              G (Sum.elim x y) * hCharacter B liveFreq y *
                (cardT * (if x = s then 1 else 0)))]
    _ = fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq := by
          have hinner : ∀ x : HVertex S V,
              Probability.avg (fun y : HVertex L V =>
                G (Sum.elim x y) * hCharacter B liveFreq y *
                  (cardT * (if x = s then 1 else 0))) =
                cardT * (if x = s then 1 else 0) *
                  Probability.avg (fun y : HVertex L V =>
                    G (Sum.elim x y) * hCharacter B liveFreq y) := by
            intro x
            rw [← Probability.avg_mul_left]
            apply Probability.avg_eq_of_const
            intro y
            ring
          have hcollapse : ∀ g : HVertex S V → ℝ,
              Probability.avg (fun x : HVertex S V =>
                cardT * (if x = s then 1 else 0) * g x) = g s := by
            intro g
            have hrw : (fun x : HVertex S V =>
                cardT * (if x = s then 1 else 0) * g x)
                = (fun x : HVertex S V => cardT * (if x = s then g x else 0)) := by
              funext x; by_cases hx : x = s <;> simp [hx]
            rw [hrw, Probability.avg_mul_left]
            unfold Probability.avg
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ite_true]
            rw [hcardT] at hcTne ⊢
            field_simp
          simp only [hinner]
          rw [hcollapse (fun x : HVertex S V =>
            Probability.avg (fun y : HVertex L V =>
              G (Sum.elim x y) * hCharacter B liveFreq y))]
          unfold fourierCoeff
          rfl

/--
Parseval for a restriction with fixed static coordinates, at one live frequency: the average over
`s` of the squared live Fourier coefficient equals `∑_{staticFreq} Ĝ(staticFreq, liveFreq)²`.
The static characters cancel in the average over `s`, by character orthogonality.
-/
theorem avg_fourierCoeff_restrict_fixedStatic_sum_sq {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ) (liveFreq : L → V) :
    Probability.avg (fun s : HVertex S V =>
      (fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq) ^ 2) =
      ∑ staticFreq : S → V,
        (fourierCoeff B G (Sum.elim staticFreq liveFreq)) ^ 2 := by
  classical
  let a : (S → V) → ℝ := fun staticFreq =>
    fourierCoeff B G (Sum.elim staticFreq liveFreq)
  calc
    Probability.avg (fun s : HVertex S V =>
      (fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq) ^ 2)
        = Probability.avg (fun s : HVertex S V =>
            (∑ staticFreq : S → V, a staticFreq * hCharacter B staticFreq s) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro s
          rw [fourierCoeff_restrict_fixedStatic_sum B hB G s liveFreq]
    _ = Probability.avg (fun s : HVertex S V =>
          ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
            a staticFreq * a staticFreq' *
              (hCharacter B staticFreq s * hCharacter B staticFreq' s)) := by
          apply Probability.avg_eq_of_const
          intro s
          rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro staticFreq _
          apply Finset.sum_congr rfl
          intro staticFreq' _
          ring
    _ = ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
          a staticFreq * a staticFreq' *
            Probability.avg (fun s : HVertex S V =>
              hCharacter B staticFreq s * hCharacter B staticFreq' s) := by
          rw [Probability.avg_sum_comm]
          apply Finset.sum_congr rfl
          intro staticFreq _
          rw [Probability.avg_sum_comm]
          apply Finset.sum_congr rfl
          intro staticFreq' _
          rw [Probability.avg_mul_left]
    _ = ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
          a staticFreq * a staticFreq' *
            (if staticFreq = staticFreq' then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro staticFreq _
          apply Finset.sum_congr rfl
          intro staticFreq' _
          rw [avg_hCharacter_mul_eq_if_eq B hB]
    _ = ∑ staticFreq : S → V, (a staticFreq) ^ 2 := by
          apply Finset.sum_congr rfl
          intro staticFreq _
          rw [Finset.sum_eq_single staticFreq]
          · rw [ite_eq_left rfl]
            ring
          · intro staticFreq' _ hne
            rw [ite_eq_right]
            · ring
            · intro h
              exact hne h.symm
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ staticFreq))

/--
Summing `avg_fourierCoeff_restrict_fixedStatic_sum_sq` over all live frequencies gives the full
Fourier mass `∑ Ĝ(T)²` of `G`.
-/
theorem sum_avg_fourierCoeff_restrict_fixedStatic_sum_sq {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ) :
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        (fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq) ^ 2)) =
      ∑ fullFreq : S ⊕ L → V, (fourierCoeff B G fullFreq) ^ 2 := by
  classical
  calc
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        (fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq) ^ 2))
        = ∑ liveFreq : L → V, ∑ staticFreq : S → V,
            (fourierCoeff B G (Sum.elim staticFreq liveFreq)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro liveFreq _
          rw [avg_fourierCoeff_restrict_fixedStatic_sum_sq B hB G liveFreq]
    _ = ∑ staticFreq : S → V, ∑ liveFreq : L → V,
          (fourierCoeff B G (Sum.elim staticFreq liveFreq)) ^ 2 := by
          rw [Finset.sum_comm]
    _ = ∑ p : (S → V) × (L → V),
          (fourierCoeff B G (Sum.elim p.1 p.2)) ^ 2 := by
          rw [Fintype.sum_prod_type]
    _ = ∑ fullFreq : S ⊕ L → V, (fourierCoeff B G fullFreq) ^ 2 := by
          exact Equiv.sum_comp (Equiv.sumArrowEquivProdArrow S L V).symm
            (fun fullFreq : S ⊕ L → V => (fourierCoeff B G fullFreq) ^ 2)

/--
The summed restricted Parseval identity in terms of the `L²` mass: the sum over live frequencies
of the averaged squared restricted coefficients equals `E[G²]`.
-/
theorem sum_avg_fourierCoeff_restrict_fixedStatic_sum_sq_eq_avg_sq
    {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ) :
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        (fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq) ^ 2)) =
      Probability.avg (fun z : HVertex (S ⊕ L) V => G z ^ 2) := by
  rw [sum_avg_fourierCoeff_restrict_fixedStatic_sum_sq B hB G,
    sum_fourierCoeff_sq_eq_avg_sq B hB G]

/--
Shifted autocorrelation of restricted coefficients. For shifts `staticShift` and `liveShift`,
the sum over live frequencies of the average over `s` of
`χ_{staticShift}(s) · ĝ_s(liveFreq) · ĝ_s(liveFreq + liveShift)` (with `g_s` the restriction of `G`
to static value `s`) equals the full shifted autocorrelation
`∑_T Ĝ(T) Ĝ(T + (staticShift, liveShift))`. The proof expands both restricted coefficients by
`fourierCoeff_restrict_fixedStatic_sum` and removes the static characters by orthogonality.
-/
theorem sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_eq_sum_fullCoeff_shifted
    {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ)
    (staticShift : S → V) (liveShift : L → V) :
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l))) =
      ∑ fullFreq : S ⊕ L → V,
        fourierCoeff B G fullFreq *
          fourierCoeff B G
            (fun i => fullFreq i + Sum.elim staticShift liveShift i) := by
  classical
  let coeff : (S ⊕ L → V) → ℝ := fun fullFreq => fourierCoeff B G fullFreq
  have hcollapse : ∀ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l)) =
        ∑ staticFreq : S → V,
          coeff (Sum.elim staticFreq liveFreq) *
            coeff
              (Sum.elim (fun x => staticFreq x + staticShift x)
                (fun l => liveFreq l + liveShift l)) := by
    intro liveFreq
    let a : (S → V) → ℝ := fun staticFreq =>
      coeff (Sum.elim staticFreq liveFreq)
    let b : (S → V) → ℝ := fun staticFreq =>
      coeff (Sum.elim staticFreq (fun l => liveFreq l + liveShift l))
    have hstaticTarget : ∀ staticFreq : S → V,
        (∀ x : S, staticShift x + staticFreq x +
            (staticFreq x + staticShift x) = 0) := by
      intro staticFreq x
      rw [show staticShift x + staticFreq x + (staticFreq x + staticShift x) =
          (staticShift x + staticShift x) + (staticFreq x + staticFreq x) by abel]
      rw [add_self_eq_zero_of_f2, add_self_eq_zero_of_f2, zero_add]
    have hstaticEq_of_guard : ∀ staticFreq staticFreq' : S → V,
        (∀ x : S, staticShift x + staticFreq x + staticFreq' x = 0) →
          staticFreq' = fun x => staticFreq x + staticShift x := by
      intro staticFreq staticFreq' hguard
      funext x
      have hx : (staticShift x + staticFreq x) + staticFreq' x = 0 := by
        simpa [add_assoc] using hguard x
      have hfreq := (add_eq_zero_iff_eq_of_f2
        (staticShift x + staticFreq x) (staticFreq' x)).mp hx
      rw [← hfreq, add_comm]
    have hexpand : ∀ s : HVertex S V,
        hCharacter B staticShift s *
            (∑ staticFreq : S → V, a staticFreq * hCharacter B staticFreq s) *
            (∑ staticFreq' : S → V, b staticFreq' * hCharacter B staticFreq' s) =
          ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
            a staticFreq * b staticFreq' *
              (hCharacter B staticShift s * hCharacter B staticFreq s *
                hCharacter B staticFreq' s) := by
      intro s
      calc
        hCharacter B staticShift s *
            (∑ staticFreq : S → V, a staticFreq * hCharacter B staticFreq s) *
            (∑ staticFreq' : S → V, b staticFreq' * hCharacter B staticFreq' s)
            =
          (∑ staticFreq : S → V,
              hCharacter B staticShift s *
                (a staticFreq * hCharacter B staticFreq s)) *
            (∑ staticFreq' : S → V,
              b staticFreq' * hCharacter B staticFreq' s) := by
              rw [show hCharacter B staticShift s *
                  (∑ staticFreq : S → V,
                    a staticFreq * hCharacter B staticFreq s) =
                  ∑ staticFreq : S → V,
                    hCharacter B staticShift s *
                      (a staticFreq * hCharacter B staticFreq s) by
                rw [Finset.mul_sum]]
        _ = ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
              (hCharacter B staticShift s *
                  (a staticFreq * hCharacter B staticFreq s)) *
                (b staticFreq' * hCharacter B staticFreq' s) := by
              rw [Finset.sum_mul_sum]
        _ = ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
              a staticFreq * b staticFreq' *
                (hCharacter B staticShift s * hCharacter B staticFreq s *
                  hCharacter B staticFreq' s) := by
              apply Finset.sum_congr rfl
              intro staticFreq _
              apply Finset.sum_congr rfl
              intro staticFreq' _
              ring
    calc
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l))
          = Probability.avg (fun s : HVertex S V =>
              hCharacter B staticShift s *
                (∑ staticFreq : S → V,
                  a staticFreq * hCharacter B staticFreq s) *
                (∑ staticFreq' : S → V,
                  b staticFreq' * hCharacter B staticFreq' s)) := by
            apply Probability.avg_eq_of_const
            intro s
            rw [fourierCoeff_restrict_fixedStatic_sum B hB G s liveFreq]
            rw [fourierCoeff_restrict_fixedStatic_sum B hB G s
              (fun l => liveFreq l + liveShift l)]
      _ = Probability.avg (fun s : HVertex S V =>
            ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
              a staticFreq * b staticFreq' *
                (hCharacter B staticShift s * hCharacter B staticFreq s *
                  hCharacter B staticFreq' s)) := by
            apply Probability.avg_eq_of_const
            intro s
            exact hexpand s
      _ = ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
            Probability.avg (fun s : HVertex S V =>
              a staticFreq * b staticFreq' *
                (hCharacter B staticShift s * hCharacter B staticFreq s *
                  hCharacter B staticFreq' s)) := by
            rw [Probability.avg_sum_comm]
            apply Finset.sum_congr rfl
            intro staticFreq _
            rw [Probability.avg_sum_comm]
      _ = ∑ staticFreq : S → V, ∑ staticFreq' : S → V,
            a staticFreq * b staticFreq' *
              (if (∀ x : S,
                    staticShift x + staticFreq x + staticFreq' x = 0) then
                1 else 0) := by
            apply Finset.sum_congr rfl
            intro staticFreq _
            apply Finset.sum_congr rfl
            intro staticFreq' _
            exact avg_const_mul_hCharacter_three_mul_eq_if_sum_eq_zero B hB
              (a staticFreq * b staticFreq') staticShift staticFreq staticFreq'
      _ = ∑ staticFreq : S → V,
            a staticFreq * b (fun x => staticFreq x + staticShift x) := by
            apply Finset.sum_congr rfl
            intro staticFreq _
            rw [Finset.sum_eq_single (fun x => staticFreq x + staticShift x)]
            · rw [ite_eq_left (hstaticTarget staticFreq)]
              ring
            · intro staticFreq' _ hne
              have hnot :
                  ¬ (∀ x : S, staticShift x + staticFreq x + staticFreq' x = 0) := by
                intro hguard
                exact hne (hstaticEq_of_guard staticFreq staticFreq' hguard)
              rw [ite_eq_right hnot]
              ring
            · intro hnot_mem
              exact False.elim (hnot_mem (Finset.mem_univ _))
  calc
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l)))
        = ∑ liveFreq : L → V, ∑ staticFreq : S → V,
            coeff (Sum.elim staticFreq liveFreq) *
              coeff
                (Sum.elim (fun x => staticFreq x + staticShift x)
                  (fun l => liveFreq l + liveShift l)) := by
          apply Finset.sum_congr rfl
          intro liveFreq _
          exact hcollapse liveFreq
    _ = ∑ p : (S → V) × (L → V),
          coeff (Sum.elim p.1 p.2) *
            coeff
              (Sum.elim (fun x => p.1 x + staticShift x)
                (fun l => p.2 l + liveShift l)) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ fullFreq : S ⊕ L → V,
          coeff fullFreq *
            coeff (fun i => fullFreq i + Sum.elim staticShift liveShift i) := by
          calc
            (∑ p : (S → V) × (L → V),
              coeff (Sum.elim p.1 p.2) *
                coeff
                  (Sum.elim (fun x => p.1 x + staticShift x)
                    (fun l => p.2 l + liveShift l)))
                =
              ∑ p : (S → V) × (L → V),
                coeff ((Equiv.sumArrowEquivProdArrow S L V).symm p) *
                  coeff
                    (fun i =>
                      (Equiv.sumArrowEquivProdArrow S L V).symm p i +
                        Sum.elim staticShift liveShift i) := by
                  apply Finset.sum_congr rfl
                  intro p _
                  cases p with
                  | mk staticFreq liveFreq =>
                      have hfreq :
                          (fun i : S ⊕ L =>
                            Sum.elim staticFreq liveFreq i +
                              Sum.elim staticShift liveShift i) =
                            Sum.elim (fun x => staticFreq x + staticShift x)
                              (fun l => liveFreq l + liveShift l) := by
                        funext i
                        cases i <;> rfl
                      rw [← hfreq]
                      rfl
            _ = ∑ fullFreq : S ⊕ L → V,
                  coeff fullFreq *
                    coeff (fun i => fullFreq i + Sum.elim staticShift liveShift i) := by
                  exact Equiv.sum_comp (Equiv.sumArrowEquivProdArrow S L V).symm
                    (fun fullFreq : S ⊕ L → V =>
                      coeff fullFreq *
                        coeff (fun i => fullFreq i + Sum.elim staticShift liveShift i))

/--
The convolution form of
`sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_eq_sum_fullCoeff_shifted`: the sum of
`Ĝ(P) Ĝ(Q)` over pairs with `P + Q = (staticShift, liveShift)` equals the shifted
autocorrelation of the restricted coefficients.
-/
theorem sum_pair_fourierCoeff_split_shift_eq_sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul
    {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ)
    (staticShift : S → V) (liveShift : L → V) :
    (∑ p : (S ⊕ L → V) × (S ⊕ L → V),
      fourierCoeff B G p.1 * fourierCoeff B G p.2 *
        (if (fun i => p.1 i + p.2 i) = Sum.elim staticShift liveShift then
          1 else 0)) =
      ∑ liveFreq : L → V,
        Probability.avg (fun s : HVertex S V =>
          hCharacter B staticShift s *
            fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
            fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
              (fun l => liveFreq l + liveShift l)) := by
  classical
  let coeff : (S ⊕ L → V) → ℝ := fun fullFreq => fourierCoeff B G fullFreq
  calc
    (∑ p : (S ⊕ L → V) × (S ⊕ L → V),
      fourierCoeff B G p.1 * fourierCoeff B G p.2 *
        (if (fun i => p.1 i + p.2 i) = Sum.elim staticShift liveShift then
          1 else 0))
        = ∑ fullFreq : S ⊕ L → V,
            coeff fullFreq *
              coeff (fun i => Sum.elim staticShift liveShift i + fullFreq i) := by
          exact sum_pair_frequency_add_eq_convolution
            (fun fullFreq : S ⊕ L → V => fourierCoeff B G fullFreq)
            (fun fullFreq : S ⊕ L → V => fourierCoeff B G fullFreq)
            (Sum.elim staticShift liveShift)
    _ = ∑ fullFreq : S ⊕ L → V,
          coeff fullFreq *
            coeff (fun i => fullFreq i + Sum.elim staticShift liveShift i) := by
          apply Finset.sum_congr rfl
          intro fullFreq _
          have hfreq :
              (fun i => Sum.elim staticShift liveShift i + fullFreq i) =
                fun i => fullFreq i + Sum.elim staticShift liveShift i := by
            funext i
            rw [add_comm]
          rw [hfreq]
    _ = ∑ liveFreq : L → V,
        Probability.avg (fun s : HVertex S V =>
          hCharacter B staticShift s *
            fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
            fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
              (fun l => liveFreq l + liveShift l)) := by
          rw [sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_eq_sum_fullCoeff_shifted
            B hB G staticShift liveShift]

/--
The shifted autocorrelation of restricted coefficients (with the static character
`χ_{staticShift}(s)` as a weight) is at most the restricted square mass
`∑_{liveFreq} E_s[ĝ_s(liveFreq)²]`. For each `s` this is Cauchy–Schwarz in the live frequency,
using `|χ| ≤ 1` and that translating the live frequency by `liveShift` does not change the
square sum.
-/
theorem sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_sum_avg_sq
    {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (S ⊕ L) V → ℝ)
    (staticShift : S → V) (liveShift : L → V) :
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l))) ≤
      (∑ liveFreq : L → V,
        Probability.avg (fun s : HVertex S V =>
          (fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq) ^ 2)) := by
  classical
  let coeff : HVertex S V → (L → V) → ℝ := fun s liveFreq =>
    fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq
  have hstatic : ∀ s : HVertex S V,
      (∑ liveFreq : L → V,
        hCharacter B staticShift s * coeff s liveFreq *
          coeff s (fun l => liveFreq l + liveShift l)) ≤
        ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
    intro s
    let liveTranslate : (L → V) ≃ (L → V) :=
      { toFun := fun liveFreq => fun l => liveFreq l + liveShift l
        invFun := fun liveFreq => fun l => liveFreq l + liveShift l
        left_inv := by
          intro liveFreq
          funext l
          change (liveFreq l + liveShift l) + liveShift l = liveFreq l
          rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
        right_inv := by
          intro liveFreq
          funext l
          change (liveFreq l + liveShift l) + liveShift l = liveFreq l
          rw [add_assoc, add_self_eq_zero_of_f2, add_zero] }
    have hshiftSq :
        (∑ liveFreq : L → V,
          (coeff s (fun l => liveFreq l + liveShift l)) ^ 2) =
          ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
      change (∑ liveFreq : L → V, (coeff s (liveTranslate liveFreq)) ^ 2) =
        ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2
      exact Equiv.sum_comp liveTranslate (fun liveFreq : L → V => (coeff s liveFreq) ^ 2)
    set corr : ℝ :=
      ∑ liveFreq : L → V,
        coeff s liveFreq * coeff s (fun l => liveFreq l + liveShift l) with hcorr
    have hchar_abs : |hCharacter B staticShift s| ≤ 1 := by
      have hsq : hCharacter B staticShift s ^ 2 = 1 := hCharacter_sq B staticShift s
      nlinarith [sq_abs (hCharacter B staticShift s), abs_nonneg (hCharacter B staticShift s)]
    have hchar_corr :
        hCharacter B staticShift s * corr ≤ |corr| := by
      calc
        hCharacter B staticShift s * corr ≤ |hCharacter B staticShift s * corr| :=
          le_abs_self _
        _ = |hCharacter B staticShift s| * |corr| := by rw [abs_mul]
        _ ≤ 1 * |corr| := by
          exact mul_le_mul_of_nonneg_right hchar_abs (abs_nonneg corr)
        _ = |corr| := by rw [one_mul]
    have hcs :
        |corr| ≤
          √(∑ liveFreq : L → V, (coeff s liveFreq) ^ 2) *
            √(∑ liveFreq : L → V,
              (coeff s (fun l => liveFreq l + liveShift l)) ^ 2) := by
      rw [hcorr]
      exact two_factor_sum_mul_abs_le_sqrt_sums
        (fun liveFreq : L → V => coeff s liveFreq)
        (fun liveFreq : L → V => coeff s (fun l => liveFreq l + liveShift l))
    have hsum_nonneg : 0 ≤ ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
      positivity
    have hcollapse :
        √(∑ liveFreq : L → V, (coeff s liveFreq) ^ 2) *
            √(∑ liveFreq : L → V,
              (coeff s (fun l => liveFreq l + liveShift l)) ^ 2) =
          ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
      rw [hshiftSq]
      rw [← sq]
      exact Real.sq_sqrt hsum_nonneg
    have hfactor :
        (∑ liveFreq : L → V,
          hCharacter B staticShift s * coeff s liveFreq *
            coeff s (fun l => liveFreq l + liveShift l)) =
          hCharacter B staticShift s * corr := by
      rw [hcorr, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro liveFreq _
      ring
    rw [hfactor]
    exact hchar_corr.trans (hcs.trans_eq hcollapse)
  change
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s * coeff s liveFreq *
          coeff s (fun l => liveFreq l + liveShift l))) ≤
      (∑ liveFreq : L → V,
        Probability.avg (fun s : HVertex S V => (coeff s liveFreq) ^ 2))
  calc
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s * coeff s liveFreq *
          coeff s (fun l => liveFreq l + liveShift l)))
        = Probability.avg (fun s : HVertex S V =>
            ∑ liveFreq : L → V,
              hCharacter B staticShift s * coeff s liveFreq *
                coeff s (fun l => liveFreq l + liveShift l)) := by
          rw [Probability.avg_sum_comm]
    _ ≤ Probability.avg (fun s : HVertex S V =>
          ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2) := by
          exact Probability.avg_le_avg hstatic
    _ = (∑ liveFreq : L → V,
          Probability.avg (fun s : HVertex S V => (coeff s liveFreq) ^ 2)) := by
          rw [Probability.avg_sum_comm]

/--
Absolute-value version of
`sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_sum_avg_sq`: the absolute value of
the weighted shifted autocorrelation is at most the restricted square mass. For each `s` the
static character is discarded using `|χ| = 1` and the live autocorrelation is bounded by
Cauchy–Schwarz.
-/
theorem abs_sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_sum_avg_sq
    {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (S ⊕ L) V → ℝ)
    (staticShift : S → V) (liveShift : L → V) :
    |∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l))| ≤
      (∑ liveFreq : L → V,
        Probability.avg (fun s : HVertex S V =>
          (fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq) ^ 2)) := by
  classical
  have : Nonempty (HVertex S V) := ⟨fun _ => 0⟩
  let coeff : HVertex S V → (L → V) → ℝ := fun s liveFreq =>
    fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq
  have hstatic : ∀ s : HVertex S V,
      |∑ liveFreq : L → V,
        hCharacter B staticShift s * coeff s liveFreq *
          coeff s (fun l => liveFreq l + liveShift l)| ≤
        ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
    intro s
    let liveTranslate : (L → V) ≃ (L → V) :=
      { toFun := fun liveFreq => fun l => liveFreq l + liveShift l
        invFun := fun liveFreq => fun l => liveFreq l + liveShift l
        left_inv := by
          intro liveFreq
          funext l
          change (liveFreq l + liveShift l) + liveShift l = liveFreq l
          rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
        right_inv := by
          intro liveFreq
          funext l
          change (liveFreq l + liveShift l) + liveShift l = liveFreq l
          rw [add_assoc, add_self_eq_zero_of_f2, add_zero] }
    have hshiftSq :
        (∑ liveFreq : L → V,
          (coeff s (fun l => liveFreq l + liveShift l)) ^ 2) =
          ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
      change (∑ liveFreq : L → V, (coeff s (liveTranslate liveFreq)) ^ 2) =
        ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2
      exact Equiv.sum_comp liveTranslate (fun liveFreq : L → V => (coeff s liveFreq) ^ 2)
    have hcharSq :
        (∑ liveFreq : L → V,
          (hCharacter B staticShift s * coeff s liveFreq) ^ 2) =
          ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
      apply Finset.sum_congr rfl
      intro liveFreq _
      rw [mul_pow, hCharacter_sq B staticShift s, one_mul]
    have hcs :
        |∑ liveFreq : L → V,
          (hCharacter B staticShift s * coeff s liveFreq) *
            coeff s (fun l => liveFreq l + liveShift l)| ≤
          √(∑ liveFreq : L → V,
              (hCharacter B staticShift s * coeff s liveFreq) ^ 2) *
            √(∑ liveFreq : L → V,
              (coeff s (fun l => liveFreq l + liveShift l)) ^ 2) := by
      exact two_factor_sum_mul_abs_le_sqrt_sums
        (fun liveFreq : L → V => hCharacter B staticShift s * coeff s liveFreq)
        (fun liveFreq : L → V => coeff s (fun l => liveFreq l + liveShift l))
    have hsum_nonneg : 0 ≤ ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
      positivity
    have hcollapse :
        √(∑ liveFreq : L → V,
            (hCharacter B staticShift s * coeff s liveFreq) ^ 2) *
          √(∑ liveFreq : L → V,
            (coeff s (fun l => liveFreq l + liveShift l)) ^ 2) =
          ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2 := by
      rw [hcharSq, hshiftSq]
      rw [← sq]
      exact Real.sq_sqrt hsum_nonneg
    have hfactor :
        (∑ liveFreq : L → V,
          hCharacter B staticShift s * coeff s liveFreq *
            coeff s (fun l => liveFreq l + liveShift l)) =
          ∑ liveFreq : L → V,
            (hCharacter B staticShift s * coeff s liveFreq) *
              coeff s (fun l => liveFreq l + liveShift l) := by
      apply Finset.sum_congr rfl
      intro liveFreq _
      ring
    rw [hfactor]
    exact hcs.trans_eq hcollapse
  change
    |∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s * coeff s liveFreq *
          coeff s (fun l => liveFreq l + liveShift l))| ≤
      (∑ liveFreq : L → V,
        Probability.avg (fun s : HVertex S V => (coeff s liveFreq) ^ 2))
  calc
    |∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s * coeff s liveFreq *
          coeff s (fun l => liveFreq l + liveShift l))|
        = |Probability.avg (fun s : HVertex S V =>
            ∑ liveFreq : L → V,
              hCharacter B staticShift s * coeff s liveFreq *
                coeff s (fun l => liveFreq l + liveShift l))| := by
          rw [Probability.avg_sum_comm]
    _ ≤ Probability.avg (fun s : HVertex S V =>
          |∑ liveFreq : L → V,
            hCharacter B staticShift s * coeff s liveFreq *
              coeff s (fun l => liveFreq l + liveShift l)|) :=
          Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun s : HVertex S V =>
          ∑ liveFreq : L → V, (coeff s liveFreq) ^ 2) := by
          exact Probability.avg_le_avg hstatic
    _ = (∑ liveFreq : L → V,
          Probability.avg (fun s : HVertex S V => (coeff s liveFreq) ^ 2)) := by
          rw [Probability.avg_sum_comm]

/--
The weighted shifted autocorrelation of restricted coefficients is at most `E[G²]`: the bound
`sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_sum_avg_sq` combined with
Parseval on the full cube.
-/
theorem sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_avg_sq
    {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ)
    (staticShift : S → V) (liveShift : L → V) :
    (∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l))) ≤
      Probability.avg (fun z : HVertex (S ⊕ L) V => G z ^ 2) := by
  exact
    (sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_sum_avg_sq
      B G staticShift liveShift).trans_eq
      (sum_avg_fourierCoeff_restrict_fixedStatic_sum_sq_eq_avg_sq B hB G)

/--
The absolute value of the weighted shifted autocorrelation of restricted coefficients is at most
`E[G²]`.
-/
theorem abs_sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_avg_sq
    {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ)
    (staticShift : S → V) (liveShift : L → V) :
    |∑ liveFreq : L → V,
      Probability.avg (fun s : HVertex S V =>
        hCharacter B staticShift s *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq *
          fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y))
            (fun l => liveFreq l + liveShift l))| ≤
      Probability.avg (fun z : HVertex (S ⊕ L) V => G z ^ 2) :=
  (abs_sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_sum_avg_sq
    B G staticShift liveShift).trans_eq
    (sum_avg_fourierCoeff_restrict_fixedStatic_sum_sq_eq_avg_sq B hB G)

/--
Triangle-inequality bound for a restriction with fixed static coordinates:
`|ĝ_s(liveFreq)| ≤ ∑_{staticFreq} |Ĝ(staticFreq, liveFreq)|`, since each static character has
absolute value at most `1`. This is the form used after the triangle inequality in Section 7 of
TR18-006.
-/
theorem abs_fourierCoeff_restrict_fixedStatic_le {t m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (Fin (t + m)) V → ℝ) (s : HVertex (Fin t) V)
    (liveFreq : Fin m → V) :
    |fourierCoeff B (fun y : HVertex (Fin m) V => G (Fin.append s y)) liveFreq| ≤
      ∑ staticFreq : Fin t → V,
        |fourierCoeff B G (Fin.append staticFreq liveFreq)| := by
  classical
  rw [fourierCoeff_restrict_fixedStatic B hB G s liveFreq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro sf _
  rw [abs_mul]
  have hle : |hCharacter B sf s| ≤ 1 := by
    have hsq : hCharacter B sf s ^ 2 = 1 := hCharacter_sq B sf s
    nlinarith [sq_abs (hCharacter B sf s), abs_nonneg (hCharacter B sf s)]
  calc
    |fourierCoeff B G (Fin.append sf liveFreq)| * |hCharacter B sf s|
        ≤ |fourierCoeff B G (Fin.append sf liveFreq)| * 1 := by
          apply mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |fourierCoeff B G (Fin.append sf liveFreq)| := by rw [mul_one]

/--
The `Sum`-indexed form of `abs_fourierCoeff_restrict_fixedStatic_le`:
`|ĝ_s(liveFreq)| ≤ ∑_{staticFreq} |Ĝ(staticFreq, liveFreq)|`.
-/
theorem abs_fourierCoeff_restrict_fixedStatic_sum_le {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (S ⊕ L) V → ℝ) (s : HVertex S V) (liveFreq : L → V) :
    |fourierCoeff B (fun y : HVertex L V => G (Sum.elim s y)) liveFreq| ≤
      ∑ staticFreq : S → V,
        |fourierCoeff B G (Sum.elim staticFreq liveFreq)| := by
  classical
  rw [fourierCoeff_restrict_fixedStatic_sum B hB G s liveFreq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro sf _
  rw [abs_mul]
  have hle : |hCharacter B sf s| ≤ 1 := by
    have hsq : hCharacter B sf s ^ 2 = 1 := hCharacter_sq B sf s
    nlinarith [sq_abs (hCharacter B sf s), abs_nonneg (hCharacter B sf s)]
  calc
    |fourierCoeff B G (Sum.elim sf liveFreq)| * |hCharacter B sf s|
        ≤ |fourierCoeff B G (Sum.elim sf liveFreq)| * 1 := by
          apply mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |fourierCoeff B G (Sum.elim sf liveFreq)| := by rw [mul_one]

end Grassmann.Pseudorandom
