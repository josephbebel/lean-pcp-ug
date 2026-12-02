import Probability.Events.Basic

/-!
# Balanced seed maps and shared randomness

A verifier of Section 5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*, uses several random sources: two seeds of sub-verifiers and
two sampled field points.  Taking the *product* of the sample spaces multiplies their sizes, so the
randomness complexity of the combined verifier would be the **sum** of the randomness complexities
of the parts.  The paper instead derives all sources from one common random string.

The soundness argument for the combined verifier is a *case split*: for a fixed statement, input
and proof, one of four bad events is used, and each of those events depends on only one of the
four derived sources.  No independence between the sources is needed, only that each derived
source is uniformly distributed.  That is the statement that the deriving map is **balanced**:
every fibre has the same cardinality.

This file defines balanced maps (`PCP.BGHSV05.IsBalanced`), proves that they preserve uniform
probabilities exactly (`PCP.BGHSV05.eventProb_comp_of_isBalanced`), and shows that every finite type
of cardinality `2 ^ a` is a balanced image of the seed space `Fin (2 ^ m)` for `a ≤ m`
(`exists_isBalanced_of_card_pow_two`).
-/

namespace PCP.BGHSV05
open Probability

noncomputable section

open scoped BigOperators

/-- A map between finite types is **balanced** when all of its fibres have the
same cardinality.  For a nonempty finite source this is equivalent to the pushforward of the
uniform distribution being uniform (`eventProb_comp_of_isBalanced`, `isBalanced_of_eventProb`). -/
def IsBalanced {R A : Type*} (p : R → A) : Prop :=
  ∀ a b : A, Nat.card {r : R // p r = a} = Nat.card {r : R // p r = b}

/-- The uniform probability of landing in a fixed fibre. -/
theorem eventProb_preimage_eq {R A : Type*} [Fintype R] (p : R → A) (a : A) :
    eventProb (fun r : R => p r = a) =
      (Nat.card {r : R // p r = a} : ℝ) / (Fintype.card R : ℝ) := by
  classical
  have hcard :
      (Nat.card {r : R // p r = a} : ℕ) =
        (Finset.univ.filter fun r : R => p r = a).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  unfold eventProb Probability.avg
  rw [hcard]
  congr 1
  simp [Finset.sum_boole]

/-- The total mass of the fibres is the cardinality of the source. -/
theorem sum_nat_card_fiber {R A : Type*} [Fintype R] [Fintype A] (p : R → A) :
    ∑ a : A, Nat.card {r : R // p r = a} = Fintype.card R := by
  classical
  calc
    ∑ a : A, Nat.card {r : R // p r = a}
        = ∑ a : A, ∑ _r : {r : R // p r = a}, (1 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [Nat.card_eq_fintype_card]
          simp
    _ = ∑ _r : R, (1 : ℕ) := Fintype.sum_fiberwise (M := ℕ) p (fun _ => 1)
    _ = Fintype.card R := by simp

/-- A balanced map carries the uniform distribution to the uniform distribution, so every
event on the target has the same probability as its preimage.  This is what allows independent
random sources to be replaced by sources derived from a single shared seed. -/
theorem eventProb_comp_of_isBalanced {R A : Type*} [Fintype R] [Fintype A]
    [Nonempty R] {p : R → A} (hp : IsBalanced p) (E : A → Prop) :
    eventProb (fun r : R => E (p r)) = eventProb E := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty R›
  set c : ℕ := Nat.card {r : R // p r = p r₀} with hc
  have hfib : ∀ a : A, Nat.card {r : R // p r = a} = c := fun a => hp a (p r₀)
  have hsum :
      ∀ F : A → ℝ, (∑ r : R, F (p r)) = (c : ℝ) * ∑ a : A, F a := by
    intro F
    have h := Fintype.sum_fiberwise (M := ℝ) p (fun r => F (p r))
    calc
      (∑ r : R, F (p r)) = ∑ a : A, ∑ r : {r : R // p r = a}, F (p r.1) := h.symm
      _ = ∑ a : A, (c : ℝ) * F a := by
          refine Finset.sum_congr rfl ?_
          intro a _
          have hconst : ∀ r : {r : R // p r = a}, F (p r.1) = F a := by
            intro r
            rw [r.2]
          rw [Finset.sum_congr rfl (fun r _ => hconst r)]
          have hcardfib : Fintype.card {r : R // p r = a} = c := by
            rw [← Nat.card_eq_fintype_card]
            exact hfib a
          simp [Finset.sum_const, nsmul_eq_mul, hcardfib]
      _ = (c : ℝ) * ∑ a : A, F a := by rw [Finset.mul_sum]
  have hcardRnat : c * Fintype.card A = Fintype.card R := by
    have h := sum_nat_card_fiber p
    rw [Finset.sum_congr rfl (fun a _ => hfib a)] at h
    simpa [Finset.sum_const, mul_comm] using h
  have hcardR : (Fintype.card R : ℝ) = (c : ℝ) * (Fintype.card A : ℝ) := by
    exact_mod_cast hcardRnat.symm
  have hRpos : 0 < Fintype.card R := Fintype.card_pos
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · rw [hc0, zero_mul] at hcardRnat
      omega
    · exact hc0
  have hcne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold eventProb Probability.avg
  rw [hsum (fun a => if E a then (1 : ℝ) else 0), hcardR]
  rw [mul_div_mul_left _ _ hcne]

/-- Conversely, a map preserving all uniform probabilities is balanced.  It is used to prove
`IsBalanced.comp`. -/
theorem isBalanced_of_eventProb {R A : Type*} [Fintype R] [Fintype A]
    [Nonempty R] {p : R → A}
    (h : ∀ E : A → Prop, eventProb (fun r : R => E (p r)) = eventProb E) :
    IsBalanced p := by
  classical
  have : Nonempty A := ⟨p (Classical.arbitrary R)⟩
  intro a b
  have hprob : ∀ x : A,
      (Nat.card {r : R // p r = x} : ℝ) / (Fintype.card R : ℝ) =
        (1 : ℝ) / (Fintype.card A : ℝ) := by
    intro x
    have hx := h (fun z : A => z = x)
    rw [eventProb_preimage_eq p x] at hx
    rw [hx]
    have hone : eventProb (fun z : A => z = x) =
        (Nat.card {z : A // z = x} : ℝ) / (Fintype.card A : ℝ) :=
      eventProb_preimage_eq (id : A → A) x
    rw [hone]
    congr 1
    have he : {z : A // z = x} ≃ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨x, rfl⟩
        left_inv := by
          rintro ⟨z, rfl⟩
          rfl
        right_inv := by
          rintro ⟨⟩
          rfl }
    rw [Nat.card_congr he]
    simp
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := R)
  have hRne : (Fintype.card R : ℝ) ≠ 0 := ne_of_gt hRpos
  have hd : (Nat.card {r : R // p r = a} : ℝ) / (Fintype.card R : ℝ) =
      (Nat.card {r : R // p r = b} : ℝ) / (Fintype.card R : ℝ) :=
    (hprob a).trans (hprob b).symm
  have hab : (Nat.card {r : R // p r = a} : ℝ) = (Nat.card {r : R // p r = b} : ℝ) := by
    field_simp at hd
    exact hd
  exact_mod_cast hab

/-- Balanced maps compose. -/
theorem IsBalanced.comp {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    [Nonempty R] {p : R → A} {q : A → B}
    (hq : IsBalanced q) (hp : IsBalanced p) :
    IsBalanced (fun r : R => q (p r)) := by
  have : Nonempty A := ⟨p (Classical.arbitrary R)⟩
  refine isBalanced_of_eventProb ?_
  intro E
  calc
    eventProb (fun r : R => E (q (p r)))
        = eventProb (fun a : A => E (q a)) :=
          eventProb_comp_of_isBalanced hp (fun a : A => E (q a))
    _ = eventProb E := eventProb_comp_of_isBalanced hq E

/-- A bijection is balanced. -/
theorem isBalanced_of_bijective {R A : Type*} {p : R → A}
    (hp : Function.Bijective p) : IsBalanced p := by
  intro a b
  have h : ∀ x : A, Nat.card {r : R // p r = x} = 1 := by
    intro x
    obtain ⟨r, hr⟩ := hp.surjective x
    have he : {r : R // p r = x} ≃ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨r, hr⟩
        left_inv := by
          rintro ⟨s, hs⟩
          have hsr : s = r := hp.injective (by rw [hs, hr])
          subst hsr
          rfl
        right_inv := by
          rintro ⟨⟩
          rfl }
    rw [Nat.card_congr he]
    simp
  rw [h a, h b]

theorem isBalanced_equiv {R A : Type*} (e : R ≃ A) : IsBalanced e :=
  isBalanced_of_bijective e.bijective

/-- The first projection of a product is balanced. -/
theorem isBalanced_fst {A B : Type*} : IsBalanced (Prod.fst : A × B → A) := by
  intro a b
  have h : ∀ x : A, Nat.card {r : A × B // r.1 = x} = Nat.card B := by
    intro x
    refine Nat.card_congr ?_
    exact
      { toFun := fun r => r.1.2
        invFun := fun y => ⟨(x, y), rfl⟩
        left_inv := by
          rintro ⟨⟨u, y⟩, rfl⟩
          rfl
        right_inv := by
          intro y
          rfl }
  rw [h a, h b]

/-- The second projection of a product is balanced. -/
theorem isBalanced_snd {A B : Type*} : IsBalanced (Prod.snd : A × B → B) := by
  intro a b
  have h : ∀ x : B, Nat.card {r : A × B // r.2 = x} = Nat.card A := by
    intro x
    refine Nat.card_congr ?_
    exact
      { toFun := fun r => r.1.1
        invFun := fun y => ⟨(y, x), rfl⟩
        left_inv := by
          rintro ⟨⟨y, u⟩, rfl⟩
          rfl
        right_inv := by
          intro y
          rfl }
  rw [h a, h b]

/-- A product of balanced maps is balanced. -/
theorem isBalanced_prodMap {A A' B B' : Type*} {f : A → A'} {g : B → B'}
    (hf : IsBalanced f) (hg : IsBalanced g) :
    IsBalanced (fun p : A × B => (f p.1, g p.2)) := by
  have hfib : ∀ z : A' × B',
      Nat.card {p : A × B // (f p.1, g p.2) = z} =
        Nat.card {a : A // f a = z.1} * Nat.card {b : B // g b = z.2} := by
    intro z
    rw [← Nat.card_prod]
    refine Nat.card_congr ?_
    exact
      { toFun := fun p =>
          (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
        invFun := fun p =>
          ⟨(p.1.1, p.2.1), by
            have h1 := p.1.2
            have h2 := p.2.2
            simp [h1, h2]⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, h⟩
          rfl
        right_inv := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          rfl }
  intro x y
  rw [hfib x, hfib y, hf x.1 y.1, hg x.2 y.2]

/-! ## Realising a source as a balanced image of the canonical seed -/

/-- Splitting the canonical seed of `m` bits into its first `a` bits and the
remaining `m - a` bits. -/
def seedSplit (a m : ℕ) (h : a ≤ m) : Fin (2 ^ m) ≃ Fin (2 ^ a) × Fin (2 ^ (m - a)) := by
  refine (finCongr ?_).trans finProdFinEquiv.symm
  rw [← pow_add]
  congr 1
  omega

/-- Any finite type whose cardinality is `2 ^ a` is a balanced image of the
seed space `Fin (2 ^ m)` whenever `a ≤ m`.  The verifiers of Section 5 use it to derive each of
their random sources from one shared seed. -/
theorem exists_isBalanced_of_card_pow_two {A : Type*} [Fintype A] {a m : ℕ}
    (hA : Fintype.card A = 2 ^ a) (h : a ≤ m) :
    ∃ p : Fin (2 ^ m) → A, IsBalanced p := by
  classical
  have he : Fin (2 ^ a) ≃ A := by
    refine (Fintype.equivFinOfCardEq ?_).symm
    exact hA
  refine ⟨fun s => he ((seedSplit a m h) s).1, ?_⟩
  have h1 : IsBalanced (fun s : Fin (2 ^ m) => ((seedSplit a m h) s).1) :=
    (isBalanced_fst).comp (isBalanced_equiv (seedSplit a m h))
  exact (isBalanced_equiv he).comp h1

end

end PCP.BGHSV05
