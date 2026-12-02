import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# A counting bound in place of a Chernoff bound

The proof of the list size bound for global functions (the second Lemma "List size bound" of
§3.4 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games
Conjecture?*) replaces the table off a set of subspaces by a random one, and appeals to a
Chernoff bound and a union bound over all global linear functions.
`exists_offListRandomization_of_dense` (in `UniqueGames.DKKMS.ListDecoding.AgreementList`) needs
the following counting version: among all tables on a set `S` with values in an alphabet `A`,
few agree with a given target on many points, and few enough that a union bound over `2^n`
targets still leaves one table beating all of them (`exists_forall_agree_lt`).

The proof uses finite counting rather than a concentration theorem.  In the application, the
number of local spaces is large enough relative to the number of target functions that the
following bound suffices:

    #{f : S → A | f agrees with t on ≥ k points}  ≤  C(|S|, k) · |A|^{|S| - k},

because such an `f` is determined by *some* `k`-set on which it agrees with `t` together with its
values off that set.  The application can use the estimate `C(|S|,k) ≤ 2^{|S|}` without a
sharper factorial bound.

Nothing here is specific to DKKMS.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- The tables agreeing with `t` everywhere on `T`. -/
def agreeOnSet (t : S → A) (T : Finset S) : Finset (S → A) :=
  Finset.univ.filter fun f => ∀ x ∈ T, f x = t x

/-- Restricting to the complement of `T` identifies the tables that agree with `t` on `T` with
all functions off `T`. -/
def agreeOnSetEquiv (t : S → A) (T : Finset S) :
    {f : S → A // ∀ x ∈ T, f x = t x} ≃ ((Tᶜ : Finset S) → A) where
  toFun f x := f.1 x.1
  invFun b := ⟨fun x => if hx : x ∈ T then t x else b ⟨x, Finset.mem_compl.2 hx⟩, by
    intro x hx
    show (if h : x ∈ T then t x else _) = t x
    rw [dite_eq_left hx]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    show (if hx : x ∈ T then t x else (f.1 x)) = f.1 x
    by_cases hx : x ∈ T
    · rw [dite_eq_left hx, f.2 x hx]
    · rw [dite_eq_right hx]
  right_inv b := by
    funext x
    show (if hx : x.1 ∈ T then t x.1 else b ⟨x.1, _⟩) = b x
    rw [dite_eq_right (Finset.mem_compl.1 x.2)]

open Classical in
/-- **Fixing the values on `T` leaves `|A|^{|S| - |T|}` tables.** -/
theorem card_agreeOnSet (t : S → A) (T : Finset S) :
    (agreeOnSet t T).card = Fintype.card A ^ (Fintype.card S - T.card) := by
  classical
  rw [agreeOnSet, ← Fintype.card_subtype, Fintype.card_congr (agreeOnSetEquiv t T),
    Fintype.card_fun, Fintype.card_coe, Finset.card_compl]

open Classical in
/-- **The tail bound.**  A table agreeing with `t` on at least `k` points agrees with it on
*some* `k`-set, so the count is at most `C(|S|,k)` times the number of ways to fill in the rest. -/
theorem card_agree_ge_le (t : S → A) (k : ℕ) :
    (Finset.univ.filter fun f : S → A =>
        k ≤ (Finset.univ.filter fun x => f x = t x).card).card
      ≤ (Fintype.card S).choose k * Fintype.card A ^ (Fintype.card S - k) := by
  classical
  have hsub : (Finset.univ.filter fun f : S → A =>
      k ≤ (Finset.univ.filter fun x => f x = t x).card)
      ⊆ (Finset.univ.powersetCard k).biUnion (agreeOnSet t) := by
    intro f hf
    obtain ⟨-, hk⟩ := Finset.mem_filter.1 hf
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk
    refine Finset.mem_biUnion.2 ⟨T, ?_, ?_⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hTsub hx)).2
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  have hterm : ∀ T ∈ Finset.univ.powersetCard k (α := S),
      (agreeOnSet t T).card = Fintype.card A ^ (Fintype.card S - k) := by
    intro T hT
    rw [card_agreeOnSet, (Finset.mem_powersetCard.1 hT).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ]
  simp

open Classical in
/-- The same with `C(|S|,k)` weakened to `2^{|S|}`.  The parameters in the application leave
enough room for this, and it avoids needing `k! ≥ (k/e)^k`. -/
theorem card_agree_ge_le' (t : S → A) (k : ℕ) :
    (Finset.univ.filter fun f : S → A =>
        k ≤ (Finset.univ.filter fun x => f x = t x).card).card
      ≤ 2 ^ Fintype.card S * Fintype.card A ^ (Fintype.card S - k) :=
  le_trans (card_agree_ge_le t k)
    (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

/-! ## The union bound

If the targets are few enough relative to the tail bound, some table beats all of them at once.
This is the probabilistic method with the probability replaced by a count: the "random" table is
an element of a nonempty complement.
-/

open Classical in
/-- **Some table agrees with every target on fewer than `k` points**, provided the number of
targets times the tail bound is smaller than the number of tables. -/
theorem exists_forall_agree_lt {T : Type*} [Fintype T] (tgt : T → S → A) (k : ℕ)
    (h : Fintype.card T * (2 ^ Fintype.card S * Fintype.card A ^ (Fintype.card S - k))
      < Fintype.card A ^ Fintype.card S) :
    ∃ f : S → A, ∀ τ : T, (Finset.univ.filter fun x => f x = tgt τ x).card < k := by
  classical
  -- the tables that fail for *some* target
  set bad : Finset (S → A) := Finset.univ.filter fun f =>
    ∃ τ : T, k ≤ (Finset.univ.filter fun x => f x = tgt τ x).card with hbad
  have hcover : bad ⊆ Finset.univ.biUnion fun τ : T =>
      Finset.univ.filter fun f : S → A =>
        k ≤ (Finset.univ.filter fun x => f x = tgt τ x).card := by
    intro f hf
    obtain ⟨-, τ, hτ⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩⟩
  have h1 : bad.card
      ≤ Fintype.card T * (2 ^ Fintype.card S * Fintype.card A ^ (Fintype.card S - k)) := by
    refine le_trans (Finset.card_le_card hcover) (le_trans Finset.card_biUnion_le ?_)
    calc ∑ τ : T, (Finset.univ.filter fun f : S → A =>
            k ≤ (Finset.univ.filter fun x => f x = tgt τ x).card).card
        ≤ ∑ _τ : T, 2 ^ Fintype.card S * Fintype.card A ^ (Fintype.card S - k) :=
          Finset.sum_le_sum fun τ _ => card_agree_ge_le' (tgt τ) k
      _ = Fintype.card T * (2 ^ Fintype.card S
            * Fintype.card A ^ (Fintype.card S - k)) := by
          rw [Finset.sum_const, Finset.card_univ]
          simp
  have h2 : Fintype.card (S → A) = Fintype.card A ^ Fintype.card S := Fintype.card_fun
  have hcard : bad.card < Fintype.card (S → A) := by omega
  -- so the complement is nonempty
  have hex : ∃ f : S → A, f ∉ bad := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (S → A)) ⊆ bad := fun x _ => hcon x
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, fun τ => ?_⟩
  by_contra hcon
  exact hf (Finset.mem_filter.2 ⟨Finset.mem_univ _, τ, not_lt.1 hcon⟩)

/-! ## The arithmetic the union bound needs

Everything is a power of two, so the hypothesis of `exists_forall_agree_lt` reduces to a single
comparison of exponents (`union_bound_arith`).  It is stated separately because the `ℕ`
subtraction `ell*(M-k)` has to be turned into `ell*M - ell*k`, which is valid because `k ≤ M`.
-/

theorem union_bound_arith {n M k ell : ℕ} (hkM : k ≤ M) (h : n + M < ell * k) :
    2 ^ n * (2 ^ M * (2 ^ ell) ^ (M - k)) < (2 ^ ell) ^ M := by
  have hmul : ell * k ≤ ell * M := Nat.mul_le_mul_left _ hkM
  have hpow : ((2 : ℕ) ^ ell) ^ (M - k) = 2 ^ (ell * M - ell * k) := by
    rw [← pow_mul, Nat.mul_sub]
  have hcollect : (2 : ℕ) ^ n * (2 ^ M * (2 ^ ell) ^ (M - k))
      = 2 ^ (n + M + (ell * M - ell * k)) := by
    rw [hpow, ← pow_add, ← pow_add, Nat.add_assoc]
  rw [hcollect, ← pow_mul]
  refine Nat.pow_lt_pow_right (a := 2) (by omega) ?_
  omega

end UniqueGames.DKKMS
