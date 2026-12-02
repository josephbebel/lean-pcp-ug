import UniqueGames.RichGames.Transport
import UniqueGames.LongCode.Basic

/-!
# Counting points of `[m]^N` by symbol multiplicities

Reference: Braverman–Khot–Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141, Appendix A.

This file is the combinatorial substrate of TR19-141 Lemma 4.2 (`pullbackDist_le_uniform` in
`UniqueGames.RichGames.Analytic`).  It contains no analysis: only the multiplicity vector of a
point of `[m]^N`, the set of points with a prescribed multiplicity vector, and the multinomial
count of that set, together with the binomial count of the points with one prescribed
multiplicity.

| Content | Lean |
|---|---|
| the multiplicity `#\{i : z_i = s\}` | `symbolCount` |
| `∑_s #\{i : z_i = s\} = N` | `sum_symbolCount` |
| `#\{z : #\{i : z_i = s\} = k\} = (N choose k) (m-1)^{N-k}` | `card_symbolCountFiber` |
| the "colour class" `\{z : ∀ s, #\{i : z_i = s\} = A_s\}` | `symbolClass` |
| **the multinomial count** `|symbolClass A| · ∏_s A_s! = N!` | `card_symbolClass_mul_prod_factorial` |

The last identity is the standard multinomial count; mathlib's `Nat.multinomial`
is a *definition by division*, so what is proved here is the product form, which is the one the
Stirling estimate of Appendix A needs.
-/

namespace UniqueGames.RichGames

open Finset
open scoped Nat
open scoped BigOperators

noncomputable section

variable {m N : ℕ} [NeZero m]

/-- The multiplicity of the symbol `s` among the coordinates of `z ∈ [m]^N`. -/
def symbolCount (z : LongCodePoint m N) (s : ZMod m) : ℕ :=
  (univ.filter fun i : Fin N => z i = s).card

theorem symbolCount_eq_sum (z : LongCodePoint m N) (s : ZMod m) :
    symbolCount z s = ∑ i : Fin N, if z i = s then 1 else 0 := by
  classical
  rw [symbolCount, Finset.card_filter]

/-- Every coordinate carries exactly one symbol: the multiplicities sum to `N`. -/
theorem sum_symbolCount (z : LongCodePoint m N) : ∑ s : ZMod m, symbolCount z s = N := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (f := z) (s := (univ : Finset (Fin N)))
    (t := (univ : Finset (ZMod m))) (fun i _ => mem_univ _)
  simpa [symbolCount, Finset.card_univ] using this.symm

/-- Adding one coordinate in front adds one to the multiplicity of its symbol. -/
theorem symbolCount_cons (s : ZMod m) (w : LongCodePoint m N) (t : ZMod m) :
    symbolCount (Fin.cons s w : LongCodePoint m (N + 1)) t
      = (if s = t then 1 else 0) + symbolCount w t := by
  classical
  rw [symbolCount_eq_sum, symbolCount_eq_sum, Fin.sum_univ_succ]
  simp

/-! ### One-symbol multiplicity fibres -/

/-- The points of `[m]^N` in which the symbol `s` occurs exactly `k` times.  Its size is the
binomial count `card_symbolCountFiber`, used by the local anti-concentration estimate of
TR19-141 §4.5. -/
def symbolCountFiber (m N : ℕ) [NeZero m] (s : ZMod m) (k : ℕ) :
    Finset (LongCodePoint m N) :=
  univ.filter fun z => symbolCount z s = k

@[simp]
theorem mem_symbolCountFiber {m N : ℕ} [NeZero m] {s : ZMod m} {k : ℕ}
    {z : LongCodePoint m N} :
    z ∈ symbolCountFiber m N s k ↔ symbolCount z s = k := by
  simp [symbolCountFiber]

theorem card_symbolCountFiber_cons (m N : ℕ) [NeZero m] (s t : ZMod m) (k : ℕ) :
    ((symbolCountFiber m (N + 1) s k).filter fun z => z 0 = t).card =
      if t = s then
        if k = 0 then 0 else (symbolCountFiber m N s (k - 1)).card
      else (symbolCountFiber m N s k).card := by
  classical
  by_cases hts : t = s
  · subst t
    by_cases hk : k = 0
    · subst k
      have hempty : ((symbolCountFiber m (N + 1) s 0).filter fun z => z 0 = s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_filter, mem_symbolCountFiber] at hz
        have hpos : 0 < symbolCount z s := by
          apply Finset.card_pos.mpr
          exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩⟩
        omega
      rw [hempty, Finset.card_empty]
      simp
    · rw [ite_eq_left rfl, ite_eq_right hk]
      refine Finset.card_bij' (fun z _ => Fin.tail z)
        (fun w _ => (Fin.cons s w : LongCodePoint m (N + 1))) ?_ ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter, mem_symbolCountFiber] at hz
        rw [mem_symbolCountFiber]
        have hcons : (Fin.cons s (Fin.tail z) : LongCodePoint m (N + 1)) = z := by
          rw [← hz.2]
          exact Fin.cons_self_tail z
        have hct : symbolCount z s = 1 + symbolCount (Fin.tail z) s := by
          have h := symbolCount_cons s (Fin.tail z) s
          rw [hcons] at h
          simpa using h
        rw [hct] at hz
        omega
      · intro w hw
        rw [Finset.mem_filter, mem_symbolCountFiber]
        rw [symbolCount_cons, ite_eq_left rfl]
        have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        rw [mem_symbolCountFiber] at hw
        rw [hw]
        simpa [Nat.add_comm] using (Nat.sub_add_cancel hkpos)
      · intro z hz
        rw [Finset.mem_filter] at hz
        rw [← hz.2]
        exact Fin.cons_self_tail z
      · intro w _
        funext i
        simp [Fin.tail]
  · rw [ite_eq_right hts]
    refine Finset.card_bij' (fun z _ => Fin.tail z)
      (fun w _ => (Fin.cons t w : LongCodePoint m (N + 1))) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter, mem_symbolCountFiber] at hz
      rw [mem_symbolCountFiber]
      have hcons : (Fin.cons t (Fin.tail z) : LongCodePoint m (N + 1)) = z := by
        rw [← hz.2]
        exact Fin.cons_self_tail z
      have hct : symbolCount z s = symbolCount (Fin.tail z) s := by
        have h := symbolCount_cons t (Fin.tail z) s
        rw [hcons] at h
        simpa [hts] using h
      rw [hct] at hz
      exact hz.1
    · intro w hw
      rw [Finset.mem_filter, mem_symbolCountFiber]
      rw [symbolCount_cons, ite_eq_right hts]
      rw [mem_symbolCountFiber] at hw
      rw [hw]
      simp
    · intro z hz
      rw [Finset.mem_filter] at hz
      rw [← hz.2]
      exact Fin.cons_self_tail z
    · intro w _
      funext i
      simp [Fin.tail]

/-- The one-symbol multiplicity fibre has `(N choose k) (m - 1)^(N - k)` points: choose the
coordinates carrying `s`, then fill the others with any of the other `m - 1` symbols. -/
theorem card_symbolCountFiber (m N : ℕ) [NeZero m] (s : ZMod m) (k : ℕ) :
    (symbolCountFiber m N s k).card = N.choose k * (m - 1) ^ (N - k) := by
  classical
  induction N generalizing k with
  | zero =>
      by_cases hk : k = 0
      · subst k
        rw [symbolCountFiber, Finset.card_filter]
        simp [symbolCount]
      · rw [symbolCountFiber, Finset.card_filter]
        have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hk0 : 0 ≠ k := by omega
        simp [symbolCount, hk0, Nat.choose_eq_zero_of_lt hkpos]
  | succ N ih =>
      have hsplit : (symbolCountFiber m (N + 1) s k).card =
          ∑ t : ZMod m,
            ((symbolCountFiber m (N + 1) s k).filter fun z => z 0 = t).card :=
        Finset.card_eq_sum_card_fiberwise (fun z _ => Finset.mem_univ (z 0))
      rw [hsplit]
      rw [Finset.sum_congr rfl fun t _ => card_symbolCountFiber_cons m N s t k]
      by_cases hk : k = 0
      · subst k
        simp only [ite_eq_left, Nat.choose_zero_right, Nat.zero_sub]
        have hsum : (∑ t : ZMod m, if t = s then 0 else
            (symbolCountFiber m N s 0).card) =
            (m - 1) * (symbolCountFiber m N s 0).card := by
          let f : ZMod m → ℕ := fun t => if t = s then 0 else
            (symbolCountFiber m N s 0).card
          have hsplit := Finset.add_sum_erase (univ : Finset (ZMod m)) f
            (Finset.mem_univ s)
          have hrest : ∑ t ∈ (univ : Finset (ZMod m)).erase s, f t =
              (m - 1) * (symbolCountFiber m N s 0).card := by
            calc
              (∑ t ∈ (univ : Finset (ZMod m)).erase s, f t) =
                  ∑ t ∈ (univ : Finset (ZMod m)).erase s,
                    (symbolCountFiber m N s 0).card := by
                apply Finset.sum_congr rfl
                intro t ht
                simp [f, Finset.ne_of_mem_erase ht]
              _ = (m - 1) * (symbolCountFiber m N s 0).card := by
                simp [Finset.card_erase_of_mem, ZMod.card]
          calc
            (∑ t : ZMod m, if t = s then 0 else
                (symbolCountFiber m N s 0).card) =
                f s + ∑ t ∈ (univ : Finset (ZMod m)).erase s, f t := hsplit.symm
            _ = _ := by rw [hrest]; simp [f]
        rw [hsum, ih 0]
        simp [Nat.choose_zero_right]
        ring
      · by_cases hkn : k = N + 1
        · subst k
          have hN1 : N + 1 ≠ 0 := by omega
          simp only [ite_eq_right hN1, Nat.add_sub_cancel]
          have hsum : (∑ t : ZMod m, if t = s then
              (symbolCountFiber m N s N).card else
                (symbolCountFiber m N s (N + 1)).card) =
              (symbolCountFiber m N s N).card +
                (m - 1) * (symbolCountFiber m N s (N + 1)).card := by
            let f : ZMod m → ℕ := fun t => if t = s then
              (symbolCountFiber m N s N).card else
                (symbolCountFiber m N s (N + 1)).card
            have hsplit := Finset.add_sum_erase (univ : Finset (ZMod m)) f
              (Finset.mem_univ s)
            have hrest : ∑ t ∈ (univ : Finset (ZMod m)).erase s, f t =
                (m - 1) * (symbolCountFiber m N s (N + 1)).card := by
              calc
                (∑ t ∈ (univ : Finset (ZMod m)).erase s, f t) =
                    ∑ t ∈ (univ : Finset (ZMod m)).erase s,
                      (symbolCountFiber m N s (N + 1)).card := by
                  apply Finset.sum_congr rfl
                  intro t ht
                  simp [f, Finset.ne_of_mem_erase ht]
                _ = (m - 1) * (symbolCountFiber m N s (N + 1)).card := by
                  simp [Finset.card_erase_of_mem, ZMod.card]
            calc
              (∑ t : ZMod m, if t = s then
                  (symbolCountFiber m N s N).card else
                    (symbolCountFiber m N s (N + 1)).card) =
                  f s + ∑ t ∈ (univ : Finset (ZMod m)).erase s, f t := hsplit.symm
              _ = _ := by rw [hrest]; simp [f]
          rw [hsum, ih N, ih (N + 1)]
          simp [Nat.choose_self, Nat.choose_succ_self]
        · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
          by_cases hkle : k ≤ N
          · simp only [ite_eq_right hk]
            have hsum : ∑ t : ZMod m, (if t = s then
                (symbolCountFiber m N s (k - 1)).card else
                  (symbolCountFiber m N s k).card) =
                (symbolCountFiber m N s (k - 1)).card +
                  (m - 1) * (symbolCountFiber m N s k).card := by
              let f : ZMod m → ℕ := fun t => if t = s then
                (symbolCountFiber m N s (k - 1)).card else
                  (symbolCountFiber m N s k).card
              have hsplit := Finset.add_sum_erase (univ : Finset (ZMod m)) f
                (Finset.mem_univ s)
              have hrest : ∑ t ∈ (univ : Finset (ZMod m)).erase s, f t =
                  (m - 1) * (symbolCountFiber m N s k).card := by
                calc
                  (∑ t ∈ (univ : Finset (ZMod m)).erase s, f t) =
                      ∑ t ∈ (univ : Finset (ZMod m)).erase s,
                        (symbolCountFiber m N s k).card := by
                    apply Finset.sum_congr rfl
                    intro t ht
                    simp [f, Finset.ne_of_mem_erase ht]
                  _ = (m - 1) * (symbolCountFiber m N s k).card := by
                    simp [Finset.card_erase_of_mem, ZMod.card]
              calc
                (∑ t : ZMod m, if t = s then
                    (symbolCountFiber m N s (k - 1)).card else
                      (symbolCountFiber m N s k).card) =
                    f s + ∑ t ∈ (univ : Finset (ZMod m)).erase s, f t := hsplit.symm
                _ = _ := by rw [hrest]; simp [f]
            rw [hsum, ih (k - 1), ih k]
            have hkrec : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
            have hchoose : (N + 1).choose k = N.choose (k - 1) + N.choose k := by
              simpa [Nat.succ_eq_add_one, hkrec] using Nat.choose_succ_succ N (k - 1)
            rw [hchoose]
            have hsub : N + 1 - k = N - (k - 1) := by omega
            rw [hsub]
            have hpow : N - (k - 1) = (N - k) + 1 := by omega
            rw [hpow, pow_succ]
            ring
          · have hkgt : N + 1 < k := by omega
            simp only [ite_eq_right hk]
            have hkminus : N < k - 1 := by omega
            have hksub : N < k := by omega
            rw [ih (k - 1), ih k]
            simp [Nat.choose_eq_zero_of_lt hkminus, Nat.choose_eq_zero_of_lt hksub,
              Nat.choose_eq_zero_of_lt hkgt]

/-- **Two points with the same multiplicities differ by a permutation of the coordinates.**

This is the symmetry that makes every point of a colour class equally likely under the pull-back
distribution (TR19-141 Lemma 4.2 uses it implicitly, when it says the probability depends
only on the sizes `a_s`). -/
theorem exists_perm_comp_of_symbolCount_eq {z z' : LongCodePoint m N}
    (h : ∀ s, symbolCount z s = symbolCount z' s) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, z' (σ i) = z i := by
  classical
  have hcard : ∀ s : ZMod m,
      Fintype.card {i : Fin N // z i = s} = Fintype.card {i : Fin N // z' i = s} := by
    intro s
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h s
  exact ⟨Equiv.ofFiberEquiv fun s => Fintype.equivOfCardEq (hcard s),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

/-! ## The colour classes and their multinomial count -/

/-- **The colour class**: the points of `[m]^N` whose symbol `s` occurs exactly `A s` times. -/
def symbolClass (m N : ℕ) [NeZero m] (A : ZMod m → ℕ) : Finset (LongCodePoint m N) :=
  univ.filter fun z => ∀ s, symbolCount z s = A s

@[simp]
theorem mem_symbolClass {A : ZMod m → ℕ} {z : LongCodePoint m N} :
    z ∈ symbolClass m N A ↔ ∀ s, symbolCount z s = A s := by
  simp [symbolClass]

/-- A colour class is empty unless its multiplicities sum to `N`. -/
theorem symbolClass_eq_empty (A : ZMod m → ℕ) (hA : ∑ s : ZMod m, A s ≠ N) :
    symbolClass m N A = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_symbolClass] at hz
  exact hA (by rw [← sum_symbolCount z]; exact Finset.sum_congr rfl fun s _ => (hz s).symm)

/-- Splitting a colour class of `[m]^{N+1}` along the first coordinate. -/
theorem card_filter_symbolClass_succ (A : ZMod m → ℕ) (s : ZMod m) (hs : A s ≠ 0) :
    ((symbolClass m (N + 1) A).filter fun z => z 0 = s).card
      = (symbolClass m N (Function.update A s (A s - 1))).card := by
  classical
  refine Finset.card_bij' (fun z _ => Fin.tail z) (fun w _ => Fin.cons s w) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, mem_symbolClass] at hz
    obtain ⟨hzA, hz0⟩ := hz
    rw [mem_symbolClass]
    intro t
    have hcons : (Fin.cons s (Fin.tail z) : LongCodePoint m (N + 1)) = z := by
      rw [← hz0]; exact Fin.cons_self_tail z
    have hct : symbolCount z t = (if s = t then 1 else 0) + symbolCount (Fin.tail z) t := by
      rw [← hcons, symbolCount_cons]
      simp [hcons]
    have hA1 : 1 ≤ A s := Nat.one_le_iff_ne_zero.2 hs
    rcases eq_or_ne t s with rfl | hts
    · rw [Function.update_self]
      have h2 := hzA t
      rw [hct, ite_eq_left rfl] at h2
      omega
    · rw [Function.update_of_ne hts]
      have h2 := hzA t
      rw [hct, ite_eq_right (Ne.symm hts)] at h2
      omega
  · intro w hw
    rw [mem_symbolClass] at hw
    rw [Finset.mem_filter, mem_symbolClass]
    have hA1 : 1 ≤ A s := Nat.one_le_iff_ne_zero.2 hs
    refine ⟨fun t => ?_, by simp⟩
    rw [symbolCount_cons, hw t]
    rcases eq_or_ne t s with rfl | hts
    · rw [Function.update_self, ite_eq_left rfl]; omega
    · rw [Function.update_of_ne hts, ite_eq_right (Ne.symm hts)]; omega
  · intro z hz
    rw [Finset.mem_filter] at hz
    rw [← hz.2]
    exact Fin.cons_self_tail z
  · intro w _
    funext i
    simp [Fin.tail]

/-- **The multinomial count.**  `|\{z ∈ [m]^N : ∀ s, #\{i : z_i = s\} = A_s\}| · ∏_s A_s! = N!`.

Stated multiplicatively, so that no division on `ℕ` occurs. -/
theorem card_symbolClass_mul_prod_factorial (N : ℕ) (A : ZMod m → ℕ)
    (hA : ∑ s : ZMod m, A s = N) :
    (symbolClass m N A).card * ∏ s : ZMod m, (A s)! = N ! := by
  classical
  induction N generalizing A with
  | zero =>
      have hA0 : ∀ s, A s = 0 := by
        intro s
        have := Finset.single_le_sum (f := A) (fun i _ => Nat.zero_le _) (Finset.mem_univ s)
        omega
      have : symbolClass m 0 A = {fun i => Fin.elim0 i} := by
        ext z
        simp only [mem_symbolClass, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · intro hz s; rw [hA0 s, symbolCount_eq_sum]; simp
      rw [this, Finset.card_singleton, one_mul]
      simp [hA0]
  | succ N ih =>
      have hsplit : (symbolClass m (N + 1) A).card
          = ∑ s : ZMod m, ((symbolClass m (N + 1) A).filter fun z => z 0 = s).card :=
        Finset.card_eq_sum_card_fiberwise (fun z _ => Finset.mem_univ (z 0))
      have hterm : ∀ s : ZMod m,
          ((symbolClass m (N + 1) A).filter fun z => z 0 = s).card * ∏ t : ZMod m, (A t)!
            = N ! * A s := by
        intro s
        rcases eq_or_ne (A s) 0 with h0 | h0
        · have hempty : ((symbolClass m (N + 1) A).filter fun z => z 0 = s) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            rw [Finset.mem_filter, mem_symbolClass] at hz
            have h1 : (0 : Fin (N + 1)) ∈ univ.filter fun i : Fin (N + 1) => z i = s :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hz.2⟩
            have hpos : 0 < symbolCount z s := Finset.card_pos.2 ⟨0, h1⟩
            rw [hz.1 s, h0] at hpos
            omega
          rw [hempty, Finset.card_empty, zero_mul, h0, mul_zero]
        · rw [card_filter_symbolClass_succ A s h0]
          have hsum : ∑ t : ZMod m, Function.update A s (A s - 1) t = N := by
            have h1 : (∑ t : ZMod m, A t) = A s + ∑ t ∈ (univ : Finset (ZMod m)).erase s, A t :=
              (Finset.add_sum_erase univ A (Finset.mem_univ s)).symm
            have h2 : (∑ t : ZMod m, Function.update A s (A s - 1) t)
                = (A s - 1) + ∑ t ∈ (univ : Finset (ZMod m)).erase s, A t := by
              rw [← Finset.add_sum_erase univ (fun t => Function.update A s (A s - 1) t)
                (Finset.mem_univ s), Function.update_self]
              congr 1
              exact Finset.sum_congr rfl fun t ht => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
            rw [hA] at h1
            omega
          have hprod : (∏ t : ZMod m, (A t)!)
              = A s * ∏ t : ZMod m, (Function.update A s (A s - 1) t)! := by
            have h1 : (∏ t : ZMod m, (A t)!)
                = (A s)! * ∏ t ∈ (univ : Finset (ZMod m)).erase s, (A t)! :=
              (Finset.mul_prod_erase univ (fun t => (A t)!) (Finset.mem_univ s)).symm
            have h2 : (∏ t : ZMod m, (Function.update A s (A s - 1) t)!)
                = (A s - 1)! * ∏ t ∈ (univ : Finset (ZMod m)).erase s, (A t)! := by
              rw [← Finset.mul_prod_erase univ (fun t => (Function.update A s (A s - 1) t)!)
                (Finset.mem_univ s), Function.update_self]
              congr 1
              exact Finset.prod_congr rfl fun t ht => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
            have h3 : (A s)! = A s * (A s - 1)! := by
              obtain ⟨k, hk⟩ : ∃ k, A s = k + 1 := ⟨A s - 1, by omega⟩
              rw [hk]; simp [Nat.factorial_succ]
            rw [h1, h2, h3, mul_assoc]
          rw [hprod, ← mul_assoc, mul_comm _ (A s), mul_assoc, ih _ hsum]
          ring
      calc (symbolClass m (N + 1) A).card * ∏ t : ZMod m, (A t)!
          = ∑ s : ZMod m, ((symbolClass m (N + 1) A).filter fun z => z 0 = s).card
              * ∏ t : ZMod m, (A t)! := by rw [hsplit, Finset.sum_mul]
        _ = ∑ s : ZMod m, N ! * A s := Finset.sum_congr rfl fun s _ => hterm s
        _ = N ! * (N + 1) := by rw [← Finset.mul_sum, hA]
        _ = (N + 1)! := by rw [Nat.factorial_succ]; ring

end

end UniqueGames.RichGames
