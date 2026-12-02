import PCP.Sumcheck.Basic

/-!
# Honest sumcheck partial sums

This file formalizes the completeness side of the sumcheck in Dinur–Harsha–Kindler,
*Polynomially low error PCPs with polyloglog n queries via modular composition*
(DHK, arXiv:1505.06362): the sumcheck tables `s_i^p` of the Reed–Muller construction
(Section 6.3) and the sumcheck part of its perfect completeness (Lemma 6.14). Given a
terminal table on `H^m`, it builds the nested partial sums written by the honest prover
(`exists_honest_chain`) and proves that they satisfy the sumcheck recurrence, with arity-zero value
equal to the full sum of the terminal table; when that sum is zero the final zero check passes
(`exists_honest_chain_of_terminal_sum_zero`).
-/

namespace PCP
namespace Sumcheck

open scoped BigOperators

noncomputable section

variable {H K : Type*}

/--
An honest sumcheck chain for a terminal table on `H^m`: tables `Fseq n : H^n → K` with
`Fseq m = terminal`, the recurrence `Fseq n x = ∑_{a ∈ H} Fseq (n + 1) (x, a)` for every `n < m`,
and arity-zero value `Fseq 0 () = ∑_{x ∈ H^m} terminal x`. The tables at arities above `m` are
unconstrained.

In DHK the tables `s_i^p` are the partial sums of the terminal table `p̂ · g₃`.
-/
structure HonestChain [Fintype H] [AddCommMonoid K]
    (m : ℕ) (terminal : (Fin m → H) → K) where
  Fseq : (n : ℕ) → (Fin n → H) → K
  terminal_eq : ∀ x : Fin m → H, Fseq m x = terminal x
  step : ∀ ⦃n : ℕ⦄, n < m → ∀ x : Fin n → H,
    Fseq n x = ∑ a : H, Fseq (n + 1) (Fin.snoc x a)
  zero_eq_sum : Fseq 0 Fin.elim0 = ∑ x : Fin m → H, terminal x

/-- Transport a function on `Fin m` across an equality of arities. -/
def castFinFunction (h : m = n) (x : Fin m → H) : Fin n → H :=
  fun i => x (Fin.cast h.symm i)

@[simp]
theorem castFinFunction_rfl (x : Fin m → H) :
    castFinFunction (H := H) (rfl : m = m) x = x := rfl

/--
Every terminal table on `H^m` has an honest sumcheck chain: starting from the terminal table at
arity `m`, sum out the last coordinate repeatedly. This is the construction of the sumcheck tables
`s_i^p` in DHK (Section 6.3).
-/
theorem exists_honest_chain [Fintype H] [AddCommMonoid K]
    (m : ℕ) (terminal : (Fin m → H) → K) :
    Nonempty (HonestChain (H := H) (K := K) m terminal) := by
  classical
  induction m with
  | zero =>
      let Fseq : (n : ℕ) → (Fin n → H) → K :=
        fun n _x => if n = 0 then terminal Fin.elim0 else 0
      refine ⟨{
        Fseq := Fseq
        terminal_eq := ?_
        step := ?_
        zero_eq_sum := ?_
      }⟩
      · intro x
        rw [Subsingleton.elim x Fin.elim0]
        simp [Fseq]
      · intro n hn
        exact (Nat.not_lt_zero n hn).elim
      · simp [Fseq]
        rw [Subsingleton.elim (default : Fin 0 → H) Fin.elim0]
  | succ m ih =>
      let partialSum : (Fin m → H) → K :=
        fun x => ∑ a : H, terminal (Fin.snoc x a)
      rcases ih partialSum with ⟨G⟩
      let Fseq : (n : ℕ) → (Fin n → H) → K :=
        fun n x =>
          if h : n = m + 1 then
            terminal (castFinFunction (H := H) h x)
          else
            G.Fseq n x
      refine ⟨{
        Fseq := Fseq
        terminal_eq := ?_
        step := ?_
        zero_eq_sum := ?_
      }⟩
      · intro x
        simp [Fseq]
      · intro n hn x
        have hn_le : n ≤ m := Nat.lt_succ_iff.mp hn
        rcases Nat.lt_or_eq_of_le hn_le with hnlt | hneq
        · have hn_ne : n ≠ m + 1 := by
            exact Nat.ne_of_lt (Nat.lt_trans hnlt (Nat.lt_succ_self m))
          have hn_ne_m : n ≠ m := Nat.ne_of_lt hnlt
          calc
            Fseq n x = G.Fseq n x := by
              simp [Fseq, hn_ne]
            _ = ∑ a : H, G.Fseq (n + 1) (Fin.snoc x a) :=
              G.step hnlt x
            _ = ∑ a : H, Fseq (n + 1) (Fin.snoc x a) := by
              apply Finset.sum_congr rfl
              intro a _ha
              simp [Fseq, hn_ne_m]
        · subst n
          have hm_ne : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
          calc
            Fseq m x = G.Fseq m x := by
              simp [Fseq]
            _ = partialSum x := G.terminal_eq x
            _ = ∑ a : H, terminal (Fin.snoc x a) := rfl
            _ = ∑ a : H, Fseq (m + 1) (Fin.snoc x a) := by
              apply Finset.sum_congr rfl
              intro a _ha
              simp [Fseq]
      · have hzeroG := G.zero_eq_sum
        have hzero_ne : 0 ≠ m + 1 := Nat.zero_ne_add_one m
        calc
          Fseq 0 Fin.elim0 = G.Fseq 0 Fin.elim0 := by
            simp [Fseq]
          _ = ∑ x : Fin m → H, partialSum x := hzeroG
          _ = ∑ x : Fin m → H, ∑ a : H, terminal (Fin.snoc x a) := rfl
          _ = ∑ y : Fin (m + 1) → H, terminal y := by
            rw [← PCP.sum_snoc]

/--
If the terminal table has full sum zero, it has an honest sumcheck chain whose arity-zero value is
`0`, so the verifier's final zero check passes. This is the sumcheck part of the perfect
completeness of DHK (Lemma 6.14) for the tables `s_i^p`.
-/
theorem exists_honest_chain_of_terminal_sum_zero
    [Fintype H] [AddCommMonoid K]
    (m : ℕ) (terminal : (Fin m → H) → K)
    (hzero : (∑ x : Fin m → H, terminal x) = 0) :
    ∃ chain : HonestChain (H := H) (K := K) m terminal,
      chain.Fseq 0 Fin.elim0 = 0 := by
  rcases exists_honest_chain (H := H) (K := K) m terminal with ⟨chain⟩
  exact ⟨chain, by rw [chain.zero_eq_sum, hzero]⟩

end

end Sumcheck
end PCP
