import Games.FeigeKilian.McKayWormald.DoubleLinks.Probability
import Games.FeigeKilian.McKayWormald.Loops.N1Scale

/-!
# McKay--Wormald: the double-link tail at the `N₂` cutoff

This file bounds the probability `doubleLinkFamilyPairingProbability n d r` that a uniformly
random pairing on `n` cells of `d` points contains `r` double links, using the sharp count
`(choose n 2 * (d * (d - 1)) ^ 2) ^ r` of double-link patterns (the two cells strictly ordered,
the ports in each cell distinct) and the symmetry factor `r! * 2 ^ r`.  The cruder count
`doubleLinkFamilyPattern_card_le` loses exactly these factors, which are needed at the cutoff
`r = N₂ + 1` (`mckayWormaldN2`).  The main result,
`doubleLinkFamilyPairingProbability_mckayWormaldN2_mul_carrier_tendsto_zero`, shows that at
this cutoff the probability is `o(1 / (n * d))` when `4 ≤ d = o(√n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

lemma doubleLinkFamilyPort_card_le (d : ℕ) :
    Fintype.card {f : Fin 2 → Fin d // Function.Injective f} ≤ d * (d - 1) := by
  let T := {p : Fin d × Fin d // p.1 ≠ p.2}
  let f : {g : Fin 2 → Fin d // Function.Injective g} → T := fun g =>
    ⟨(g.1 0, g.1 1), by
      intro h
      have h01 : (g.1 0) = g.1 1 := by simpa using h
      have hzeroone : (0 : Fin 2) = 1 := g.2 h01
      exact (by decide : (0 : Fin 2) ≠ 1) hzeroone⟩
  have hf : Function.Injective f := by
    intro g h gh
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg (fun z : T => z.1.1) gh
    · exact congrArg (fun z : T => z.1.2) gh
  have hdiag :
      Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d := by
    let e : Fin d ≃ {p : Fin d × Fin d // p.1 = p.2} :=
      { toFun := fun i => ⟨(i, i), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun i => rfl
        right_inv := by
          intro p
          apply Subtype.ext
          exact Prod.ext rfl p.2 }
    simpa using (Fintype.card_congr e).symm
  have hneq : Fintype.card T = d * (d - 1) := by
    dsimp [T]
    rw [Fintype.card_subtype_compl]
    rw [hdiag]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_sub_left_distrib]
    simp
  have hcard := Fintype.card_le_of_injective f hf
  simpa [T, hneq] using hcard

lemma doubleLinkFamilyCell_card_le (n : ℕ) :
    Fintype.card {x : Fin n × Fin n // x.1 < x.2} ≤ Nat.choose n 2 := by
  let S := {x : Fin n × Fin n // x.1 < x.2}
  let g : S → {z : Sym2 (Fin n) // ¬z.IsDiag} := fun x =>
    ⟨s(x.1.1, x.1.2), by
      rw [Sym2.mk_isDiag_iff]
      exact ne_of_lt x.2⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hxy' : s(x.1.1, x.1.2) = s(y.1.1, y.1.2) :=
      congrArg Subtype.val hxy
    rw [Sym2.eq_iff] at hxy'
    rcases hxy' with hxy' | hxy'
    · apply Subtype.ext
      apply Prod.ext
      · exact hxy'.1
      · exact hxy'.2
    · exfalso
      have hlt : x.1.1 < x.1.2 := x.2
      have hlt' : x.1.2 < x.1.1 := by
        rw [hxy'.2, hxy'.1]
        exact y.2
      exact (lt_asymm hlt hlt')
  calc
    Fintype.card S ≤ Fintype.card {z : Sym2 (Fin n) // ¬z.IsDiag} :=
      Fintype.card_le_of_injective g hg
    _ = Nat.choose n 2 := by
      simpa [S] using (Sym2.card_subtype_not_diag (α := Fin n))

lemma doubleLinkFamilyPattern_card_le_sharp (n d r : ℕ) :
    Fintype.card (DoubleLinkFamilyPattern n d r) ≤
      (Nat.choose n 2 * (d * (d - 1)) ^ 2) ^ r := by
  let C := {x : Fin n × Fin n // x.1 < x.2}
  let P := {f : Fin 2 → Fin d // Function.Injective f}
  let B := C × (P × P)
  let f : DoubleLinkFamilyPattern n d r → (Fin r → B) := fun Q a =>
    (⟨(Q.1 a).1, Q.2.1 a⟩,
      (⟨(Q.1 a).2.1, by
          intro i j hij
          have hpoints :
              doubleLinkFamilyPointsRaw Q.1 (Sum.inl (a, i)) =
                doubleLinkFamilyPointsRaw Q.1 (Sum.inl (a, j)) := by
            simpa [doubleLinkFamilyPointsRaw] using
              congrArg (fun x => ((Q.1 a).1.1, x)) hij
          have hindices := Q.2.2 hpoints
          exact congrArg Prod.snd (Sum.inl.inj hindices)⟩,
       ⟨(Q.1 a).2.2, by
          intro i j hij
          have hpoints :
              doubleLinkFamilyPointsRaw Q.1 (Sum.inr (a, i)) =
                doubleLinkFamilyPointsRaw Q.1 (Sum.inr (a, j)) := by
            simpa [doubleLinkFamilyPointsRaw] using
              congrArg (fun x => ((Q.1 a).1.2, x)) hij
          have hindices := Q.2.2 hpoints
          exact congrArg Prod.snd (Sum.inr.inj hindices)⟩))
  have hf : Function.Injective f := by
    intro Q R hQR
    apply Subtype.ext
    funext a
    have hcell : (Q.1 a).1 = (R.1 a).1 := by
      simpa [f] using congrArg (fun z : B => z.1.1) (congrFun hQR a)
    have hleft : (Q.1 a).2.1 = (R.1 a).2.1 := by
      have h0 := congrArg (fun z : B => (z.2.1).1 0) (congrFun hQR a)
      have h1 := congrArg (fun z : B => (z.2.1).1 1) (congrFun hQR a)
      funext i
      fin_cases i
      · simpa [f] using h0
      · simpa [f] using h1
    have hright : (Q.1 a).2.2 = (R.1 a).2.2 := by
      have h0 := congrArg (fun z : B => (z.2.2).1 0) (congrFun hQR a)
      have h1 := congrArg (fun z : B => (z.2.2).1 1) (congrFun hQR a)
      funext i
      fin_cases i
      · simpa [f] using h0
      · simpa [f] using h1
    exact Prod.ext hcell (Prod.ext hleft hright)
  have hcard := Fintype.card_le_of_injective f hf
  have hcell : Fintype.card C ≤ Nat.choose n 2 := by
    simpa [C] using doubleLinkFamilyCell_card_le n
  have hport : Fintype.card P ≤ d * (d - 1) := by
    simpa [P] using doubleLinkFamilyPort_card_le d
  calc
    Fintype.card (DoubleLinkFamilyPattern n d r) ≤ Fintype.card (Fin r → B) := hcard
    _ = Fintype.card B ^ r := by
      rw [Fintype.card_fun]
      simp only [Fintype.card_fin]
    _ = (Fintype.card C * (Fintype.card P * Fintype.card P)) ^ r := by
      simp [B, Fintype.card_prod]
    _ ≤ (Nat.choose n 2 * (d * (d - 1)) ^ 2) ^ r := by
      apply Nat.pow_le_pow_left
      have hports : Fintype.card P * Fintype.card P ≤
          (d * (d - 1)) ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul hport hport
      exact Nat.mul_le_mul hcell hports

/-- Inside every block `a`, reindex the two parallel links by the permutation `τ a` of
`Fin 2`. -/
def doubleLinkFamilyLocalIndex {r : ℕ} (τ : Fin r → Equiv.Perm (Fin 2)) :
    DoubleLinkFamilyIndex r → DoubleLinkFamilyIndex r
  | Sum.inl ⟨a, i⟩ => Sum.inl ⟨a, τ a i⟩
  | Sum.inr ⟨a, i⟩ => Sum.inr ⟨a, τ a i⟩

lemma doubleLinkFamilyLocalIndex_injective {r : ℕ}
    (τ : Fin r → Equiv.Perm (Fin 2)) :
    Function.Injective (doubleLinkFamilyLocalIndex τ) := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hp := Sum.inl.inj hij
          have hab := congrArg (fun z => z.1) hp
          have hport := congrArg (fun z => z.2) hp
          rw [hab] at hport
          have hij' : i.2 = j.2 := (τ j.1).injective hport
          exact congrArg (fun x : Fin r × Fin 2 =>
            (Sum.inl x : DoubleLinkFamilyIndex r)) (Prod.ext hab hij')
      | inr j =>
          cases hij
  | inr i =>
      cases j with
      | inl j =>
          cases hij
      | inr j =>
          have hp := Sum.inr.inj hij
          have hab := congrArg (fun z => z.1) hp
          have hport := congrArg (fun z => z.2) hp
          rw [hab] at hport
          have hij' : i.2 = j.2 := (τ j.1).injective hport
          exact congrArg (fun x : Fin r × Fin 2 =>
            (Sum.inr x : DoubleLinkFamilyIndex r)) (Prod.ext hab hij')

/-- The double-link pattern obtained by applying the swaps `τ` inside each block. -/
def doubleLinkFamilyLocalPermute {n d r : ℕ}
    (τ : Fin r → Equiv.Perm (Fin 2))
    (P : DoubleLinkFamilyPattern n d r) : DoubleLinkFamilyPattern n d r :=
  ⟨fun a =>
      ((P.1 a).1,
        (fun i => (P.1 a).2.1 (τ a i), fun i => (P.1 a).2.2 (τ a i))),
    by
      constructor
      · intro a
        exact P.2.1 a
      · intro i j hij
        apply doubleLinkFamilyLocalIndex_injective τ
        apply P.2.2
        cases i <;> cases j <;>
          simpa [doubleLinkFamilyLocalIndex, doubleLinkFamilyPointsRaw] using hij⟩

lemma doubleLinkFamilyLocalPermute_raw_eq {n d r : ℕ}
    (τ : Fin r → Equiv.Perm (Fin 2))
    (P : DoubleLinkFamilyPattern n d r)
    (i : DoubleLinkFamilyIndex r) :
    doubleLinkFamilyPointsRaw (doubleLinkFamilyLocalPermute τ P).1 i =
      doubleLinkFamilyPointsRaw P.1 (doubleLinkFamilyLocalIndex τ i) := by
  cases i <;> rfl

lemma doubleLinkFamilyLocalPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : DoubleLinkFamilyPattern n d r}
    (hP : ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
        doubleLinkFamilyPoints P (Sum.inr (a, i)))
    (τ : Fin r → Equiv.Perm (Fin 2)) :
    ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints (doubleLinkFamilyLocalPermute τ P)
        (Sum.inl (a, i))) =
        doubleLinkFamilyPoints (doubleLinkFamilyLocalPermute τ P)
          (Sum.inr (a, i)) := by
  intro a i
  simpa [doubleLinkFamilyLocalPermute, doubleLinkFamilyPoints,
    doubleLinkFamilyPointsRaw] using hP a (τ a i)

/-- The index map combining a permutation `σ` of the `r` blocks with the swaps `τ` of the two
links inside each block. -/
def doubleLinkFamilyCombinedIndex {r : ℕ} (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 2)) :
    DoubleLinkFamilyIndex r → DoubleLinkFamilyIndex r :=
  fun i => doubleLinkFamilyIndexPermute σ (doubleLinkFamilyLocalIndex τ i)

/-- The double-link pattern obtained by permuting the blocks by `σ` and then swapping the two
links inside each block by `τ`. -/
def doubleLinkFamilyCombinedPermute {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 2))
    (P : DoubleLinkFamilyPattern n d r) : DoubleLinkFamilyPattern n d r :=
  doubleLinkFamilyLocalPermute τ (doubleLinkFamilyPermute σ P)

lemma doubleLinkFamilyCombinedPermute_raw_eq {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 2))
    (P : DoubleLinkFamilyPattern n d r)
    (i : DoubleLinkFamilyIndex r) :
    doubleLinkFamilyPointsRaw (doubleLinkFamilyCombinedPermute σ τ P).1 i =
      doubleLinkFamilyPointsRaw P.1 (doubleLinkFamilyCombinedIndex σ τ i) := by
  calc
    doubleLinkFamilyPointsRaw
          (doubleLinkFamilyCombinedPermute σ τ P).1 i =
        doubleLinkFamilyPointsRaw (doubleLinkFamilyPermute σ P).1
          (doubleLinkFamilyLocalIndex τ i) :=
      doubleLinkFamilyLocalPermute_raw_eq τ (doubleLinkFamilyPermute σ P) i
    _ = doubleLinkFamilyPointsRaw P.1
          (doubleLinkFamilyIndexPermute σ
            (doubleLinkFamilyLocalIndex τ i)) :=
      doubleLinkFamilyPointsRaw_permute σ P.1
        (doubleLinkFamilyLocalIndex τ i)
    _ = doubleLinkFamilyPointsRaw P.1
          (doubleLinkFamilyCombinedIndex σ τ i) := by rfl

lemma doubleLinkFamilyCombinedPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : DoubleLinkFamilyPattern n d r}
    (hP : ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
        doubleLinkFamilyPoints P (Sum.inr (a, i)))
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 2)) :
    ∀ a : Fin r, ∀ i : Fin 2,
      p.val (doubleLinkFamilyPoints (doubleLinkFamilyCombinedPermute σ τ P)
        (Sum.inl (a, i))) =
        doubleLinkFamilyPoints (doubleLinkFamilyCombinedPermute σ τ P)
          (Sum.inr (a, i)) := by
  apply doubleLinkFamilyLocalPermute_preserves_event
  exact doubleLinkFamilyPermute_preserves_event hP σ

lemma doubleLinkFamilyCombinedPermute_injective {n d r : ℕ}
    (P : DoubleLinkFamilyPattern n d r) :
    Function.Injective (fun x : Equiv.Perm (Fin r) ×
        (Fin r → Equiv.Perm (Fin 2)) =>
      doubleLinkFamilyCombinedPermute x.1 x.2 P) := by
  intro x y hxy
  have hindex :
      ∀ i : DoubleLinkFamilyIndex r,
        doubleLinkFamilyCombinedIndex x.1 x.2 i =
          doubleLinkFamilyCombinedIndex y.1 y.2 i := by
    intro i
    apply P.2.2
    rw [← doubleLinkFamilyCombinedPermute_raw_eq x.1 x.2 P i,
      ← doubleLinkFamilyCombinedPermute_raw_eq y.1 y.2 P i]
    exact congrArg
      (fun Q : DoubleLinkFamilyPattern n d r =>
        doubleLinkFamilyPointsRaw Q.1 i) hxy
  have hσ : x.1 = y.1 := by
    apply Equiv.ext
    intro a
    have h := hindex (Sum.inl (a, (0 : Fin 2)))
    have hp := Sum.inl.inj h
    exact congrArg Prod.fst hp
  have hτ : x.2 = y.2 := by
    funext a
    apply Equiv.ext
    intro i
    have h := hindex (Sum.inl (a, i))
    have hp := Sum.inl.inj h
    rw [hσ] at hp
    exact congrArg Prod.snd hp
  exact Prod.ext hσ hτ

/-- A pairing containing `r` double links has at least `r! * 2 ^ r` witnessing patterns: the
block permutations and in-block swaps act injectively on them. -/
theorem doubleLinkFamilyWitness_card_ge_factorial_mul_two_pow
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : ∃ P : DoubleLinkFamilyPattern n d r,
      ∀ a : Fin r, ∀ i : Fin 2,
        p.val (doubleLinkFamilyPoints P (Sum.inl (a, i))) =
          doubleLinkFamilyPoints P (Sum.inr (a, i))) :
    r.factorial * 2 ^ r ≤
      (doubleLinkFamilyWitnessFinset (r := r) p).card := by
  rcases hevent with ⟨P, hP⟩
  let f : (Equiv.Perm (Fin r) ×
      (Fin r → Equiv.Perm (Fin 2))) →
      doubleLinkFamilyWitnessType (r := r) p := fun x =>
    ⟨doubleLinkFamilyCombinedPermute x.1 x.2 P,
      doubleLinkFamilyCombinedPermute_preserves_event hP x.1 x.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply doubleLinkFamilyCombinedPermute_injective P
    exact congrArg Subtype.val hxy
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card (Equiv.Perm (Fin r) ×
        (Fin r → Equiv.Perm (Fin 2))) : ℕ) ≤
        (Fintype.card (doubleLinkFamilyWitnessType (r := r) p) : ℕ) := hcard
  have hcardFinset :
      Fintype.card (doubleLinkFamilyWitnessType (r := r) p) =
        (doubleLinkFamilyWitnessFinset (r := r) p).card :=
    doubleLinkFamilyWitnessType_card_eq_finset_card p
  rw [hcardFinset] at hcardR
  simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, Nat.factorial, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] using hcardR

theorem doubleLinkFamilyExtension_sum_card_ge_factorial_mul_two_pow
    (n d r : ℕ) :
    r.factorial * 2 ^ r * Fintype.card (doubleLinkFamilyEventType n d r) ≤
      ∑ P : DoubleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (doubleLinkFamilyPartialPairing P)) := by
  have hsum :
      ∑ p : doubleLinkFamilyEventType n d r, r.factorial * 2 ^ r ≤
        ∑ p : doubleLinkFamilyEventType n d r,
          Fintype.card (doubleLinkFamilyWitnessType (r := r) p.1) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := doubleLinkFamilyWitness_card_ge_factorial_mul_two_pow
      (p := p.1) p.2
    rw [doubleLinkFamilyWitnessType_card_eq_finset_card]
    exact h
  calc
    r.factorial * 2 ^ r * Fintype.card (doubleLinkFamilyEventType n d r) =
        ∑ p : doubleLinkFamilyEventType n d r, r.factorial * 2 ^ r := by
      simp [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ ∑ p : doubleLinkFamilyEventType n d r,
          Fintype.card (doubleLinkFamilyWitnessType (r := r) p.1) := hsum
    _ = Fintype.card (Σ p : doubleLinkFamilyEventType n d r,
        doubleLinkFamilyWitnessType (r := r) p.1) := by
      rw [Fintype.card_sigma]
    _ = ∑ P : DoubleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (doubleLinkFamilyPartialPairing P)) :=
      doubleLinkFamilyIncidence_card_eq_extension_sum n d r

/-- For `n * d` even and `2 * r < n * d / 2`, the probability of `r` double links is at most
`(choose n 2 * (d * (d - 1)) ^ 2) ^ r * (1 / (2 * (n * d / 2 - 2 * r))) ^ (2 * r) / r!`. -/
theorem doubleLinkFamilyPairingProbability_le_factorial_sharp
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 2 * r) :
    doubleLinkFamilyPairingProbability n d r ≤
      ((((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r) *
          (1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ)) ^ (2 * r)) /
        (r.factorial : ℝ) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hinc := doubleLinkFamilyExtension_sum_card_ge_factorial n d r
  have hincR :
      ((r.factorial : ℕ) : ℝ) *
          (Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) ≤
        ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) := by
    exact_mod_cast hinc
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hdenR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hposM : 0 < M - 2 * r := by
    simpa [M] using hpos
  have hsumProb :
      ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    calc
      ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          ∑ _P : DoubleLinkFamilyPattern n d r,
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
        apply Finset.sum_le_sum
        intro P hP
        have hsupport :
            (doubleLinkFamilyPartialPairing P).support.card = 2 * (2 * r) := by
          change (doubleLinkFamilySupport P).card = 2 * (2 * r)
          rw [doubleLinkFamilySupport_card P]
          ring
        have hbound := pairingExtensionProbabilityOn_le_pow_inv
          (doubleLinkFamilyPartialPairing P) hα hsupport hposM
        simpa [pairingExtensionProbabilityOn] using hbound
      _ = (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
        simp
  have hpattern := doubleLinkFamilyPattern_card_le_sharp n d r
  have hpatternR :
      (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hpattern
  have hinvNonneg :
      0 ≤ (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    positivity
  have hsumProb' :
      ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    calc
      ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := hsumProb
      _ ≤ ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) :=
        mul_le_mul_of_nonneg_right hpatternR hinvNonneg
  have hnormalized :
      ((r.factorial : ℕ) : ℝ) *
          ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    have hleft :
        ((r.factorial : ℕ) : ℝ) *
            ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
          ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      calc
        ((r.factorial : ℕ) : ℝ) *
              ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
            (((r.factorial : ℕ) : ℝ) *
                (Fintype.card (doubleLinkFamilyEventType n d r) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          ring
        _ ≤
            (∑ P : DoubleLinkFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          exact div_le_div_of_nonneg_right hincR (le_of_lt hdenR)
        _ = ∑ P : DoubleLinkFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          rw [Finset.sum_div]
    exact hleft.trans hsumProb'
  have hnormalized' :
      ((r.factorial : ℕ) : ℝ) *
          doubleLinkFamilyPairingProbability n d r ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    simpa [doubleLinkFamilyPairingProbability,
      doubleLinkFamilyEventType] using hnormalized
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  apply (le_div_iff₀ hfactorial).2
  simpa [M, mul_comm] using hnormalized'

/-- The bound of `doubleLinkFamilyPairingProbability_le_factorial_sharp` with the extra factor
`2 ^ r` in the denominator, which accounts for the two presentations of each double link (the
swap of its two parallel links); this is the form of the bound in the paper. -/
theorem doubleLinkFamilyPairingProbability_le_factorial_sharp_mul_two_pow
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 2 * r) :
    doubleLinkFamilyPairingProbability n d r ≤
      ((((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r) *
          (1 / ((2 * (n * d / 2 - 2 * r) : ℕ) : ℝ)) ^ (2 * r)) /
        (((2 ^ r : ℕ) : ℝ) * (r.factorial : ℝ)) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hinc := doubleLinkFamilyExtension_sum_card_ge_factorial_mul_two_pow n d r
  have hincR :
      ((r.factorial : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) *
          (Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) ≤
        ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) := by
    exact_mod_cast hinc
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hdenR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hposM : 0 < M - 2 * r := by
    simpa [M] using hpos
  have hsumProb :
      ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    calc
      ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          ∑ _P : DoubleLinkFamilyPattern n d r,
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
        apply Finset.sum_le_sum
        intro P hP
        have hsupport :
            (doubleLinkFamilyPartialPairing P).support.card = 2 * (2 * r) := by
          change (doubleLinkFamilySupport P).card = 2 * (2 * r)
          rw [doubleLinkFamilySupport_card P]
          ring
        have hbound := pairingExtensionProbabilityOn_le_pow_inv
          (doubleLinkFamilyPartialPairing P) hα hsupport hposM
        simpa [pairingExtensionProbabilityOn] using hbound
      _ = (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
        simp
  have hpattern := doubleLinkFamilyPattern_card_le_sharp n d r
  have hpatternR :
      (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hpattern
  have hinvNonneg :
      0 ≤ (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    positivity
  have hsumProb' :
      ∑ P : DoubleLinkFamilyPattern n d r,
          (Fintype.card
            (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    calc
      ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          (Fintype.card (DoubleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := hsumProb
      _ ≤ ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) :=
        mul_le_mul_of_nonneg_right hpatternR hinvNonneg
  have hnormalized :
      ((r.factorial : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) *
          ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    have hleft :
        ((r.factorial : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) *
            ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
          ∑ P : DoubleLinkFamilyPattern n d r,
            (Fintype.card
              (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      calc
        ((r.factorial : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) *
              ((Fintype.card (doubleLinkFamilyEventType n d r) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
            (((r.factorial : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) *
                (Fintype.card (doubleLinkFamilyEventType n d r) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          ring
        _ ≤
            (∑ P : DoubleLinkFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          exact div_le_div_of_nonneg_right hincR (le_of_lt hdenR)
        _ = ∑ P : DoubleLinkFamilyPattern n d r,
              (Fintype.card
                (pairingExtensions (doubleLinkFamilyPartialPairing P)) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          rw [Finset.sum_div]
    exact hleft.trans hsumProb'
  have hnormalized' :
      ((r.factorial : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) *
          doubleLinkFamilyPairingProbability n d r ≤
        ((Nat.choose n 2 * (d * (d - 1)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 2 * r) : ℕ) : ℝ)) ^ (2 * r) := by
    simpa [doubleLinkFamilyPairingProbability,
      doubleLinkFamilyEventType] using hnormalized
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have htwo : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  apply (le_div_iff₀ (mul_pos htwo hfactorial)).2
  simpa [M, mul_assoc, mul_left_comm, mul_comm] using hnormalized'

/-- At the cutoff `r = N₂ + 1`, the probability of `r` double links multiplied by `n * d`
tends to zero, for degrees with `4 ≤ d n`, `2 ∣ n * d n` eventually and `d n = o(√n)`. -/
theorem doubleLinkFamilyPairingProbability_mckayWormaldN2_mul_carrier_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) *
          doubleLinkFamilyPairingProbability n (d n)
            (mckayWormaldN2 n (d n) + 1))
      atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n => ((n * d n / 2 : ℕ) : ℝ)
  let R : ℕ → ℕ := fun n => mckayWormaldN2 n (d n) + 1
  let X : ℕ → ℝ := fun n =>
    (((d n : ℝ) - 1) ^ 2 / 4) /
      (1 - 2 * (R n : ℝ) / M n) ^ 2
  have hM : Tendsto M atTop atTop := by
    dsimp [M]
    exact mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hratioM : Tendsto (fun n : ℕ => (R n : ℝ) / M n) atTop (𝓝 0) := by
    simpa [R, M] using
      (mckayWormaldN2_div_halfCarrier_tendsto_zero d hd hN hdegree)
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (M n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM
  have hRlog : ∀ᶠ n : ℕ in atTop,
      Real.log (M n) ≤ (R n : ℝ) := by
    filter_upwards [] with n
    have hceil : Real.log (M n) ≤ (Nat.ceil (Real.log (M n)) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (Real.log (M n)) : ℝ) ≤
          (mckayWormaldN2 n (d n) : ℝ) := by
      dsimp [R, M, mckayWormaldN2]
      rw [Nat.cast_max]
      exact le_max_left _ _
    have hplus : (mckayWormaldN2 n (d n) : ℝ) ≤ (R n : ℝ) := by
      dsimp [R]
      norm_num [Nat.cast_add]
    exact hceil.trans (hmax.trans hplus)
  have hR : Tendsto R atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro k
    filter_upwards [hlog_atTop.eventually_ge_atTop (k : ℝ), hRlog] with n hkn hlogn
    exact_mod_cast hkn.trans hlogn
  have hRdegree : ∀ᶠ n : ℕ in atTop, 2 * (d n - 1) ^ 2 ≤ R n := by
    filter_upwards [] with n
    have hmax : 2 * (d n - 1) ^ 2 ≤ mckayWormaldN2 n (d n) := by
      dsimp [mckayWormaldN2]
      exact Nat.le_max_right _ _
    dsimp [R]
    omega
  have hMpos : ∀ᶠ n : ℕ in atTop, 0 < M n := by
    filter_upwards [hd, eventually_ge_atTop (1 : ℕ)] with n hdn hn
    dsimp [M]
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact_mod_cast (Nat.div_pos (by omega) (by norm_num : (0 : ℕ) < 2))
  have hsmall_lt : ∀ᶠ n : ℕ in atTop,
      (R n : ℝ) / M n < (1 / 200 : ℝ) :=
    (tendsto_order.1 hratioM).2 _ (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (R n : ℝ) / M n ≤ (1 / 200 : ℝ) :=
    hsmall_lt.mono fun n hn => hn.le
  have hcount : ∀ᶠ n : ℕ in atTop, 8 * R n ≤ n * d n := by
    filter_upwards [hsmall, hMpos] with n hs hm
    have hreal : (200 : ℝ) * (R n : ℝ) ≤ M n := by
      have hdiv := (div_le_iff₀ hm).mp hs
      nlinarith
    have hnatM : 200 * R n ≤ n * d n / 2 := by
      dsimp [M] at hreal
      exact_mod_cast hreal
    omega
  have hXle : ∀ᶠ n : ℕ in atTop,
      X n ≤ (13 / 100 : ℝ) * (R n : ℝ) := by
    filter_upwards [hsmall, hRdegree, hMpos, hd] with n hs hdeg hm hdn
    have hdiv := (div_le_iff₀ hm).mp hs
    have hratio2 : 2 * (R n : ℝ) / M n ≤ (1 / 100 : ℝ) := by
      apply (div_le_iff₀ hm).2
      nlinarith [hdiv]
    have hdenpos : 0 < 1 - 2 * (R n : ℝ) / M n := by
      nlinarith [hratio2]
    have hden : (99 / 100 : ℝ) ≤ 1 - 2 * (R n : ℝ) / M n := by
      nlinarith [hratio2]
    have hinv0 :
        1 / (1 - 2 * (R n : ℝ) / M n) ≤ 1 / (99 / 100 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hden
    have hinv : (1 - 2 * (R n : ℝ) / M n)⁻¹ ≤ (100 / 99 : ℝ) := by
      norm_num at hinv0 ⊢
      exact hinv0
    have hinvSq :
        ((1 - 2 * (R n : ℝ) / M n)⁻¹) ^ 2 ≤ (100 / 99 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hdenpos.le) hinv 2
    have hRdegreeR :
        (2 : ℝ) * (((d n - 1 : ℕ) : ℝ) ^ 2) ≤ (R n : ℝ) := by
      exact_mod_cast hdeg
    have hdm : ((d n - 1 : ℕ) : ℝ) = (d n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hdm] at hRdegreeR
    have hdegreeR :
        ((d n : ℝ) - 1) ^ 2 / 4 ≤ (R n : ℝ) / 8 := by
      nlinarith [hRdegreeR]
    dsimp [X]
    rw [div_eq_mul_inv, ← inv_pow]
    calc
      ((d n : ℝ) - 1) ^ 2 / 4 *
            (1 - 2 * (R n : ℝ) / M n)⁻¹ ^ 2 ≤
          (R n : ℝ) / 8 *
            (1 - 2 * (R n : ℝ) / M n)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right hdegreeR (sq_nonneg _)
      _ ≤ (R n : ℝ) / 8 * (100 / 99 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hinvSq (by positivity)
      _ = (1250 / 9801 : ℝ) * (R n : ℝ) := by ring
      _ ≤ (13 / 100 : ℝ) * (R n : ℝ) := by nlinarith
  have hscale : ∀ᶠ n : ℕ in atTop,
      Real.exp 1 * X n / (R n : ℝ) ≤ (9 / 25 : ℝ) := by
    filter_upwards [hXle] with n hx
    have hrreal : 0 < (R n : ℝ) := by
      exact_mod_cast (show 0 < R n by
        dsimp [R]
        omega)
    have hmul :
        Real.exp 1 * X n ≤ Real.exp 1 * ((13 / 100 : ℝ) * (R n : ℝ)) :=
      mul_le_mul_of_nonneg_left hx (le_of_lt (Real.exp_pos 1))
    apply (div_le_iff₀ hrreal).2
    calc
      Real.exp 1 * X n ≤
          Real.exp 1 * ((13 / 100 : ℝ) * (R n : ℝ)) := hmul
      _ ≤ (9 / 25 : ℝ) * (R n : ℝ) := by
        nlinarith [Real.exp_one_lt_d9]
  have hprob : ∀ᶠ n : ℕ in atTop,
      doubleLinkFamilyPairingProbability n (d n) (R n) ≤
        (9 / 25 : ℝ) ^ (R n) := by
    filter_upwards [hN, hd, hcount, hscale, hMpos, hsmall,
        hRdegree, eventually_ge_atTop (4 : ℕ)] with
      n hpar hdn hcnt hsc hm hs hdeg hn4
    have hnpos : 0 < n := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul (by omega) hdn
      omega
    have hhalfNat : 2 * (n * d n / 2) = n * d n := by omega
    have hpos : 0 < n * d n / 2 - 2 * R n := by
      have hRpos : 0 < R n := by
        dsimp [R]
        omega
      omega
    have hMnat : 0 < n * d n / 2 := by
      simpa [M] using hm
    have hMreal : (0 : ℝ) < M n := hm
    have hRle : 2 * R n ≤ n * d n / 2 := by
      omega
    have hdenEq :
        ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ) =
          ((n * d n : ℕ) : ℝ) *
            (1 - 2 * (R n : ℝ) / M n) := by
      have hhalfReal :
          (2 : ℝ) * ((n * d n / 2 : ℕ) : ℝ) =
            (n : ℝ) * (d n : ℝ) := by
        exact_mod_cast hhalfNat
      dsimp [M]
      rw [Nat.cast_mul, Nat.cast_sub hRle]
      push_cast
      field_simp [ne_of_gt hMreal]
      nlinarith [hhalfReal]
    have hchooseN : 2 * Nat.choose n 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
    have hchooseR :
        2 * (Nat.choose n 2 : ℝ) =
          (n : ℝ) * ((n : ℝ) - 1) := by
      have h := congrArg (fun x : ℕ => (x : ℝ)) hchooseN
      rw [Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ n)] at h
      norm_num at h ⊢
      exact h
    have hchooseBound :
        (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hnreal : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith [hchooseR]
    have hdeq :
        ((d n * (d n - 1) : ℕ) : ℝ) =
          (d n : ℝ) * ((d n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d n)]
      norm_num
    have hA :
        ((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) ≤
          ((n : ℝ) ^ 2 / 2) *
            ((d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by
      calc
        ((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) =
            (Nat.choose n 2 : ℝ) *
              ((d n * (d n - 1) : ℕ) : ℝ) ^ 2 := by
          norm_num [Nat.cast_mul, Nat.cast_pow]
        _ = (Nat.choose n 2 : ℝ) *
            ((d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by rw [hdeq]
        _ ≤ ((n : ℝ) ^ 2 / 2) *
            ((d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hchooseBound (by positivity)
    have hrespos : 0 < 1 - 2 * (R n : ℝ) / M n := by
      have hdiv := (div_le_iff₀ hm).mp hs
      have hdiv2 : 2 * (R n : ℝ) ≤ (1 / 100 : ℝ) * M n := by
        nlinarith [hdiv]
      have hratio2 : 2 * (R n : ℝ) / M n ≤ (1 / 100 : ℝ) := by
        apply (div_le_iff₀ hm).2
        nlinarith [hdiv2]
      nlinarith
    have hresne : (1 - 2 * (R n : ℝ) / M n) ≠ 0 := ne_of_gt hrespos
    have hsubpos : 0 < M n - 2 * (R n : ℝ) := by
      have hdiv := (div_le_iff₀ hm).mp hs
      nlinarith
    have hsubne : M n - 2 * (R n : ℝ) ≠ 0 := ne_of_gt hsubpos
    have hndpos : 0 < n * d n := by omega
    have hndne : ((n * d n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hndpos)
    have hndReal : ((n * d n : ℕ) : ℝ) = (n : ℝ) * (d n : ℝ) := by
      norm_num [Nat.cast_mul]
    have hperEq :
        (((n : ℝ) ^ 2 / 2) *
            ((d n : ℝ) * ((d n : ℝ) - 1)) ^ 2) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ 2 / 2 =
          (((d n : ℝ) - 1) ^ 2 / 4) /
            (1 - 2 * (R n : ℝ) / M n) ^ 2 := by
      rw [hdenEq, hndReal]
      field_simp [hndne, hresne, hsubne, ne_of_gt hm]
      ring
    have hper :
        ((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ 2 / 2 ≤ X n := by
      have hinv : 0 ≤
          (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ 2 := by positivity
      dsimp [X]
      calc
        ((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ 2 / 2 ≤
            (((n : ℝ) ^ 2 / 2) *
                ((d n : ℝ) * ((d n : ℝ) - 1)) ^ 2) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA hinv) (by positivity)
        _ = (((d n : ℝ) - 1) ^ 2 / 4) /
              (1 - 2 * (R n : ℝ) / M n) ^ 2 := hperEq
    have hsourceBase :
        ((((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) ^ (R n)) *
            (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ (2 * (R n))) /
          ((2 ^ (R n) : ℕ) : ℝ) ≤ X n ^ (R n) := by
      calc
        ((((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) ^ (R n)) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ (2 * (R n))) /
            ((2 ^ (R n) : ℕ) : ℝ) =
            ((((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) *
                (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ 2 / 2) ^ (R n)) := by
          rw [Nat.cast_pow, pow_mul, ← mul_pow, div_pow]
          field_simp
          simp [← mul_pow]
          congr 1
          ring
        _ ≤ X n ^ (R n) :=
          pow_le_pow_left₀ (by positivity) hper (R n)
    have hfactorial : (0 : ℝ) < ((R n).factorial : ℝ) := by positivity
    have hsource :
        (((((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) ^ (R n)) *
            (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ (2 * (R n))) /
          (((2 ^ (R n) : ℕ) : ℝ) * ((R n).factorial : ℝ))) ≤
          X n ^ (R n) / ((R n).factorial : ℝ) := by
      calc
        (((((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) ^ (R n)) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ (2 * (R n))) /
            (((2 ^ (R n) : ℕ) : ℝ) * ((R n).factorial : ℝ))) =
            (((((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) ^ (R n)) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ (2 * (R n))) /
              ((2 ^ (R n) : ℕ) : ℝ)) / ((R n).factorial : ℝ) := by ring
        _ ≤ X n ^ (R n) / ((R n).factorial : ℝ) :=
          div_le_div_of_nonneg_right hsourceBase (le_of_lt hfactorial)
    have hbase :
        doubleLinkFamilyPairingProbability n (d n) (R n) ≤
          (((Nat.choose n 2 * (d n * (d n - 1)) ^ 2 : ℕ) : ℝ) ^ (R n) *
              (1 / ((2 * (n * d n / 2 - 2 * R n) : ℕ) : ℝ)) ^ (2 * (R n))) /
            (((2 ^ (R n) : ℕ) : ℝ) * ((R n).factorial : ℝ)) := by
      simpa [M] using
        (doubleLinkFamilyPairingProbability_le_factorial_sharp_mul_two_pow
          (n := n) (d := d n) (r := R n) hpar hpos)
    have hbaseX :
        doubleLinkFamilyPairingProbability n (d n) (R n) ≤
          X n ^ (R n) / ((R n).factorial : ℝ) := hbase.trans hsource
    have htail0 := factorial_div_pow_le_exp_scaled_pow
      (r := R n) (x := X n) (by positivity) (by positivity)
    have htail : X n ^ (R n) / ((R n).factorial : ℝ) ≤
        (9 / 25 : ℝ) ^ (R n) := by
      exact htail0.trans (pow_le_pow_left₀ (by positivity) hsc (R n))
    exact hbaseX.trans htail
  have hgeom : Tendsto
      (fun n : ℕ => M n * (9 / 25 : ℝ) ^ (R n)) atTop (𝓝 0) := by
    have hMexp : ∀ᶠ n : ℕ in atTop, M n ≤ (Real.exp 1) ^ (R n) := by
      filter_upwards [hRlog] with n hlogn
      have hexp : M n ≤ Real.exp (R n : ℝ) :=
        Real.le_exp_of_log_le hlogn
      have hexp' : Real.exp (R n : ℝ) = Real.exp 1 ^ (R n) :=
        (Real.exp_one_pow (R n)).symm
      exact hexp.trans_eq hexp'
    have hbound : ∀ᶠ n : ℕ in atTop,
        M n * (9 / 25 : ℝ) ^ (R n) ≤
          (Real.exp 1 * (9 / 25 : ℝ)) ^ (R n) := by
      filter_upwards [hMexp] with n hn
      calc
        M n * (9 / 25 : ℝ) ^ (R n) ≤
            (Real.exp 1) ^ (R n) * (9 / 25 : ℝ) ^ (R n) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (Real.exp 1 * (9 / 25 : ℝ)) ^ (R n) := by
          rw [← mul_pow]
    have hbase_lt : Real.exp 1 * (9 / 25 : ℝ) < 1 := by
      nlinarith [Real.exp_one_lt_d9]
    have hgeom' : Tendsto
        (fun n : ℕ => (Real.exp 1 * (9 / 25 : ℝ)) ^ (R n))
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt).comp hR
    have hlow : ∀ᶠ n : ℕ in atTop,
        0 ≤ M n * (9 / 25 : ℝ) ^ (R n) := by
      filter_upwards [] with n
      dsimp [M]
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hgeom' hlow hbound
  have hcarrier : Tendsto
      (fun n : ℕ => ((n * d n : ℕ) : ℝ) * (9 / 25 : ℝ) ^ (R n))
      atTop (𝓝 0) := by
    have hscaled : Tendsto
        (fun n : ℕ => 2 * (M n * (9 / 25 : ℝ) ^ (R n))) atTop (𝓝 0) := by
      simpa using hgeom.const_mul (2 : ℝ)
    have heq : (fun n : ℕ =>
        2 * (M n * (9 / 25 : ℝ) ^ (R n))) =ᶠ[atTop]
        (fun n : ℕ =>
          ((n * d n : ℕ) : ℝ) * (9 / 25 : ℝ) ^ (R n)) := by
      filter_upwards [hN] with n hpar
      dsimp [M]
      rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast
      ring
    exact hscaled.congr' heq
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) *
          doubleLinkFamilyPairingProbability n (d n) (R n) ≤
        ((n * d n : ℕ) : ℝ) * (9 / 25 : ℝ) ^ (R n) := by
    filter_upwards [hprob] with n hp
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d n : ℕ) : ℝ) *
        doubleLinkFamilyPairingProbability n (d n) (R n) := by
    filter_upwards [] with n
    unfold doubleLinkFamilyPairingProbability
    positivity
  have hfamily : Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) *
          doubleLinkFamilyPairingProbability n (d n) (R n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hcarrier hlower hupper
  simpa [R] using hfamily

end
end
end Games.FeigeKilian
