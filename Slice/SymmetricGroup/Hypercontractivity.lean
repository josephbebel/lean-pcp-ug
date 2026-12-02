import UniqueGames.RichGames.Transport

/-!
# Hypercontractivity on `S_n` and on `S_{2n,n}`

Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), §2.2.

This file defines the symmetric-group and two-to-one degree spaces and pseudorandomness
conditions (Definitions 2.7, 2.8, 2.10, 2.11 and Remark 2.12), proves the special cases of
Theorem 2.9 that need no analytic input (one monomial, degree zero, full degree, short prefixes),
and proves the lifting identities that derive Theorem 2.13 from Theorem 2.9.  The theorems
themselves, `hypercontractivity_symmetricGroup` and `hypercontractivity_twoToOne`, are stated in
`Slice.SymmetricGroup.Theorem29`.

Theorem 2.9 is the paper's reference [10], Filmus–Kindler–Lifshitz–Minzer (FKLM),
*Hypercontractivity on the symmetric group* (arXiv:2009.05503), whose §6 we follow.  The
higher-degree, large-dimension comparison between restrictions and coefficients is not yet
proved (`exists_analyticallyGlobal_of_pseudoRandom_large`); the degree-zero, full-degree,
degree-one, degree-two and finite-dimensional cases use separate estimates.

Theorem 2.13 (`hypercontractivity_twoToOne`) is proved in TR19-141 from Theorem 2.9 using the
lifting lemmas here, and we follow that proof:

* `liftMap`: the `2^n`-to-1 surjection `S_{2n} ↠ S_{2n,n}`, `π̃ ↦ halve ∘ π̃⁻¹`;
* `G = F ∘ liftMap` is the "lifting" of `F`;
* the moments of `F` and `G` agree (`avg_liftMap`), because the fibres of `liftMap` all have the
  same size, which is proved without computing that size, by translating one fibre onto another;
* `G` has degree `2d` (`liftFun_mem_permDegreeLE`), because the lift of a degree-`k` monomial is
  the sum of the `2^k` monomials obtained by ordering each pair;
* `G` is `ε`-pseudo-random (`isPseudoRandomPerm_liftFun`), via Remark 2.12(2)/(3).

On the constant: Theorem 2.9 at degree `2d` gives `2^{40·(2d)²} = 2^{160 d²}`, exactly the
constant Theorem 2.13 states; and its hypothesis `2d ≤ 2n` is `d ≤ n`, weaker than the
`2d ≤ n` that `hypercontractivity_twoToOne` assumes.
-/

namespace Slice.SymmetricGroup
open UniqueGames.RichGames

open Finset
open scoped BigOperators

noncomputable section

/-! ## Hypercontractivity on `S_n` (`TR19-141` §2.2) -/

/-- The paper's `[n]_k`: ordered `k`-tuples of distinct elements of `[n]`. -/
def OrderedTuple (k n : ℕ) : Type := {S : Fin k → Fin n // Function.Injective S}

instance orderedTupleFintype (k n : ℕ) : Fintype (OrderedTuple k n) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter (fun S : Fin k → Fin n => Function.Injective S))
    (by simp)

/-- The "monomial" `1_{π(S) = T}` on `S_n` (`TR19-141` Definition 2.7). -/
def permMonomial {k n : ℕ} (S T : OrderedTuple k n) : Equiv.Perm (Fin n) → ℝ :=
  fun π => if ∀ a, π (S.1 a) = T.1 a then 1 else 0

/-- Add an unused source value at the front of an ordered tuple. -/
def orderedTupleCons {k n : ℕ} (S : OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) : OrderedTuple (k + 1) n :=
  ⟨Fin.cons i.1 S.1, Fin.cons_injective_of_injective (by
    intro hi
    rcases hi with ⟨a, ha⟩
    apply i.2
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨a, ha⟩) S.2⟩

/-- Concatenate two ordered tuples whose value ranges are disjoint. -/
def orderedTupleAppend {p q n : ℕ} (R : OrderedTuple p n) (T : OrderedTuple q n)
    (hRT : ∀ a b, R.1 a ≠ T.1 b) : OrderedTuple (p + q) n :=
  ⟨Fin.append R.1 T.1, (Fin.append_injective_iff).2 ⟨R.2, T.2, hRT⟩⟩

/-- Transport an ordered tuple across an equality of its index lengths. -/
def orderedTupleCast {p q n : ℕ} (h : p = q) (S : OrderedTuple p n) : OrderedTuple q n :=
  ⟨S.1 ∘ Fin.cast h.symm, S.2.comp (Fin.cast_injective h.symm)⟩

theorem orderedTupleAppend_assoc {p q r n : ℕ}
    (R : OrderedTuple p n) (S : OrderedTuple q n) (T : OrderedTuple r n)
    (hRS : ∀ a b, R.1 a ≠ S.1 b)
    (hRST : ∀ a b, (orderedTupleAppend R S hRS).1 a ≠ T.1 b)
    (hST : ∀ a b, S.1 a ≠ T.1 b)
    (hRST' : ∀ a b, R.1 a ≠ (orderedTupleAppend S T hST).1 b) :
    orderedTupleAppend (orderedTupleAppend R S hRS) T hRST =
      orderedTupleCast (by omega)
        (orderedTupleAppend R (orderedTupleAppend S T hST) hRST') := by
  apply Subtype.ext
  funext x
  simp only [orderedTupleAppend, orderedTupleCast, Function.comp_apply]
  have hassoc := congrFun (Fin.append_assoc R.1 S.1 T.1) x
  simpa using hassoc

/-- Delete the first coordinate of a full target tuple. -/
def orderedTupleTail {k n : ℕ} (T : OrderedTuple (k + 1) n) : OrderedTuple k n :=
  ⟨T.1 ∘ Fin.succ, T.2.comp (Fin.succ_injective k)⟩

/-- The first coordinate of a full tuple, viewed as an unused value for its tail. -/
def orderedTupleConsHead {k n : ℕ} (T : OrderedTuple (k + 1) n) :
    {i : Fin n // i ∉ Finset.univ.image (orderedTupleTail T).1} :=
  ⟨T.1 0, by
    intro h
    obtain ⟨a, ha⟩ := Finset.mem_image.mp h
    have hval : T.1 (Fin.succ a) = T.1 0 := by
      simpa [orderedTupleTail, Function.comp_apply] using ha
    exact (Fin.succ_ne_zero a) (T.2 hval)⟩

@[simp] theorem orderedTupleTail_cons {k n : ℕ} (S : OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) :
    orderedTupleTail (orderedTupleCons S i) = S := by
  apply Subtype.ext
  funext a
  rfl

theorem orderedTupleCons_tail_head {k n : ℕ} (T : OrderedTuple (k + 1) n) :
    orderedTupleCons (orderedTupleTail T) (orderedTupleConsHead T) = T := by
  apply Subtype.ext
  funext a
  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
  · rfl
  · rfl

/-- The finite reindex used in the source-side normalized-representation construction. -/
def orderedTupleConsEquiv {k n : ℕ} :
    (Σ S : OrderedTuple k n,
      {i : Fin n // i ∉ Finset.univ.image S.1}) ≃ OrderedTuple (k + 1) n where
  toFun x := orderedTupleCons x.1 x.2
  invFun T := ⟨orderedTupleTail T, orderedTupleConsHead T⟩
  left_inv := by
    intro x
    cases x with
    | mk S i =>
      have hS : orderedTupleTail (orderedTupleCons S i) = S :=
        orderedTupleTail_cons S i
      cases hS
      apply Sigma.ext
      · rfl
      · exact HEq.rfl
  right_inv := by
    intro T
    exact orderedTupleCons_tail_head T

/-- Ordered `(t+1)`-tuples avoiding `I` split as a `t`-tuple avoiding `I` together with an unused
first value outside `I`. -/
def orderedTupleOutsideConsEquiv {t n : ℕ} (I : Finset (Fin n)) :
    {P : OrderedTuple (t + 1) n // ∀ a, P.1 a ∉ I} ≃
      (Σ S : {S : OrderedTuple t n // ∀ a, S.1 a ∉ I},
        {i : Fin n // i ∉ Finset.univ.image S.1.1 ∧ i ∉ I}) :=
  { toFun := fun P =>
      ⟨⟨orderedTupleTail P.1, by
          intro a
          exact P.2 (Fin.succ a)⟩,
        ⟨orderedTupleConsHead P.1,
          ⟨orderedTupleConsHead P.1 |>.2,
            P.2 0⟩⟩⟩
    invFun := fun x =>
      ⟨orderedTupleCons x.1.1
          ⟨x.2.1, x.2.2.1⟩,
        by
          intro a
          obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
          · exact x.2.2.2
          · exact x.1.2 a⟩
    left_inv := by
      intro P
      apply Subtype.ext
      change orderedTupleCons (orderedTupleTail P.1) (orderedTupleConsHead P.1) = P.1
      exact orderedTupleCons_tail_head P.1
    right_inv := by
      rintro ⟨S, i⟩
      dsimp
      apply Sigma.ext
      · apply Subtype.ext
        exact orderedTupleTail_cons S.1 ⟨i.1, i.2.1⟩
      · exact HEq.rfl }

/-- Ordered `(t+1)`-tuples with values in `I` and outside the range of `R` split as a `t`-tuple of
the same kind together with an unused first value in `I` outside the range of `R`. -/
def orderedTupleInsideConsEquiv {t p n : ℕ} (I : Finset (Fin n))
    (R : OrderedTuple p n) :
    {P : OrderedTuple (t + 1) n //
      ∀ a, P.1 a ∈ I ∧ P.1 a ∉ Finset.univ.image R.1} ≃
      (Σ S : {S : OrderedTuple t n //
          ∀ a, S.1 a ∈ I ∧ S.1 a ∉ Finset.univ.image R.1},
        {i : Fin n //
          i ∉ Finset.univ.image S.1.1 ∧ i ∈ I ∧
            i ∉ Finset.univ.image R.1}) :=
  { toFun := fun P =>
      ⟨⟨orderedTupleTail P.1, by
          intro a
          exact P.2 (Fin.succ a)⟩,
        ⟨orderedTupleConsHead P.1,
          ⟨orderedTupleConsHead P.1 |>.2,
            ⟨P.2 0 |>.1, P.2 0 |>.2⟩⟩⟩⟩
    invFun := fun x =>
      ⟨orderedTupleCons x.1.1
          ⟨x.2.1, x.2.2.1⟩,
        by
          intro a
          obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
          · exact x.2.2.2
          · exact x.1.2 a⟩
    left_inv := by
      intro P
      apply Subtype.ext
      change orderedTupleCons (orderedTupleTail P.1) (orderedTupleConsHead P.1) = P.1
      exact orderedTupleCons_tail_head P.1
    right_inv := by
      rintro ⟨S, i⟩
      dsimp
      apply Sigma.ext
      · apply Subtype.ext
        exact orderedTupleTail_cons S.1 ⟨i.1, i.2.1⟩
      · exact HEq.rfl }

theorem sum_orderedTupleOutside_cons_eq {t n : ℕ} (I : Finset (Fin n))
    (f : OrderedTuple (t + 1) n → ℝ) :
    (∑ P : {P : OrderedTuple (t + 1) n // ∀ a, P.1 a ∉ I}, f P.1) =
      ∑ x : (Σ S : {S : OrderedTuple t n // ∀ a, S.1 a ∉ I},
        {i : Fin n // i ∉ Finset.univ.image S.1.1 ∧ i ∉ I}),
        f (orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩) := by
  symm
  apply Fintype.sum_equiv (orderedTupleOutsideConsEquiv I).symm
  intro x
  rfl

theorem sum_orderedTupleInside_cons_eq {t p n : ℕ} (I : Finset (Fin n))
    (R : OrderedTuple p n) (f : OrderedTuple (t + 1) n → ℝ) :
    (∑ P : {P : OrderedTuple (t + 1) n //
        ∀ a, P.1 a ∈ I ∧ P.1 a ∉ Finset.univ.image R.1}, f P.1) =
      ∑ x : (Σ S : {S : OrderedTuple t n //
          ∀ a, S.1 a ∈ I ∧ S.1 a ∉ Finset.univ.image R.1},
        {i : Fin n //
          i ∉ Finset.univ.image S.1.1 ∧ i ∈ I ∧
            i ∉ Finset.univ.image R.1}),
        f (orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩) := by
  symm
  apply Fintype.sum_equiv (orderedTupleInsideConsEquiv I R).symm
  intro x
  rfl

/-- The ordered `1`-tuple `(i)`. -/
def orderedTupleSingleton {n : ℕ} (i : Fin n) : OrderedTuple 1 n :=
  ⟨fun _ => i, by
    intro a b h
    exact Subsingleton.elim _ _⟩

/-- The ordered `(1+u)`-tuple `(i, U)`, for `i` not among the values of `U`. -/
def orderedTupleSingletonAppend {u n : ℕ} (i : Fin n) (U : OrderedTuple u n)
    (hi : i ∉ Finset.univ.image U.1) :
    OrderedTuple (1 + u) n :=
  orderedTupleAppend (orderedTupleSingleton i) U (by
    intro a b h
    apply hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨b, h.symm⟩)

theorem orderedTupleSingletonAppend_cast_eq_cons {u n : ℕ} (i : Fin n) (U : OrderedTuple u n)
    (hi : i ∉ Finset.univ.image U.1) :
    orderedTupleCast (by omega) (orderedTupleSingletonAppend i U hi) =
      orderedTupleCons U ⟨i, hi⟩ := by
  apply Subtype.ext
  funext x
  obtain rfl | ⟨x, rfl⟩ := Fin.eq_zero_or_eq_succ x
  · change Fin.append (fun _ => i) U.1 (0 : Fin (1 + u)) = i
    rfl
  · have h : 1 + u = u + 1 := by omega
    change Fin.append (fun _ => i) U.1 (Fin.cast h.symm x.succ) = U.1 x
    have hcast : Fin.cast h.symm x.succ = Fin.natAdd 1 x := by
      apply Fin.ext
      simp [Fin.cast, Fin.natAdd]
      omega
    rw [hcast]
    exact Fin.append_right (fun _ => i) U.1 x

theorem orderedTupleAppendConsAssoc {p u n : ℕ} (R : OrderedTuple p n)
    (U : OrderedTuple u n) (i : Fin n)
    (hiR : i ∉ Finset.univ.image R.1)
    (hiU : i ∉ Finset.univ.image U.1)
    (hRcons : ∀ a b, R.1 a ≠ (orderedTupleCons U ⟨i, hiU⟩).1 b)
    (hRsingleU : ∀ a b,
      (orderedTupleAppend R (orderedTupleSingleton i) (by
        intro a b h
        apply hiR
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨a, h⟩)).1 a ≠ U.1 b)
    (hRconsU : ∀ a b, R.1 a ≠
      (orderedTupleAppend (orderedTupleSingleton i) U (by
        intro a b h
        apply hiU
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨b, h.symm⟩)).1 b) :
    orderedTupleAppend R (orderedTupleCons U ⟨i, hiU⟩) hRcons =
      orderedTupleCast (by omega)
        (orderedTupleAppend
          (orderedTupleAppend R (orderedTupleSingleton i) (by
            intro a b h
            apply hiR
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨a, h⟩)) U hRsingleU) := by
  let hRsingle : ∀ a b, R.1 a ≠ (orderedTupleSingleton i).1 b := by
    intro a b h
    apply hiR
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨a, h⟩
  let hsingleU : ∀ a b, (orderedTupleSingleton i).1 a ≠ U.1 b := by
    intro a b h
    apply hiU
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨b, h.symm⟩
  have hassoc := orderedTupleAppend_assoc R (orderedTupleSingleton i) U
    hRsingle hRsingleU hsingleU hRconsU
  have hcons := orderedTupleSingletonAppend_cast_eq_cons i U hiU
  apply Subtype.ext
  funext x
  simp only [orderedTupleAppend, orderedTupleCast, Function.comp_apply]
  have hconsVal := congrArg (fun T : OrderedTuple (u + 1) n => T.1) hcons
  rw [← hconsVal]
  simp only [orderedTupleCast, orderedTupleSingletonAppend, orderedTupleAppend]
  refine Fin.addCases ?_ ?_ x
  · intro x
    have hidx : Fin.cast (by omega : (p + (u + 1)) = ((p + 1) + u))
        (Fin.castAdd (u + 1) x) = Fin.castAdd u (Fin.castAdd 1 x) := by
      apply Fin.ext
      simp [Fin.cast, Fin.castAdd]
    rw [hidx]
    simp only [Fin.append_left]
  · intro x
    obtain rfl | ⟨x, rfl⟩ := Fin.eq_zero_or_eq_succ x
    · have hidx : Fin.cast (by omega : (p + (u + 1)) = ((p + 1) + u))
          (Fin.natAdd p (0 : Fin (u + 1))) = Fin.castAdd u (Fin.last p) := by
        apply Fin.ext
        simp [Fin.cast, Fin.castAdd, Fin.natAdd, Fin.last]
      rw [hidx]
      rw [Fin.append_right]
      have hidx' : Fin.cast (by omega : (u + 1) = (1 + u)) (0 : Fin (u + 1)) =
          (0 : Fin (1 + u)) := by
        apply Fin.ext
        simp [Fin.cast]
      change @Fin.append 1 u (Fin n) ((orderedTupleSingleton i).1) (U.1)
            (Fin.cast _ (0 : Fin (u + 1))) =
        @Fin.append (p + 1) u (Fin n)
          (Fin.append (R.1) ((orderedTupleSingleton i).1)) (U.1)
          (Fin.castAdd u (Fin.last p))
      rw [hidx']
      change @Fin.append 1 u (Fin n) ((orderedTupleSingleton i).1) (U.1)
            (Fin.castAdd u (0 : Fin 1)) =
        @Fin.append (p + 1) u (Fin n)
          (Fin.append (R.1) ((orderedTupleSingleton i).1)) (U.1)
          (Fin.castAdd u (Fin.last p))
      simp only [Fin.append_left]
      have hlast : Fin.last p = Fin.natAdd p (0 : Fin 1) := by
        apply Fin.ext
        rfl
      rw [hlast, Fin.append_right]
    · have hidx : Fin.cast (by omega : (p + (u + 1)) = ((p + 1) + u))
          (Fin.natAdd p x.succ) = Fin.natAdd (p + 1) x := by
        apply Fin.ext
        simp [Fin.cast,  Fin.natAdd]
        omega
      rw [hidx]
      rw [Fin.append_right]
      have hidx' : Fin.cast (by omega : (u + 1) = (1 + u)) x.succ =
          Fin.natAdd 1 x := by
        apply Fin.ext
        simp [Fin.cast, Fin.natAdd]
        omega
      change @Fin.append 1 u (Fin n) ((orderedTupleSingleton i).1) (U.1)
            (Fin.cast _ x.succ) = _
      rw [hidx']
      simp only [Fin.append_right]

/-- Concatenate two ordered tuples with disjoint value ranges, with the length written as `r`. -/
def orderedTupleAppendAt {p q r n : ℕ} (h : p + q = r)
    (R : OrderedTuple p n) (T : OrderedTuple q n)
    (hRT : ∀ a b, R.1 a ≠ T.1 b) : OrderedTuple r n :=
  orderedTupleCast h (orderedTupleAppend R T hRT)

/-- The ordered tuple `(R, i, U)`, for disjoint `R`, `U` and a value `i` used by neither. -/
def orderedTupleContext {p q n : ℕ} (R : OrderedTuple p n) (U : OrderedTuple q n)
    (hRU : ∀ a b, R.1 a ≠ U.1 b)
    (i : {i : Fin n // i ∉ Finset.univ.image R.1 ∧
      i ∉ Finset.univ.image U.1}) : OrderedTuple (p + 1 + q) n :=
  orderedTupleAppend
    (orderedTupleAppend R (orderedTupleSingleton i.1) (by
      intro a b h
      exact i.2.1 (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨a, h⟩)))
    U (by
      intro a b h
      revert h
      refine Fin.addCases ?_ ?_ a
      · intro a h
        exact hRU a b (by
          simpa only [orderedTupleAppend, Fin.append_left] using h)
      · intro a h
        exact i.2.2 (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨b, by
            simpa only [orderedTupleAppend, orderedTupleSingleton, Fin.append_right]
              using h.symm⟩))

/-- `orderedTupleContext` with its length written as `r`. -/
def orderedTupleContextAt {p q r n : ℕ} (h : p + 1 + q = r)
    (R : OrderedTuple p n) (U : OrderedTuple q n)
    (hRU : ∀ a b, R.1 a ≠ U.1 b)
    (i : {i : Fin n // i ∉ Finset.univ.image R.1 ∧
      i ∉ Finset.univ.image U.1}) : OrderedTuple r n :=
  orderedTupleCast h (orderedTupleContext R U hRU i)

theorem orderedTupleAppendAtConsAssoc {p q r n : ℕ}
    (h1 : p + (q + 1) = r) (h2 : (p + 1) + q = r)
    (R : OrderedTuple p n) (U : OrderedTuple q n) (i : Fin n)
    (hiR : i ∉ Finset.univ.image R.1)
    (hRU : ∀ a b, R.1 a ≠ U.1 b)
    (hiU : i ∉ Finset.univ.image U.1)
    (hRcons : ∀ a b, R.1 a ≠ (orderedTupleCons U ⟨i, hiU⟩).1 b)
    (hRsingleU : ∀ a b,
      (orderedTupleAppend R (orderedTupleSingleton i) (by
        intro a b h
        exact hiR (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨a, h⟩))).1 a ≠ U.1 b)
    (hRconsU : ∀ a b, R.1 a ≠
      (orderedTupleAppend (orderedTupleSingleton i) U (by
        intro a b h
        exact hiU (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨b, h.symm⟩))).1 b) :
    orderedTupleAppendAt h1 R (orderedTupleCons U ⟨i, hiU⟩) hRcons =
      orderedTupleContextAt h2 R U hRU ⟨i, hiR, hiU⟩ := by
  have hassoc := orderedTupleAppendConsAssoc R U i hiR hiU hRcons hRsingleU hRconsU
  have hcast := congrArg
    (fun Q : OrderedTuple (p + (q + 1)) n => orderedTupleCast h1 Q) hassoc
  apply Subtype.ext
  have hval := congrArg (fun Q : OrderedTuple r n => Q.1) hcast
  funext x
  have hx := congrFun hval x
  simpa [orderedTupleAppendAt, orderedTupleContextAt, orderedTupleContext,
    orderedTupleCast, Function.comp_apply] using hx

theorem sum_orderedTupleContext_partition {p q n : ℕ}
    (R : OrderedTuple p n) (U : OrderedTuple q n) (I : Finset (Fin n))
    (hRI : Finset.univ.image R.1 ⊆ I)
    (g : {i : Fin n // i ∉ Finset.univ.image R.1 ∧
      i ∉ Finset.univ.image U.1} → ℝ)
    (hzero : (∑ i, g i) = 0) :
    (∑ i : {i : Fin n // i ∉ I ∧ i ∉ Finset.univ.image U.1},
      g ⟨i.1, by
        intro hiR
        exact i.2.1 (hRI hiR),
        i.2.2⟩) =
      -(∑ i : {i : Fin n // i ∈ I ∧
          i ∉ Finset.univ.image R.1 ∧ i ∉ Finset.univ.image U.1},
        g ⟨i.1, ⟨i.2.2.1, i.2.2.2⟩⟩) := by
  let V := {i : Fin n // i ∉ Finset.univ.image R.1 ∧
    i ∉ Finset.univ.image U.1}
  let hpartition :
      (∑ i : {i : V // (i : Fin n) ∈ I}, g i) =
        -(∑ i : {i : V // (i : Fin n) ∉ I}, g i) :=
    by
      have hsplit :
          (∑ i : {i : V // (i : Fin n) ∈ I}, g i) +
              (∑ i : {i : V // (i : Fin n) ∉ I}, g i) =
            ∑ i : V, g i := by
        exact Fintype.sum_subtype_add_sum_subtype
          (p := fun i : V => (i : Fin n) ∈ I) (f := g)
      rw [hzero] at hsplit
      linarith
  let eout :
      {i : V // (i : Fin n) ∉ I} ≃
        {i : Fin n // i ∉ I ∧ i ∉ Finset.univ.image U.1} :=
    { toFun := fun i => ⟨i.1.1, ⟨i.2, i.1.2.2⟩⟩
      invFun := fun i =>
        let v : V := ⟨i.1, ⟨by
          intro hiR
          exact i.2.1 (hRI hiR), i.2.2⟩⟩
        ⟨v, i.2.1⟩
      left_inv := by
        intro i
        apply Subtype.ext
        rfl
      right_inv := by
        intro i
        apply Subtype.ext
        rfl }
  let ein :
      {i : V // (i : Fin n) ∈ I} ≃
        {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1 ∧
          i ∉ Finset.univ.image U.1} :=
    { toFun := fun i => ⟨i.1.1, ⟨i.2, i.1.2.1, i.1.2.2⟩⟩
      invFun := fun i => ⟨⟨i.1, ⟨i.2.2.1, i.2.2.2⟩⟩, i.2.1⟩
      left_inv := by
        intro i
        apply Subtype.ext
        rfl
      right_inv := by
        intro i
        apply Subtype.ext
        rfl }
  have hsumout :
      (∑ i : {i : V // (i : Fin n) ∉ I}, g i) =
        ∑ i : {i : Fin n // i ∉ I ∧ i ∉ Finset.univ.image U.1},
          g ⟨i.1, by
            intro hiR
            exact i.2.1 (hRI hiR),
            i.2.2⟩ := by
    apply Fintype.sum_equiv eout
    intro i
    rfl
  have hsumin :
      (∑ i : {i : V // (i : Fin n) ∈ I}, g i) =
        ∑ i : {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1 ∧
          i ∉ Finset.univ.image U.1},
          g ⟨i.1, ⟨i.2.2.1, i.2.2.2⟩⟩ := by
    apply Fintype.sum_equiv ein
    intro i
    rfl
  rw [hsumin, hsumout] at hpartition
  linarith


/-- Reindex the coordinates of an ordered tuple by a permutation. -/
def orderedTupleReindex {k n : ℕ} (σ : Equiv.Perm (Fin k)) (S : OrderedTuple k n) :
    OrderedTuple k n :=
  ⟨S.1 ∘ σ, S.2.comp σ.injective⟩

/-- Insert an unused source value at an arbitrary coordinate of an ordered tuple. -/
def orderedTupleInsertAt {k n : ℕ} (r : Fin (k + 1)) (S : OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) : OrderedTuple (k + 1) n :=
  orderedTupleReindex r.cycleRange (orderedTupleCons S i)

theorem permMonomial_reindex {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (S T : OrderedTuple k n) :
    permMonomial (orderedTupleReindex σ S) (orderedTupleReindex σ T) =
      permMonomial S T := by
  funext π
  unfold permMonomial orderedTupleReindex
  by_cases h : ∀ a, π (S.1 a) = T.1 a
  · rw [ite_eq_left h, ite_eq_left]
    intro a
    simpa [Function.comp_apply] using h (σ a)
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    apply h
    intro a
    have ha := h' (σ.symm a)
    simpa [Function.comp_apply] using ha

/-- Reindexing the coordinates of an ordered tuple is a finite equivalence. -/
def orderedTupleReindexEquiv {k n : ℕ} (σ : Equiv.Perm (Fin k)) :
    OrderedTuple k n ≃ OrderedTuple k n where
  toFun := orderedTupleReindex σ
  invFun := orderedTupleReindex σ.symm
  left_inv := by
    intro S
    apply Subtype.ext
    funext a
    simp [orderedTupleReindex, Function.comp_apply]
  right_inv := by
    intro S
    apply Subtype.ext
    funext a
    simp [orderedTupleReindex, Function.comp_apply]

/-! The coefficient representation used in the direct approach. -/

/-- The paper's coefficient expansion in the degree-`k` monomials. -/
def coefficientRepresentation {k n : ℕ}
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    Equiv.Perm (Fin n) → ℝ :=
  fun π => ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
    a S T * permMonomial S T π

/-- The coefficient array obtained by the paper's simultaneous coordinate reindexing
`a'(S, T) = a(S ∘ σ, T ∘ σ)`. -/
def coordinateReindexCoefficient {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    OrderedTuple k n → OrderedTuple k n → ℝ :=
  fun S T => a (orderedTupleReindex σ S) (orderedTupleReindex σ T)

/-- The simultaneous coordinate action changes the coefficient list but not the represented
function. -/
theorem coefficientRepresentation_coordinateReindex_eq {k n : ℕ}
    (σ : Equiv.Perm (Fin k))
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    coefficientRepresentation (coordinateReindexCoefficient σ a) =
      coefficientRepresentation a := by
  funext π
  unfold coefficientRepresentation coordinateReindexCoefficient
  calc
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        a (orderedTupleReindex σ S) (orderedTupleReindex σ T) *
          permMonomial S T π) =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        a (orderedTupleReindex σ S) (orderedTupleReindex σ T) *
          permMonomial (orderedTupleReindex σ S) (orderedTupleReindex σ T) π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      refine Finset.sum_congr rfl ?_
      intro T hT
      exact congrArg (fun x => a (orderedTupleReindex σ S) (orderedTupleReindex σ T) * x)
        (congrFun (permMonomial_reindex σ S T) π).symm
    _ = ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        a (orderedTupleReindex σ S) T *
          permMonomial (orderedTupleReindex σ S) T π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      exact Fintype.sum_equiv (orderedTupleReindexEquiv σ) _ _ (fun T => rfl)
    _ = ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        a S T * permMonomial S T π := by
      exact Fintype.sum_equiv (orderedTupleReindexEquiv σ) _ _ (fun S => rfl)

/-- Coordinate symmetry of a coefficient array in the direct approach. -/
def IsCoordinateSymmetric {k n : ℕ}
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin k), ∀ S T,
    a (orderedTupleReindex σ S) (orderedTupleReindex σ T) = a S T

/-- The coefficient array obtained by the paper's final symmetrization. -/
def coordinateSymmetrize {k n : ℕ}
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    OrderedTuple k n → OrderedTuple k n → ℝ :=
  fun S T => ∑ σ : Equiv.Perm (Fin k),
    a (orderedTupleReindex σ S) (orderedTupleReindex σ T)

theorem orderedTupleReindex_comp {k n : ℕ} (σ τ : Equiv.Perm (Fin k))
    (S : OrderedTuple k n) :
    orderedTupleReindex σ (orderedTupleReindex τ S) =
      orderedTupleReindex (τ * σ) S := by
  apply Subtype.ext
  funext a
  simp [orderedTupleReindex, Function.comp_apply]

/-- Delete an arbitrary coordinate from an ordered tuple. -/
def orderedTupleRemoveAt {k n : ℕ} (r : Fin (k + 1))
    (T : OrderedTuple (k + 1) n) : OrderedTuple k n :=
  ⟨T.1 ∘ r.succAbove, T.2.comp Fin.succAbove_right_injective⟩

theorem orderedTupleTail_reindex_cycleRange_symm_eq_removeAt {k n : ℕ}
    (r : Fin (k + 1)) (T : OrderedTuple (k + 1) n) :
    orderedTupleTail (orderedTupleReindex r.cycleRange.symm T) =
      orderedTupleRemoveAt r T := by
  apply Subtype.ext
  funext a
  simp [orderedTupleTail, orderedTupleReindex, orderedTupleRemoveAt,
    Function.comp_apply, Fin.cycleRange_symm_succ]

theorem orderedTupleInsertAt_removeAt_self {k n : ℕ} (r : Fin (k + 1))
    (P : OrderedTuple (k + 1) n) :
    orderedTupleInsertAt r (orderedTupleRemoveAt r P)
        ⟨P.1 r, by
          intro h
          obtain ⟨a, ha⟩ := Finset.mem_image.mp h
          apply (Fin.succAbove_ne r a).elim
          apply P.2
          simpa [orderedTupleRemoveAt, Function.comp_apply] using ha⟩ = P := by
  let P' := orderedTupleReindex r.cycleRange.symm P
  have htail : orderedTupleTail P' = orderedTupleRemoveAt r P := by
    simpa [P'] using orderedTupleTail_reindex_cycleRange_symm_eq_removeAt r P
  have hhead : P'.1 0 = P.1 r := by
    simp [P', orderedTupleReindex, Function.comp_apply, Fin.cycleRange_symm_zero]
  have hcons : orderedTupleCons (orderedTupleRemoveAt r P)
      ⟨P.1 r, by
        intro h
        obtain ⟨a, ha⟩ := Finset.mem_image.mp h
        apply (Fin.succAbove_ne r a).elim
        apply P.2
        simpa [orderedTupleRemoveAt, Function.comp_apply] using ha⟩ = P' := by
    apply Subtype.ext
    funext a
    obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
    · simp [orderedTupleCons, hhead]
    · have htail_a := congrArg (fun Q : OrderedTuple k n => Q.1 a) htail
      simpa [orderedTupleTail, orderedTupleCons, Function.comp_apply] using htail_a.symm
  simp only [orderedTupleInsertAt]
  rw [hcons]
  apply Subtype.ext
  funext a
  simp [P', orderedTupleReindex, Function.comp_apply]

/-- Replace coordinate `r` of an ordered tuple by a value unused by the other coordinates, keeping
the remaining coordinates in their original order.  This is the full-tuple form of the paper's
source coefficient update. -/
def orderedTupleReplaceAt {k n : ℕ} (r : Fin (k + 1))
    (P : OrderedTuple (k + 1) n)
    (i : {i : Fin n // i ∉ Finset.univ.image (orderedTupleRemoveAt r P).1}) :
    OrderedTuple (k + 1) n :=
  ⟨Function.update P.1 r i.1, by
    intro x y hxy
    by_cases hxr : x = r
    · subst x
      by_cases hyr : y = r
      · exact hyr.symm
      · have hiy : i.1 = P.1 y := by
          simpa [Function.update_self, Function.update_of_ne hyr] using hxy
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hyr
        apply (i.2 (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨z, ?_⟩
          simpa [orderedTupleRemoveAt, Function.comp_apply, hz] using hiy.symm)).elim
    · by_cases hyr : y = r
      · subst y
        have hiy : P.1 x = i.1 := by
          simpa [Function.update_of_ne hxr, Function.update_self] using hxy
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hxr
        apply (i.2 (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨z, ?_⟩
          simpa [orderedTupleRemoveAt, Function.comp_apply, hz] using hiy)).elim
      · apply P.2
        simpa [Function.update_of_ne hxr, Function.update_of_ne hyr] using hxy⟩

theorem orderedTupleReplaceAt_reindex {k n : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (r : Fin (k + 1)) (P : OrderedTuple (k + 1) n)
    (i : {i : Fin n // i ∉ Finset.univ.image (orderedTupleRemoveAt (σ r) P).1}) :
    orderedTupleReplaceAt r (orderedTupleReindex σ P)
        ⟨i.1, by
          intro h
          obtain ⟨a, ha⟩ := Finset.mem_image.mp h
          obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (by
            intro heq
            apply Fin.succAbove_ne r a
            exact σ.injective heq)
          apply i.2
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨b, ?_⟩
          have ha' : P.1 (σ (r.succAbove a)) = i.1 := by
            simpa [orderedTupleRemoveAt, orderedTupleReindex, Function.comp_apply] using ha
          rw [← hb] at ha'
          simpa [orderedTupleRemoveAt, Function.comp_apply] using ha'⟩ =
      orderedTupleReindex σ (orderedTupleReplaceAt (σ r) P i) := by
  apply Subtype.ext
  funext a
  change Function.update (P.1 ∘ σ) r i.1 a =
    Function.update P.1 (σ r) i.1 (σ a)
  rw [Function.update_apply_of_injective P.1 σ.injective r i.1 a]
  rfl

/-- Reindexing a tuple by `σ` matches the values unused by `P` off coordinate `σ r` with the values
unused by `P ∘ σ` off coordinate `r`. -/
def orderedTupleUnusedReindex {k n : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (r : Fin (k + 1)) (P : OrderedTuple (k + 1) n) :
    {i : Fin n // i ∉ Finset.univ.image (orderedTupleRemoveAt (σ r) P).1} ≃
      {i : Fin n // i ∉ Finset.univ.image
        (orderedTupleRemoveAt r (orderedTupleReindex σ P)).1} := by
  let toFun :
      {i : Fin n // i ∉ Finset.univ.image (orderedTupleRemoveAt (σ r) P).1} →
        {i : Fin n // i ∉ Finset.univ.image
          (orderedTupleRemoveAt r (orderedTupleReindex σ P)).1} := by
    intro i
    refine ⟨i.1, ?_⟩
    intro h
    obtain ⟨a, ha⟩ := Finset.mem_image.mp h
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (by
      intro heq
      apply Fin.succAbove_ne r a
      exact σ.injective heq)
    apply i.2
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨b, ?_⟩
    have ha' : P.1 (σ (r.succAbove a)) = i.1 := by
      simpa [orderedTupleRemoveAt, orderedTupleReindex, Function.comp_apply] using ha
    rw [← hb] at ha'
    simpa [orderedTupleRemoveAt, Function.comp_apply] using ha'
  let invFun :
      {i : Fin n // i ∉ Finset.univ.image
        (orderedTupleRemoveAt r (orderedTupleReindex σ P)).1} →
        {i : Fin n // i ∉ Finset.univ.image (orderedTupleRemoveAt (σ r) P).1} := by
    intro i
    refine ⟨i.1, ?_⟩
    intro h
    obtain ⟨b, hb⟩ := Finset.mem_image.mp h
    obtain ⟨a, ha⟩ : ∃ a, r.succAbove a = σ.symm ((σ r).succAbove b) :=
      Fin.exists_succAbove_eq (by
        intro heq
        have hσ := congrArg (fun x : Fin (k + 1) => σ x) heq
        exact (Fin.succAbove_ne (σ r) b) (by
          simpa only [Equiv.apply_symm_apply] using hσ))
    apply i.2
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨a, ?_⟩
    have hb' : P.1 ((σ r).succAbove b) = i.1 := by
      simpa [orderedTupleRemoveAt, Function.comp_apply] using hb
    have hσ := congrArg σ ha
    have hσ' : σ (r.succAbove a) = (σ r).succAbove b := by
      simpa using hσ
    rw [← hσ'] at hb'
    change P.1 (σ (r.succAbove a)) = i.1
    exact hb'
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro i
        dsimp [toFun, invFun]
      right_inv := by
        intro i
        dsimp [toFun, invFun] }

/-- The correction term of the coefficient change in the proof of Lemma 6.2 of FKLM at coordinate
`r`: the average `(n-k)⁻¹ ∑ᵢ a(P[r ↦ i], Q)` over the values `i` unused by the other coordinates
of `P`. -/
def sourceCorrectionAt {k n : ℕ} (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (P Q : OrderedTuple (k + 1) n) : ℝ :=
  (((n - k : ℕ) : ℝ)⁻¹ *
    ∑ i : {i : Fin n // i ∉ Finset.univ.image (orderedTupleRemoveAt r P).1},
      a (orderedTupleReplaceAt r P i) Q)

theorem sourceCorrectionAt_reindex {k n : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (ha : IsCoordinateSymmetric a)
    (P Q : OrderedTuple (k + 1) n) :
    sourceCorrectionAt r a (orderedTupleReindex σ P) (orderedTupleReindex σ Q) =
      sourceCorrectionAt (σ r) a P Q := by
  unfold sourceCorrectionAt
  let e := orderedTupleUnusedReindex σ r P
  have hsum :
      (∑ j : {i : Fin n // i ∉ Finset.univ.image
          (orderedTupleRemoveAt r (orderedTupleReindex σ P)).1},
        a (orderedTupleReplaceAt r (orderedTupleReindex σ P) j)
          (orderedTupleReindex σ Q)) =
        ∑ i : {i : Fin n // i ∉ Finset.univ.image
          (orderedTupleRemoveAt (σ r) P).1},
          a (orderedTupleReplaceAt (σ r) P i) Q := by
    exact Fintype.sum_equiv e.symm _ _ (fun j => by
      have hreplace := orderedTupleReplaceAt_reindex σ r P (e.symm j)
      have he : e (e.symm j) = j := e.apply_symm_apply j
      have hreplace' : orderedTupleReplaceAt r (orderedTupleReindex σ P) j =
          orderedTupleReindex σ (orderedTupleReplaceAt (σ r) P (e.symm j)) := by
        rw [← he]
        exact hreplace
      rw [hreplace']
      exact ha σ (orderedTupleReplaceAt (σ r) P (e.symm j)) Q)
  rw [hsum]

/-- The coefficient change in the proof of Lemma 6.2 of FKLM at source coordinate `r`:
`b(P, Q) = a(P, Q) - sourceCorrectionAt r a P Q`. -/
def sourceNormalizedAt {k n : ℕ} (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (P Q : OrderedTuple (k + 1) n) : ℝ :=
  a P Q - sourceCorrectionAt r a P Q

theorem sourceNormalizedAt_reindex {k n : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (ha : IsCoordinateSymmetric a)
    (P Q : OrderedTuple (k + 1) n) :
    sourceNormalizedAt r a (orderedTupleReindex σ P) (orderedTupleReindex σ Q) =
      sourceNormalizedAt (σ r) a P Q := by
  simp only [sourceNormalizedAt]
  rw [sourceCorrectionAt_reindex σ r a ha P Q]
  rw [ha σ P Q]

/-- If every erased fiber of `f` over `V` has zero sum, restricting the outer variable to
`U = V \ {x}` leaves exactly the fiber at `x`, with a minus sign.

This is the aggregate identity in item 2 of Claim 6.3 of FKLM (the coefficient change at distinct
coordinates).  The leftover fiber at `x` is why that item fails for general coefficients
(`ERRATA.md` E223). -/
theorem sum_eraseFiber_eq_neg_boundary {α : Type} [DecidableEq α]
    (U V : Finset α) (x : α) (hx : x ∉ U) (hV : V = insert x U)
    (f : α → α → ℝ)
    (hzero : ∀ y, y ∈ V → (∑ i ∈ V.erase y, f i y) = 0) :
    (∑ i ∈ U, (∑ j ∈ V.erase i, f i j)) = -(∑ j ∈ U, f x j) := by
  classical
  have hUsub : U ⊆ V := by
    rw [hV]
    exact Finset.subset_insert x U
  have hswap :
      (∑ i ∈ U, (∑ j ∈ V.erase i, f i j)) =
        ∑ j ∈ V, (∑ i ∈ U, if i = j then 0 else f i j) := by
    calc
      (∑ i ∈ U, (∑ j ∈ V.erase i, f i j)) =
          ∑ i ∈ U, (∑ j ∈ V, if i = j then 0 else f i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiV : i ∈ V := hUsub hi
        calc
          (∑ j ∈ V.erase i, f i j) =
              ∑ j ∈ V.erase i, (if i = j then 0 else f i j) := by
                apply Finset.sum_congr rfl
                intro j hj
                have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                have hij : i ≠ j := Ne.symm hji
                simp [hij]
          _ = ∑ j ∈ V, (if i = j then 0 else f i j) := by
                apply Finset.sum_erase
                simp
      _ = ∑ j ∈ V, (∑ i ∈ U, if i = j then 0 else f i j) := by
        rw [Finset.sum_comm]
  have hzero_x : (∑ i ∈ U, f i x) = 0 := by
    have h := hzero x (by rw [hV]; simp)
    rw [hV, Finset.erase_insert hx] at h
    simpa [hx] using h
  have hrest :
      ∀ j ∈ U, (∑ i ∈ U, if i = j then 0 else f i j) = -f x j := by
    intro j hj
    have hjV : j ∈ V := hUsub hj
    have hxj : x ≠ j := by
      intro h
      apply hx
      simpa [h] using hj
    have hzero_j := hzero j hjV
    have hVerase_j : V.erase j = insert x (U.erase j) := by
      rw [hV, Finset.erase_insert_of_ne hxj]
    have hxnoterase : x ∉ U.erase j := by
      intro h
      exact hx (Finset.mem_erase.mp h).2
    rw [hVerase_j, Finset.sum_insert hxnoterase] at hzero_j
    have hsum : (∑ i ∈ U.erase j, f i j) = -f x j := by
      linarith [hzero_j]
    calc
      (∑ i ∈ U, if i = j then 0 else f i j) =
          ∑ i ∈ U.erase j, (if i = j then 0 else f i j) := by
            symm
            apply Finset.sum_erase
            simp
      _ = ∑ i ∈ U.erase j, f i j := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [hne]
      _ = -f x j := hsum
  have hfirst :
      (∑ i ∈ U, if i = x then 0 else f i x) = ∑ i ∈ U, f i x := by
    apply Finset.sum_congr rfl
    intro i hi
    have hix : i ≠ x := by
      intro h
      exact hx (h ▸ hi)
    simp [hix]
  calc
    (∑ i ∈ U, (∑ j ∈ V.erase i, f i j)) =
        ∑ j ∈ V, (∑ i ∈ U, if i = j then 0 else f i j) := hswap
    _ = (∑ i ∈ U, if i = x then 0 else f i x) +
        ∑ j ∈ U, (∑ i ∈ U, if i = j then 0 else f i j) := by
          rw [hV, Finset.sum_insert hx]
    _ = -(∑ j ∈ U, f x j) := by
          rw [hfirst, hzero_x, zero_add]
          calc
            (∑ j ∈ U, (∑ i ∈ U, if i = j then 0 else f i j)) =
                ∑ j ∈ U, (-f x j) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  exact hrest j hj
            _ = -(∑ j ∈ U, f x j) := by
                  rw [Finset.sum_neg_distrib]

theorem coordinateSymmetrize_isCoordinateSymmetric {k n : ℕ}
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    IsCoordinateSymmetric (coordinateSymmetrize a) := by
  intro τ S T
  unfold coordinateSymmetrize
  calc
    (∑ σ : Equiv.Perm (Fin k),
        a (orderedTupleReindex σ (orderedTupleReindex τ S))
          (orderedTupleReindex σ (orderedTupleReindex τ T))) =
      ∑ σ : Equiv.Perm (Fin k),
        a (orderedTupleReindex (τ * σ) S) (orderedTupleReindex (τ * σ) T) := by
      refine Finset.sum_congr rfl ?_
      intro σ hσ
      rw [orderedTupleReindex_comp, orderedTupleReindex_comp]
    _ = ∑ σ : Equiv.Perm (Fin k),
        a (orderedTupleReindex σ S) (orderedTupleReindex σ T) := by
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)

theorem coefficientRepresentation_coordinateSymmetrize_eq {k n : ℕ}
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    coefficientRepresentation (coordinateSymmetrize a) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) • coefficientRepresentation a := by
  funext π
  simp only [coefficientRepresentation, coordinateSymmetrize, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        (∑ σ : Equiv.Perm (Fin k),
          a (orderedTupleReindex σ S) (orderedTupleReindex σ T)) *
          permMonomial S T π) =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        ∑ σ : Equiv.Perm (Fin k),
          a (orderedTupleReindex σ S) (orderedTupleReindex σ T) *
            permMonomial S T π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      refine Finset.sum_congr rfl ?_
      intro T hT
      rw [Finset.sum_mul]
    _ = ∑ σ : Equiv.Perm (Fin k),
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          a (orderedTupleReindex σ S) (orderedTupleReindex σ T) *
            permMonomial S T π := by
      calc
        (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
            ∑ σ : Equiv.Perm (Fin k),
              a (orderedTupleReindex σ S) (orderedTupleReindex σ T) *
                permMonomial S T π) =
            ∑ S : OrderedTuple k n, ∑ σ : Equiv.Perm (Fin k),
              ∑ T : OrderedTuple k n,
                a (orderedTupleReindex σ S) (orderedTupleReindex σ T) *
                  permMonomial S T π := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          rw [Finset.sum_comm]
        _ = ∑ σ : Equiv.Perm (Fin k),
            ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
              a (orderedTupleReindex σ S) (orderedTupleReindex σ T) *
                permMonomial S T π := by
          rw [Finset.sum_comm]
    _ = ∑ σ : Equiv.Perm (Fin k),
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          a S T * permMonomial S T π := by
      refine Finset.sum_congr rfl ?_
      intro σ hσ
      exact congrFun (coefficientRepresentation_coordinateReindex_eq σ a) π
    _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) *
        (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          a S T * permMonomial S T π) := by
      simp

/-- Summing the monomial over an unused first source value: exactly one unused value can map to
the remaining prescribed target value.  This is the normalizing relation behind normalized
representations. -/
theorem permMonomial_sum_orderedTupleCons_eq {k n : ℕ} (S : OrderedTuple k n)
    (T : OrderedTuple (k + 1) n) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      permMonomial (orderedTupleCons S i) T) = permMonomial S (orderedTupleTail T) := by
  classical
  funext π
  unfold permMonomial
  simp only [Finset.sum_apply]
  change
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      if ∀ a : Fin (k + 1),
          π ((Fin.cons i.1 S.1 : Fin (k + 1) → Fin n) a) = T.1 a then 1 else 0) =
      (if ∀ a : Fin k, π (S.1 a) = T.1 (Fin.succ a) then 1 else 0)
  by_cases hbase : ∀ a : Fin k, π (S.1 a) = T.1 (Fin.succ a)
  · let i₀ : Fin n := π.symm (T.1 0)
    have hi₀ : i₀ ∉ Finset.univ.image S.1 := by
      intro hi
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
      obtain ⟨a, ha⟩ := hi
      have hπ : π (S.1 a) = T.1 0 := by
        rw [ha]
        simp [i₀]
      exact (Fin.succ_ne_zero a) (T.2 ((hbase a).symm.trans hπ))
    let i₀' : {i : Fin n // i ∉ Finset.univ.image S.1} := ⟨i₀, hi₀⟩
    have hfilter :
        (Finset.univ.filter fun i : {i : Fin n // i ∉ Finset.univ.image S.1} =>
          ∀ a : Fin (k + 1),
            π ((Fin.cons i.1 S.1 : Fin (k + 1) → Fin n) a) = T.1 a) = {i₀'} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      constructor
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a
        obtain rfl | ⟨a, ha⟩ := Fin.eq_zero_or_eq_succ a
        · simp [i₀', i₀]
        · rw [ha]
          simpa using hbase a
      · intro i hi
        have hzero := (Finset.mem_filter.1 hi).2 0
        apply Subtype.ext
        apply π.injective
        have hzero' : π i.1 = T.1 0 := by simpa using hzero
        calc
          π i.1 = T.1 0 := hzero'
          _ = π i₀ := by simp [i₀]
    rw [Finset.sum_boole, hfilter]
    simp [hbase]
  · have hfilter :
        (Finset.univ.filter fun i : {i : Fin n // i ∉ Finset.univ.image S.1} =>
          ∀ a : Fin (k + 1),
            π ((Fin.cons i.1 S.1 : Fin (k + 1) → Fin n) a) = T.1 a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      apply hbase
      intro a
      exact hi (Fin.succ a)
    rw [Finset.sum_boole, hfilter]
    simp [hbase]

theorem permMonomial_sum_orderedTupleCons_target_eq {k n : ℕ} (S : OrderedTuple (k + 1) n)
    (T : OrderedTuple k n) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      permMonomial S (orderedTupleCons T j)) = permMonomial (orderedTupleTail S) T := by
  classical
  funext π
  unfold permMonomial
  simp only [Finset.sum_apply]
  change
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      if ∀ a : Fin (k + 1),
          π (S.1 a) = ((Fin.cons j.1 T.1 : Fin (k + 1) → Fin n) a) then 1 else 0) =
      (if ∀ a : Fin k, π (S.1 (Fin.succ a)) = T.1 a then 1 else 0)
  by_cases hbase : ∀ a : Fin k, π (S.1 (Fin.succ a)) = T.1 a
  · let j₀ : Fin n := π (S.1 0)
    have hj₀ : j₀ ∉ Finset.univ.image T.1 := by
      intro hj
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
      obtain ⟨a, ha⟩ := hj
      have hπ : π (S.1 (Fin.succ a)) = π (S.1 0) := by
        simpa [j₀] using (hbase a).trans ha
      exact (Fin.succ_ne_zero a) (S.2 (π.injective hπ))
    let j₀' : {j : Fin n // j ∉ Finset.univ.image T.1} := ⟨j₀, hj₀⟩
    have hfilter :
        (Finset.univ.filter fun j : {j : Fin n // j ∉ Finset.univ.image T.1} =>
          ∀ a : Fin (k + 1),
            π (S.1 a) = ((Fin.cons j.1 T.1 : Fin (k + 1) → Fin n) a)) = {j₀'} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      constructor
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a
        obtain rfl | ⟨a, ha⟩ := Fin.eq_zero_or_eq_succ a
        · simp [j₀', j₀]
        · rw [ha]
          simpa using hbase a
      · intro j hj
        have hzero := (Finset.mem_filter.1 hj).2 0
        apply Subtype.ext
        have hzero' : π (S.1 0) = j.1 := by simpa using hzero
        calc
          j.1 = π (S.1 0) := hzero'.symm
          _ = j₀ := by rfl
    rw [Finset.sum_boole, hfilter]
    simp [hbase]
  · have hfilter :
        (Finset.univ.filter fun j : {j : Fin n // j ∉ Finset.univ.image T.1} =>
          ∀ a : Fin (k + 1),
            π (S.1 a) = ((Fin.cons j.1 T.1 : Fin (k + 1) → Fin n) a)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hj
      apply hbase
      intro a
      simpa using hj (Fin.succ a)
    rw [Finset.sum_boole, hfilter]
    simp [hbase]

theorem permMonomial_sum_orderedTupleInsertAt_eq {k n : ℕ} (r : Fin (k + 1))
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      permMonomial (orderedTupleInsertAt r S i) T) =
      permMonomial S (orderedTupleRemoveAt r T) := by
  classical
  let σ : Equiv.Perm (Fin (k + 1)) := r.cycleRange
  let T' : OrderedTuple (k + 1) n := orderedTupleReindex σ.symm T
  have hT : orderedTupleReindex σ (orderedTupleReindex σ.symm T) = T := by
    apply Subtype.ext
    funext a
    simp [orderedTupleReindex, Function.comp_apply]
  have htail : orderedTupleTail T' = orderedTupleRemoveAt r T := by
    simpa [T', σ] using orderedTupleTail_reindex_cycleRange_symm_eq_removeAt r T
  funext π
  simp only [Finset.sum_apply]
  calc
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        permMonomial (orderedTupleInsertAt r S i) T π) =
      ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        permMonomial (orderedTupleCons S i) T' π := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hmon := congrFun
        (permMonomial_reindex σ (orderedTupleCons S i) T') π
      simpa [orderedTupleInsertAt, T', σ, hT] using hmon
    _ = permMonomial S (orderedTupleTail T') π := by
      simpa only [Finset.sum_apply] using
        congrFun (permMonomial_sum_orderedTupleCons_eq S T') π
    _ = permMonomial S (orderedTupleRemoveAt r T) π := by
      rw [htail]

theorem permMonomial_sum_orderedTupleInsertAt_target_eq {k n : ℕ} (r : Fin (k + 1))
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      permMonomial S (orderedTupleInsertAt r T j)) =
      permMonomial (orderedTupleRemoveAt r S) T := by
  classical
  let σ : Equiv.Perm (Fin (k + 1)) := r.cycleRange
  let S' : OrderedTuple (k + 1) n := orderedTupleReindex σ.symm S
  have hS : orderedTupleReindex σ (orderedTupleReindex σ.symm S) = S := by
    apply Subtype.ext
    funext a
    simp [orderedTupleReindex, Function.comp_apply]
  have htail : orderedTupleTail S' = orderedTupleRemoveAt r S := by
    simpa [S', σ] using orderedTupleTail_reindex_cycleRange_symm_eq_removeAt r S
  funext π
  simp only [Finset.sum_apply]
  calc
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        permMonomial S (orderedTupleInsertAt r T j) π) =
      ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        permMonomial S' (orderedTupleCons T j) π := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hmon := congrFun
        (permMonomial_reindex σ S' (orderedTupleCons T j)) π
      simpa [orderedTupleInsertAt, S', σ, hS] using hmon
    _ = permMonomial (orderedTupleTail S') T π := by
      simpa only [Finset.sum_apply] using
        congrFun (permMonomial_sum_orderedTupleCons_target_eq S' T) π
    _ = permMonomial (orderedTupleRemoveAt r S) T π := by
      rw [htail]

theorem card_unusedOrderedTuple {k n : ℕ} (S : OrderedTuple k n) :
    Fintype.card {i : Fin n // i ∉ Finset.univ.image S.1} = n - k := by
  classical
  have himage : (Finset.univ.image S.1).card = k := by
    simpa using
      (Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) S.2)
  rw [Fintype.card_subtype_compl]
  rw [Fintype.card_coe, Fintype.card_fin, himage]

/-- The source-side coefficient update from the paper's normalized-representation construction. -/
def sourceNormalizedCoefficient {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) : ℝ :=
  a (orderedTupleCons S i) T -
    (((n - k : ℕ) : ℝ)⁻¹ *
      ∑ j : {j : Fin n // j ∉ Finset.univ.image S.1}, a (orderedTupleCons S j) T)

/-- The source-side normalized update at an arbitrary coordinate `r`. -/
def sourceNormalizedCoefficientAt {k n : ℕ}
    (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) : ℝ :=
  a (orderedTupleInsertAt r S i) T -
    (((n - k : ℕ) : ℝ)⁻¹ *
      ∑ j : {j : Fin n // j ∉ Finset.univ.image S.1},
        a (orderedTupleInsertAt r S j) T)

theorem sum_sourceNormalizedCoefficientAt_eq_zero {k n : ℕ} (hkn : k < n)
    (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      sourceNormalizedCoefficientAt r a S T i) = 0 := by
  classical
  have hcard := card_unusedOrderedTuple S
  have hcardR :
      (Fintype.card {i : Fin n // i ∉ Finset.univ.image S.1} : ℝ) = ((n - k : ℕ) : ℝ) := by
    rw [hcard]
  have hne : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt hkn)
  simp only [sourceNormalizedCoefficientAt, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  rw [hcardR]
  field_simp [hne]
  ring

/-- The target-side coefficient update from the paper's normalized-representation construction. -/
def targetNormalizedCoefficient {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n)
    (j : {j : Fin n // j ∉ Finset.univ.image T.1}) : ℝ :=
  a S (orderedTupleCons T j) -
    (((n - k : ℕ) : ℝ)⁻¹ *
      ∑ l : {l : Fin n // l ∉ Finset.univ.image T.1}, a S (orderedTupleCons T l))

/-- The target-side normalized update at an arbitrary coordinate `r`. -/
def targetNormalizedCoefficientAt {k n : ℕ}
    (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n)
    (j : {j : Fin n // j ∉ Finset.univ.image T.1}) : ℝ :=
  a S (orderedTupleInsertAt r T j) -
    (((n - k : ℕ) : ℝ)⁻¹ *
      ∑ l : {l : Fin n // l ∉ Finset.univ.image T.1},
        a S (orderedTupleInsertAt r T l))

theorem sum_targetNormalizedCoefficientAt_eq_zero {k n : ℕ} (hkn : k < n)
    (r : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      targetNormalizedCoefficientAt r a S T j) = 0 := by
  classical
  have hcard := card_unusedOrderedTuple T
  have hcardR :
      (Fintype.card {j : Fin n // j ∉ Finset.univ.image T.1} : ℝ) = ((n - k : ℕ) : ℝ) := by
    rw [hcard]
  have hne : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt hkn)
  simp only [targetNormalizedCoefficientAt, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  rw [hcardR]
  field_simp [hne]
  ring

/-- The correction coefficient `c` in the paper's source-side update `a = b + c`. -/
def sourceCorrectionCoefficient {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) : ℝ :=
  (((n - k : ℕ) : ℝ)⁻¹ *
    ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1}, a (orderedTupleCons S i) T)

/-- The target-side correction coefficient in the symmetric update `a = b + c`. -/
def targetCorrectionCoefficient {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) : ℝ :=
  (((n - k : ℕ) : ℝ)⁻¹ *
    ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1}, a S (orderedTupleCons T j))

theorem sourceCoefficient_eq_normalized_add_correction {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) :
    a (orderedTupleCons S i) T =
      sourceNormalizedCoefficient a S T i + sourceCorrectionCoefficient a S T := by
  simp only [sourceNormalizedCoefficient, sourceCorrectionCoefficient]
  ring

theorem targetCoefficient_eq_normalized_add_correction {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n)
    (j : {j : Fin n // j ∉ Finset.univ.image T.1}) :
    a S (orderedTupleCons T j) =
      targetNormalizedCoefficient a S T j + targetCorrectionCoefficient a S T := by
  simp only [targetNormalizedCoefficient, targetCorrectionCoefficient]
  ring

theorem sum_sourceNormalizedCoefficient_eq_zero {k n : ℕ} (hkn : k < n)
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      sourceNormalizedCoefficient a S T i) = 0 := by
  classical
  have hcard := card_unusedOrderedTuple S
  have hcardR :
      (Fintype.card {i : Fin n // i ∉ Finset.univ.image S.1} : ℝ) = ((n - k : ℕ) : ℝ) := by
    rw [hcard]
  have hne : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt hkn)
  simp only [sourceNormalizedCoefficient, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  rw [hcardR]
  field_simp [hne]
  ring

theorem sum_targetNormalizedCoefficient_eq_zero {k n : ℕ} (hkn : k < n)
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      targetNormalizedCoefficient a S T j) = 0 := by
  classical
  have hcard := card_unusedOrderedTuple T
  have hcardR :
      (Fintype.card {j : Fin n // j ∉ Finset.univ.image T.1} : ℝ) = ((n - k : ℕ) : ℝ) := by
    rw [hcard]
  have hne : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt hkn)
  simp only [targetNormalizedCoefficient, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  rw [hcardR]
  field_simp [hne]
  ring

theorem sourceNormalizedCoefficient_preserves_target_normalization {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (hTarget : ∀ P : OrderedTuple (k + 1) n, ∀ T : OrderedTuple k n,
      (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        a P (orderedTupleCons T j)) = 0)
    (S T : OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      sourceNormalizedCoefficient a S (orderedTupleCons T j) i) = 0 := by
  classical
  simp only [sourceNormalizedCoefficient, Finset.sum_sub_distrib]
  rw [hTarget (orderedTupleCons S i) T]
  rw [← Finset.mul_sum]
  have hinner :
      (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        ∑ l : {l : Fin n // l ∉ Finset.univ.image S.1},
          a (orderedTupleCons S l) (orderedTupleCons T j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    exact hTarget (orderedTupleCons S l) T
  rw [hinner]
  ring

theorem sourceNormalizedCoefficientAt_preserves_target_normalization {k n : ℕ}
    (r s : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (hTarget : ∀ P : OrderedTuple (k + 1) n, ∀ T : OrderedTuple k n,
      (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        a P (orderedTupleInsertAt s T j)) = 0)
    (S T : OrderedTuple k n)
    (i : {i : Fin n // i ∉ Finset.univ.image S.1}) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      sourceNormalizedCoefficientAt r a S (orderedTupleInsertAt s T j) i) = 0 := by
  classical
  simp only [sourceNormalizedCoefficientAt, Finset.sum_sub_distrib]
  rw [hTarget (orderedTupleInsertAt r S i) T]
  rw [← Finset.mul_sum]
  have hinner :
      (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        ∑ l : {l : Fin n // l ∉ Finset.univ.image S.1},
          a (orderedTupleInsertAt r S l) (orderedTupleInsertAt s T j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    exact hTarget (orderedTupleInsertAt r S l) T
  rw [hinner]
  ring

theorem targetNormalizedCoefficient_preserves_source_normalization {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (hSource : ∀ S : OrderedTuple k n, ∀ P : OrderedTuple (k + 1) n,
      (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        a (orderedTupleCons S i) P) = 0)
    (S T : OrderedTuple k n)
    (j : {j : Fin n // j ∉ Finset.univ.image T.1}) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      targetNormalizedCoefficient a (orderedTupleCons S i) T j) = 0 := by
  classical
  simp only [targetNormalizedCoefficient, Finset.sum_sub_distrib]
  rw [hSource S (orderedTupleCons T j)]
  rw [← Finset.mul_sum]
  have hinner :
      (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        ∑ l : {l : Fin n // l ∉ Finset.univ.image T.1},
          a (orderedTupleCons S i) (orderedTupleCons T l)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    exact hSource S (orderedTupleCons T l)
  rw [hinner]
  ring

theorem targetNormalizedCoefficientAt_preserves_source_normalization {k n : ℕ}
    (r s : Fin (k + 1))
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (hSource : ∀ S : OrderedTuple k n, ∀ P : OrderedTuple (k + 1) n,
      (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        a (orderedTupleInsertAt s S i) P) = 0)
    (S T : OrderedTuple k n)
    (j : {j : Fin n // j ∉ Finset.univ.image T.1}) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      targetNormalizedCoefficientAt r a (orderedTupleInsertAt s S i) T j) = 0 := by
  classical
  simp only [targetNormalizedCoefficientAt, Finset.sum_sub_distrib]
  rw [hSource S (orderedTupleInsertAt r T j)]
  rw [← Finset.mul_sum]
  have hinner :
      (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        ∑ l : {l : Fin n // l ∉ Finset.univ.image T.1},
          a (orderedTupleInsertAt s S i)
            (orderedTupleInsertAt r T l)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    exact hSource S (orderedTupleInsertAt r T l)
  rw [hinner]
  ring

theorem sum_pred_eq_neg_sum_not_pred {α : Type} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (hzero : (∑ x : α, f x) = 0) :
    (∑ x : {x : α // p x}, f x) =
      -(∑ x : {x : α // ¬p x}, f x) := by
  have hsplit :
      (∑ x : {x : α // p x}, f x) +
          (∑ x : {x : α // ¬p x}, f x) =
        ∑ x : α, f x := by
    exact Fintype.sum_subtype_add_sum_subtype (p := p) (f := f)
  rw [hzero] at hsplit
  linarith

/-- The `t = 1` case of the paper's Claim 6.4: a normalized source fiber can be
split at any set `I` containing the retained source tuple `R`.

The left-hand carrier is the paper's `[n] \ I`, while the right-hand carrier is
`I \ R`.  `hzero` is exactly the source normalizing relation for the fixed
prefix `R` and target tuple `T`; the proof only partitions that complete unused
source fiber into its two displayed pieces. -/
theorem sum_sourceNormalization_outside_eq_neg_inside {m n : ℕ}
    (a : OrderedTuple (m + 1) n → OrderedTuple (m + 1) n → ℝ)
    (R : OrderedTuple m n) (T : OrderedTuple (m + 1) n)
    (I : Finset (Fin n))
    (hRI : Finset.univ.image R.1 ⊆ I)
    (hzero :
      (∑ i : {i : Fin n // i ∉ Finset.univ.image R.1},
        a (orderedTupleInsertAt (Fin.last m) R i) T) = 0) :
    (∑ i : {i : Fin n // i ∉ I},
      a (orderedTupleInsertAt (Fin.last m) R
        ⟨i.1, by
          intro hiR
          exact i.2 (hRI hiR)⟩) T) =
      -(∑ i : {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1},
        a (orderedTupleInsertAt (Fin.last m) R
          ⟨i.1, i.2.2⟩) T) := by
  let U := {i : Fin n // i ∉ Finset.univ.image R.1}
  let f : U → ℝ := fun i => a (orderedTupleInsertAt (Fin.last m) R i) T
  have hzero' : (∑ i : U, f i) = 0 := by
    simpa [U, f] using hzero
  have hpartition :
      (∑ i : {i : U // (i : Fin n) ∈ I}, f i) =
        -(∑ i : {i : U // (i : Fin n) ∉ I}, f i) := by
    exact sum_pred_eq_neg_sum_not_pred
      (p := fun i : U => (i : Fin n) ∈ I) f hzero'
  let eout :
      {i : U // (i : Fin n) ∉ I} ≃ {i : Fin n // i ∉ I} :=
    { toFun := fun i => ⟨i.1.1, i.2⟩
      invFun := fun i =>
        ⟨⟨i.1, by
            intro hiR
            exact i.2 (hRI hiR)⟩, i.2⟩
      left_inv := by
        intro i
        apply Subtype.ext
        rfl
      right_inv := by
        intro i
        apply Subtype.ext
        rfl }
  let ein :
      {i : U // (i : Fin n) ∈ I} ≃
        {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1} :=
    { toFun := fun i => ⟨i.1.1, ⟨i.2, i.1.2⟩⟩
      invFun := fun i => ⟨⟨i.1, i.2.2⟩, i.2.1⟩
      left_inv := by
        intro i
        apply Subtype.ext
        rfl
      right_inv := by
        intro i
        apply Subtype.ext
        rfl }
  have hsumout :
      (∑ i : {i : U // (i : Fin n) ∉ I}, f i) =
        ∑ i : {i : Fin n // i ∉ I},
          a (orderedTupleInsertAt (Fin.last m) R
            ⟨i.1, by
              intro hiR
              exact i.2 (hRI hiR)⟩) T := by
    apply Fintype.sum_equiv eout
    intro i
    rfl
  have hsumin :
      (∑ i : {i : U // (i : Fin n) ∈ I}, f i) =
        ∑ i : {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1},
          a (orderedTupleInsertAt (Fin.last m) R ⟨i.1, i.2.2⟩) T := by
    apply Fintype.sum_equiv ein
    intro i
    rfl
  rw [hsumin, hsumout] at hpartition
  linarith

/-- The tuple `R ∘ T` for a tail `T` with values outside `I ⊇ range R`. -/
def sourceNormalizationOutsideTuple {p t r n : ℕ} (hpt : p + t = r)
    (R : OrderedTuple p n) (I : Finset (Fin n))
    (hRI : Finset.univ.image R.1 ⊆ I)
    (T : {T : OrderedTuple t n // ∀ a, T.1 a ∉ I}) : OrderedTuple r n :=
  orderedTupleAppendAt hpt R T.1 (by
    intro a b h
    apply T.2 b
    rw [← h]
    exact hRI (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨a, rfl⟩))

/-- The tuple `R ∘ T` for a tail `T` with values in `I` and outside the range of `R`. -/
def sourceNormalizationInsideTuple {p t r n : ℕ} (hpt : p + t = r)
    (R : OrderedTuple p n) (I : Finset (Fin n))
    (T : {T : OrderedTuple t n //
      ∀ a, T.1 a ∈ I ∧ T.1 a ∉ Finset.univ.image R.1}) : OrderedTuple r n :=
  orderedTupleAppendAt hpt R T.1 (by
    intro a b h
    exact T.2 b |>.2 (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨a, h⟩))

theorem sum_sourceNormalization_outside_eq_neg_inside_general {p t r n : ℕ} (hpt : p + t = r)
    (f : OrderedTuple r n → ℝ)
    (hzero : ∀ {a b : ℕ} (hab : a + 1 + b = r)
      (A : OrderedTuple a n) (B : OrderedTuple b n)
      (hAB : ∀ x y, A.1 x ≠ B.1 y),
      (∑ i : {i : Fin n // i ∉ Finset.univ.image A.1 ∧
          i ∉ Finset.univ.image B.1},
        f (orderedTupleContextAt hab A B hAB i)) = 0)
    (R : OrderedTuple p n) (I : Finset (Fin n))
    (hRI : Finset.univ.image R.1 ⊆ I) :
    (∑ T : {T : OrderedTuple t n // ∀ a, T.1 a ∉ I},
      f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
      (-1 : ℝ) ^ t *
        (∑ T : {T : OrderedTuple t n //
            ∀ a, T.1 a ∈ I ∧ T.1 a ∉ Finset.univ.image R.1},
          f (sourceNormalizationInsideTuple hpt R I T)) := by
  induction t generalizing p R with
  | zero =>
      let e :
          {T : OrderedTuple 0 n // ∀ a, T.1 a ∉ I} ≃
            {T : OrderedTuple 0 n //
              ∀ a, T.1 a ∈ I ∧ T.1 a ∉ Finset.univ.image R.1} :=
        { toFun := fun T =>
            ⟨T.1, by
              intro a
              exact Fin.elim0 a⟩
          invFun := fun T =>
            ⟨T.1, by
              intro a
              exact Fin.elim0 a⟩
          left_inv := by
            intro T
            apply Subtype.ext
            rfl
          right_inv := by
            intro T
            apply Subtype.ext
            rfl }
      have heq :
          (∑ T : {T : OrderedTuple 0 n // ∀ a, T.1 a ∉ I},
            f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
            ∑ T : {T : OrderedTuple 0 n //
                ∀ a, T.1 a ∈ I ∧ T.1 a ∉ Finset.univ.image R.1},
              f (sourceNormalizationInsideTuple hpt R I T) := by
        symm
        apply Fintype.sum_equiv e.symm
        intro T
        dsimp [e, sourceNormalizationOutsideTuple, sourceNormalizationInsideTuple,
          orderedTupleAppendAt]
      simpa using heq
  | succ t ih =>
      have hL :
          (∑ T : {T : OrderedTuple (t + 1) n // ∀ a, T.1 a ∉ I},
            f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
            ∑ x : (Σ U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I},
              {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I}),
              f (sourceNormalizationOutsideTuple hpt R I hRI
                ⟨orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact x.2.2.2
                  · exact x.1.2 a⟩) := by
        symm
        apply Fintype.sum_equiv (orderedTupleOutsideConsEquiv I).symm
        intro x
        rfl
      have hL' :
          (∑ x : (Σ U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I},
              {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I}),
              f (sourceNormalizationOutsideTuple hpt R I hRI
                ⟨orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact x.2.2.2
                  · exact x.1.2 a⟩)) =
            ∑ U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I},
              ∑ i : {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I},
                f (sourceNormalizationOutsideTuple hpt R I hRI
                  ⟨orderedTupleCons U.1 ⟨i.1, i.2.1⟩, by
                    intro a
                    obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                    · exact i.2.2
                    · exact U.2 a⟩) := by
        exact (Fintype.sum_sigma'
          (fun (U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I}) =>
            fun (i : {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I}) =>
              f (sourceNormalizationOutsideTuple hpt R I hRI
                ⟨orderedTupleCons U.1 ⟨i.1, i.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact i.2.2
                  · exact U.2 a⟩)))
      have hinner :
          ∀ U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I},
            (∑ i : {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I},
              f (sourceNormalizationOutsideTuple hpt R I hRI
                ⟨orderedTupleCons U.1 ⟨i.1, i.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact i.2.2
                  · exact U.2 a⟩)) =
              -(∑ i : {i : Fin n // i ∈ I ∧
                    i ∉ Finset.univ.image R.1 ∧
                    i ∉ Finset.univ.image U.1.1},
                f (orderedTupleAppendAt hpt R
                  (orderedTupleCons U.1 ⟨i.1, i.2.2.2⟩) (by
                    intro a b
                    obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
                    · intro h
                      apply i.2.2.1
                      simp only [Finset.mem_image, Finset.mem_univ, true_and]
                      exact ⟨a, h⟩
                    · intro h
                      apply U.2 b
                      have h' : R.1 a = U.1.1 b := by
                        simpa only [orderedTupleCons, Fin.cons_succ] using h
                      rw [← h']
                      exact hRI (by
                        simp only [Finset.mem_image, Finset.mem_univ, true_and]
                        exact ⟨a, rfl⟩)))) := by
        intro U
        have hRU : ∀ a b, R.1 a ≠ U.1.1 b := by
          intro a b h
          apply U.2 b
          rw [← h]
          exact hRI (by
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨a, rfl⟩)
        have hRcons :
            ∀ (i : Fin n) (hiR : i ∉ Finset.univ.image R.1)
              (hiU : i ∉ Finset.univ.image U.1.1),
              ∀ a b, R.1 a ≠
                (orderedTupleCons U.1 ⟨i, hiU⟩).1 b := by
          intro i hiR hiU a b
          obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
          · intro h
            apply hiR
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨a, h⟩
          · exact hRU a b
        have hRsingleU :
            ∀ (i : Fin n) (hiR : i ∉ Finset.univ.image R.1)
              (hiU : i ∉ Finset.univ.image U.1.1),
              ∀ a b,
                (orderedTupleAppend R (orderedTupleSingleton i) (by
                  intro a b h
                  exact hiR (by
                    simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨a, h⟩))).1 a ≠ U.1.1 b := by
          intro i hiR hiU a b h
          revert h
          refine Fin.addCases ?_ ?_ a
          · intro a h
            exact hRU a b (by
              simpa only [orderedTupleAppend, Fin.append_left,
                orderedTupleSingleton] using h)
          · intro a h
            apply hiU
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨b, by
              simpa only [orderedTupleAppend, Fin.append_right,
                orderedTupleSingleton] using h.symm⟩
        have hRconsU :
            ∀ (i : Fin n) (hiR : i ∉ Finset.univ.image R.1)
              (hiU : i ∉ Finset.univ.image U.1.1),
              ∀ a b, R.1 a ≠
                (orderedTupleAppend (orderedTupleSingleton i) U.1 (by
                  intro a b h
                  exact hiU (by
                    simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨b, h.symm⟩))).1 b := by
          intro i hiR hiU a b h
          revert h
          refine Fin.addCases ?_ ?_ b
          · intro b h
            apply hiR
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨a, by
              simpa only [orderedTupleAppend, Fin.append_left,
                orderedTupleSingleton] using h⟩
          · intro b h
            exact hRU a b (by
              simpa only [orderedTupleAppend, Fin.append_right,
                orderedTupleSingleton] using h)
        have hassocTerm :
            ∀ (i : Fin n) (hiR : i ∉ Finset.univ.image R.1)
              (hiU : i ∉ Finset.univ.image U.1.1),
              f (orderedTupleAppendAt hpt R
                (orderedTupleCons U.1 ⟨i, hiU⟩)
                (hRcons i hiR hiU)) =
                f (orderedTupleContextAt (by omega) R U.1 hRU
                  ⟨i, hiR, hiU⟩) := by
          intro i hiR hiU
          exact congrArg f
            (orderedTupleAppendAtConsAssoc hpt (by omega) R U.1 i hiR hRU hiU
              (hRcons i hiR hiU) (hRsingleU i hiR hiU)
              (hRconsU i hiR hiU))
        let V := {i : Fin n // i ∉ Finset.univ.image R.1 ∧
          i ∉ Finset.univ.image U.1.1}
        let g : V → ℝ := fun i =>
          f (orderedTupleContextAt (by omega) R U.1 hRU i)
        have hz : (∑ i : V, g i) = 0 := by
          simpa [V, g] using
            hzero (a := p) (b := t) (by omega) R U.1 hRU
        have hp := sum_orderedTupleContext_partition R U.1 I hRI g hz
        let eout :
            {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I} ≃
              {i : Fin n // i ∉ I ∧ i ∉ Finset.univ.image U.1.1} :=
          { toFun := fun i => ⟨i.1, ⟨i.2.2, i.2.1⟩⟩
            invFun := fun i => ⟨i.1, ⟨i.2.2, i.2.1⟩⟩
            left_inv := by
              intro i
              rfl
            right_inv := by
              intro i
              rfl }
        have hout :
            (∑ i : {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I},
              f (sourceNormalizationOutsideTuple hpt R I hRI
                ⟨orderedTupleCons U.1 ⟨i.1, i.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact i.2.2
                  · exact U.2 a⟩)) =
              ∑ i : {i : Fin n // i ∉ I ∧ i ∉ Finset.univ.image U.1.1},
                g ⟨i.1, ⟨by
                  intro hiR
                  exact i.2.1 (hRI hiR), i.2.2⟩⟩ := by
          apply Fintype.sum_equiv eout
          intro i
          have hiR : i.1 ∉ Finset.univ.image R.1 := by
            intro hi
            exact i.2.2 (hRI hi)
          simpa [eout, g, V, sourceNormalizationOutsideTuple] using
            hassocTerm i.1 hiR i.2.1
        have hout' :
            (∑ i : {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I},
              f (sourceNormalizationOutsideTuple hpt R I hRI
                ⟨orderedTupleCons U.1 ⟨i.1, i.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact i.2.2
                  · exact U.2 a⟩)) =
              -(∑ i : {i : Fin n // i ∈ I ∧
                    i ∉ Finset.univ.image R.1 ∧
                    i ∉ Finset.univ.image U.1.1},
                g ⟨i.1, ⟨i.2.2.1, i.2.2.2⟩⟩) := by
          rw [hout]
          exact hp
        have hin :
            (∑ i : {i : Fin n // i ∈ I ∧
                  i ∉ Finset.univ.image R.1 ∧
                  i ∉ Finset.univ.image U.1.1},
                g ⟨i.1, ⟨i.2.2.1, i.2.2.2⟩⟩) =
              ∑ i : {i : Fin n // i ∈ I ∧
                  i ∉ Finset.univ.image R.1 ∧
                  i ∉ Finset.univ.image U.1.1},
                f (orderedTupleAppendAt hpt R
                  (orderedTupleCons U.1 ⟨i.1, i.2.2.2⟩) (by
                    intro a b
                    obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
                    · intro h
                      apply i.2.2.1
                      simp only [Finset.mem_image, Finset.mem_univ, true_and]
                      exact ⟨a, h⟩
                    · intro h
                      apply U.2 b
                      have h' : R.1 a = U.1.1 b := by
                        simpa only [orderedTupleCons, Fin.cons_succ] using h
                      rw [← h']
                      exact hRI (by
                        simp only [Finset.mem_image, Finset.mem_univ, true_and]
                        exact ⟨a, rfl⟩))) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiR : i.1 ∉ Finset.univ.image R.1 := i.2.2.1
          have hiU : i.1 ∉ Finset.univ.image U.1.1 := i.2.2.2
          simpa [g, V] using (hassocTerm i.1 hiR hiU).symm
        rw [hin] at hout'
        exact hout'
      have houtside :
          (∑ T : {T : OrderedTuple (t + 1) n // ∀ a, T.1 a ∉ I},
            f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
            -(∑ U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I},
                ∑ i : {i : Fin n // i ∈ I ∧
                      i ∉ Finset.univ.image R.1 ∧
                      i ∉ Finset.univ.image U.1.1},
                  f (orderedTupleAppendAt hpt R
                    (orderedTupleCons U.1 ⟨i.1, i.2.2.2⟩) (by
                      intro a b
                      obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
                      · intro h
                        apply i.2.2.1
                        simp only [Finset.mem_image, Finset.mem_univ, true_and]
                        exact ⟨a, h⟩
                      · intro h
                        apply U.2 b
                        have h' : R.1 a = U.1.1 b := by
                          simpa only [orderedTupleCons, Fin.cons_succ] using h
                        rw [← h']
                        exact hRI (by
                          simp only [Finset.mem_image, Finset.mem_univ, true_and]
                          exact ⟨a, rfl⟩)))) := by
        calc
          (∑ T : {T : OrderedTuple (t + 1) n // ∀ a, T.1 a ∉ I},
              f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
              ∑ U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I},
                ∑ i : {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧ i ∉ I},
                  f (sourceNormalizationOutsideTuple hpt R I hRI
                    ⟨orderedTupleCons U.1 ⟨i.1, i.2.1⟩, by
                      intro a
                      obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                      · exact i.2.2
                      · exact U.2 a⟩) := by
                rw [hL, hL']
          _ = -(∑ U : {U : OrderedTuple t n // ∀ a, U.1 a ∉ I},
                ∑ i : {i : Fin n // i ∈ I ∧
                      i ∉ Finset.univ.image R.1 ∧
                      i ∉ Finset.univ.image U.1.1},
                  f (orderedTupleAppendAt hpt R
                    (orderedTupleCons U.1 ⟨i.1, i.2.2.2⟩) (by
                      intro a b
                      obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
                      · intro h
                        apply i.2.2.1
                        simp only [Finset.mem_image, Finset.mem_univ, true_and]
                        exact ⟨a, h⟩
                      · intro h
                        apply U.2 b
                        have h' : R.1 a = U.1.1 b := by
                          simpa only [orderedTupleCons, Fin.cons_succ] using h
                        rw [← h']
                        exact hRI (by
                          simp only [Finset.mem_image, Finset.mem_univ, true_and]
                          exact ⟨a, rfl⟩)))) := by
                rw [← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro U hU
                exact hinner U
      let Out := {U : OrderedTuple t n // ∀ a, U.1 a ∉ I}
      let InR := {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1}
      let retained : InR → OrderedTuple (p + 1) n := fun i =>
        orderedTupleAppend R (orderedTupleSingleton i.1) (by
          intro a b h
          exact i.2.2 (by
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨a, h⟩))
      have hretained_mem (i : InR) :
          Finset.univ.image (retained i).1 ⊆ I := by
        intro x hx
        obtain ⟨a, ha⟩ := Finset.mem_image.mp hx
        revert ha
        refine Fin.addCases ?_ ?_ a
        · intro a ha
          apply hRI
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨a, by
            simpa only [retained, orderedTupleAppend, Fin.append_left] using ha.2⟩
        · intro a ha
          have hxi : i.1 = x := by
            simpa only [retained, orderedTupleAppend, Fin.append_right,
              orderedTupleSingleton] using ha.2
          rw [← hxi]
          exact i.2.1
      let termA :
          (U : Out) →
            {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1 ∧
              i ∉ Finset.univ.image U.1.1} → ℝ := fun U i =>
        f (orderedTupleAppendAt hpt R
          (orderedTupleCons U.1 ⟨i.1, i.2.2.2⟩) (by
            intro a b
            obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
            · intro h
              exact i.2.2.1 (by
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨a, h⟩)
            · intro h
              apply U.2 b
              have h' : R.1 a = U.1.1 b := by
                simpa only [orderedTupleCons, Fin.cons_succ] using h
              rw [← h']
              exact hRI (by
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨a, rfl⟩)))
      let termB : InR → Out → ℝ := fun i U =>
        f (sourceNormalizationOutsideTuple (by omega) (retained i) I
          (hretained_mem i) U)
      let A : Type := Σ U : Out,
        {i : Fin n // i ∈ I ∧ i ∉ Finset.univ.image R.1 ∧
          i ∉ Finset.univ.image U.1.1}
      let B : Type := Σ i : InR, Out
      let eSwap : A ≃ B :=
        { toFun := fun x =>
            ⟨⟨x.2.1, ⟨x.2.2.1, x.2.2.2.1⟩⟩, x.1⟩
          invFun := fun x =>
            ⟨x.2, ⟨x.1.1, ⟨x.1.2.1, x.1.2.2, by
              intro hiU
              obtain ⟨a, ha⟩ := Finset.mem_image.mp hiU
              apply x.2.2 a
              rw [ha.2]
              exact x.1.2.1⟩⟩⟩
          left_inv := by
            rintro ⟨U, i⟩
            apply Sigma.ext
            · rfl
            · exact HEq.rfl
          right_inv := by
            rintro ⟨i, U⟩
            apply Sigma.ext
            · apply Subtype.ext
              rfl
            · rfl }
      have hswap :
          (∑ U : Out, ∑ i : {i : Fin n // i ∈ I ∧
              i ∉ Finset.univ.image R.1 ∧
              i ∉ Finset.univ.image U.1.1}, termA U i) =
            ∑ i : InR, ∑ U : Out, termB i U := by
        calc
          (∑ U : Out, ∑ i : {i : Fin n // i ∈ I ∧
              i ∉ Finset.univ.image R.1 ∧
              i ∉ Finset.univ.image U.1.1}, termA U i) =
              ∑ x : A, termA x.1 x.2 := by
                exact (Fintype.sum_sigma'
                  (fun (U : Out) =>
                    fun (i : {i : Fin n // i ∈ I ∧
                      i ∉ Finset.univ.image R.1 ∧
                      i ∉ Finset.univ.image U.1.1}) => termA U i)).symm
          _ = ∑ x : B, termB x.1 x.2 := by
            apply Fintype.sum_equiv eSwap
            rintro ⟨U, i⟩
            have hRU : ∀ a b, R.1 a ≠ U.1.1 b := by
              intro a b h
              apply U.2 b
              rw [← h]
              exact hRI (by
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨a, rfl⟩)
            have hiR : i.1 ∉ Finset.univ.image R.1 := i.2.2.1
            have hiU : i.1 ∉ Finset.univ.image U.1.1 := i.2.2.2
            have hRcons : ∀ a b, R.1 a ≠
                (orderedTupleCons U.1 ⟨i.1, hiU⟩).1 b := by
              intro a b
              obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
              · intro h
                apply hiR
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨a, h⟩
              · exact hRU a b
            have hRsingleU : ∀ a b,
                (orderedTupleAppend R (orderedTupleSingleton i.1) (by
                  intro a b h
                  exact hiR (by
                    simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨a, h⟩))).1 a ≠ U.1.1 b := by
              intro a b h
              revert h
              refine Fin.addCases ?_ ?_ a
              · intro a h
                exact hRU a b (by
                  simpa only [orderedTupleAppend, Fin.append_left,
                    orderedTupleSingleton] using h)
              · intro a h
                apply hiU
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨b, by
                  simpa only [orderedTupleAppend, Fin.append_right,
                    orderedTupleSingleton] using h.symm⟩
            have hRconsU : ∀ a b, R.1 a ≠
                (orderedTupleAppend (orderedTupleSingleton i.1) U.1 (by
                  intro a b h
                  exact hiU (by
                    simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨b, h.symm⟩))).1 b := by
              intro a b h
              revert h
              refine Fin.addCases ?_ ?_ b
              · intro b h
                apply hiR
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨a, by
                  simpa only [orderedTupleAppend, Fin.append_left,
                    orderedTupleSingleton] using h⟩
              · intro b h
                exact hRU a b (by
                  simpa only [orderedTupleAppend, Fin.append_right,
                    orderedTupleSingleton] using h)
            have hassoc := orderedTupleAppendAtConsAssoc hpt (by omega) R U.1 i.1
              hiR hRU hiU hRcons hRsingleU hRconsU
            simpa [termA, termB, eSwap, retained, sourceNormalizationOutsideTuple,
              orderedTupleAppendAt, orderedTupleContextAt, orderedTupleContext,
              orderedTupleCast, Function.comp_apply] using congrArg f hassoc
          _ = ∑ i : InR, ∑ U : Out, termB i U := by
            exact Fintype.sum_sigma'
              (fun (i : InR) => fun (U : Out) => termB i U)
      have hafter :
          (∑ T : {T : OrderedTuple (t + 1) n // ∀ a, T.1 a ∉ I},
            f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
            -(∑ i : InR, ∑ U : Out, termB i U) := by
        calc
          (∑ T : {T : OrderedTuple (t + 1) n // ∀ a, T.1 a ∉ I},
              f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
              -(∑ U : Out, ∑ i : {i : Fin n // i ∈ I ∧
                    i ∉ Finset.univ.image R.1 ∧
                    i ∉ Finset.univ.image U.1.1}, termA U i) := by
                simpa [termA, Out] using houtside
          _ = -(∑ i : InR, ∑ U : Out, termB i U) := by
                rw [hswap]
      have hiho (i : InR) :
          (∑ U : Out, termB i U) =
            (-1 : ℝ) ^ t *
              (∑ U : {U : OrderedTuple t n //
                  ∀ a, U.1 a ∈ I ∧
                    U.1 a ∉ Finset.univ.image (retained i).1},
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained i) I U)) := by
        simpa [termB, Out] using
          (ih (hpt := (by omega : (p + 1) + t = r)) (R := retained i)
            (hRI := hretained_mem i))
      have hsumB :
          (∑ i : InR, ∑ U : Out, termB i U) =
            ∑ i : InR, ((-1 : ℝ) ^ t *
              (∑ U : {U : OrderedTuple t n //
                  ∀ a, U.1 a ∈ I ∧
                    U.1 a ∉ Finset.univ.image (retained i).1},
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained i) I U))) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hiho i
      have hafterIH :
          (∑ T : {T : OrderedTuple (t + 1) n // ∀ a, T.1 a ∉ I},
            f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
            -∑ i : InR, ((-1 : ℝ) ^ t *
              (∑ U : {U : OrderedTuple t n //
                  ∀ a, U.1 a ∈ I ∧
                    U.1 a ∉ Finset.univ.image (retained i).1},
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained i) I U))) := by
        calc
          _ = -(∑ i : InR, ∑ U : Out, termB i U) := hafter
          _ = -∑ i : InR, ((-1 : ℝ) ^ t *
              (∑ U : {U : OrderedTuple t n //
                  ∀ a, U.1 a ∈ I ∧
                    U.1 a ∉ Finset.univ.image (retained i).1},
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained i) I U))) := by
            rw [hsumB]
      have hfactor :
          -∑ i : InR, ((-1 : ℝ) ^ t *
              (∑ U : {U : OrderedTuple t n //
                  ∀ a, U.1 a ∈ I ∧
                    U.1 a ∉ Finset.univ.image (retained i).1},
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained i) I U))) =
            (-1 : ℝ) ^ (t + 1) *
              (∑ i : InR, ∑ U : {U : OrderedTuple t n //
                  ∀ a, U.1 a ∈ I ∧
                    U.1 a ∉ Finset.univ.image (retained i).1},
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained i) I U)) := by
        rw [← Finset.mul_sum]
        rw [pow_succ]
        ring
      let InRi : InR → Type := fun i =>
        {U : OrderedTuple t n // ∀ a, U.1 a ∈ I ∧
          U.1 a ∉ Finset.univ.image (retained i).1}
      let C : Type := Σ U : {U : OrderedTuple t n //
          ∀ a, U.1 a ∈ I ∧ U.1 a ∉ Finset.univ.image R.1},
        {i : Fin n // i ∉ Finset.univ.image U.1.1 ∧
          i ∈ I ∧ i ∉ Finset.univ.image R.1}
      have hRsubRet (i : InR) :
          Finset.univ.image R.1 ⊆ Finset.univ.image (retained i).1 := by
        intro x hx
        obtain ⟨a, ha⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨Fin.castAdd 1 a, by
          simpa only [retained, orderedTupleAppend, Fin.append_left] using ha.2⟩
      let eFinal : (Σ i : InR, InRi i) ≃ C :=
        { toFun := fun x =>
            ⟨⟨x.2.1, by
                intro a
                constructor
                · exact (x.2.2 a).1
                · intro hR
                  exact (x.2.2 a).2 (hRsubRet x.1 hR)⟩,
              ⟨x.1.1, by
                intro hiU
                obtain ⟨a, ha⟩ := Finset.mem_image.mp hiU
                apply (x.2.2 a).2
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨Fin.natAdd p (0 : Fin 1), by
                  rw [ha.2]
                  simp only [retained, orderedTupleAppend, Fin.append_right,
                    orderedTupleSingleton]⟩,
                x.1.2.1, x.1.2.2⟩⟩
          invFun := fun x =>
            ⟨⟨x.2.1, ⟨x.2.2.2.1, x.2.2.2.2⟩⟩,
              ⟨x.1.1, by
                intro a
                constructor
                · exact (x.1.2 a).1
                · intro hret
                  obtain ⟨b, hb⟩ := Finset.mem_image.mp hret
                  revert hb
                  refine Fin.addCases ?_ ?_ b
                  · intro b hb
                    exact (x.1.2 a).2 (by
                      simp only [Finset.mem_image, Finset.mem_univ, true_and]
                      exact ⟨b, by
                        simpa only [retained, orderedTupleAppend,
                          Fin.append_left] using hb.2⟩)
                  · intro b hb
                    apply x.2.2.1
                    simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨a, by
                      simpa only [retained, orderedTupleAppend,
                        Fin.append_right, orderedTupleSingleton] using hb.2.symm⟩⟩⟩
          left_inv := by
            rintro ⟨i, U⟩
            apply Sigma.ext
            · apply Subtype.ext
              rfl
            · exact HEq.rfl
          right_inv := by
            rintro ⟨U, i⟩
            apply Sigma.ext
            · apply Subtype.ext
              rfl
            · exact HEq.rfl }
      have hBtoC :
          (∑ i : InR, ∑ U : InRi i,
            f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
              (retained i) I U)) =
            ∑ x : C,
              f (sourceNormalizationInsideTuple hpt R I
                ⟨orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact ⟨x.2.2.2.1, x.2.2.2.2⟩
                  · exact x.1.2 a⟩) := by
        calc
          (∑ i : InR, ∑ U : InRi i,
              f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                (retained i) I U)) =
              ∑ x : (Σ i : InR, InRi i),
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained x.1) I x.2) := by
                exact (Fintype.sum_sigma'
                  (fun (i : InR) =>
                    fun (U : InRi i) =>
                      f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                        (retained i) I U))).symm
          _ = ∑ x : C,
                f (sourceNormalizationInsideTuple hpt R I
                  ⟨orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩, by
                    intro a
                    obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                    · exact ⟨x.2.2.2.1, x.2.2.2.2⟩
                    · exact x.1.2 a⟩) := by
              apply Fintype.sum_equiv eFinal
              rintro ⟨i, U⟩
              have hiR : i.1 ∉ Finset.univ.image R.1 := i.2.2
              have hiU : i.1 ∉ Finset.univ.image U.1.1 := by
                intro hi
                obtain ⟨a, ha⟩ := Finset.mem_image.mp hi
                apply (U.2 a).2
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨Fin.natAdd p (0 : Fin 1), by
                  rw [ha.2]
                  simp only [retained, orderedTupleAppend, Fin.append_right,
                    orderedTupleSingleton]⟩
              have hRU : ∀ a b, R.1 a ≠ U.1.1 b := by
                intro a b h
                apply (U.2 b).2
                exact hRsubRet i (by
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  exact ⟨a, h⟩)
              have hRcons : ∀ a b, R.1 a ≠
                  (orderedTupleCons U.1 ⟨i.1, hiU⟩).1 b := by
                intro a b
                obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
                · intro h
                  apply hiR
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  exact ⟨a, h⟩
                · exact hRU a b
              have hRsingleU : ∀ a b,
                  (orderedTupleAppend R (orderedTupleSingleton i.1) (by
                    intro a b h
                    exact hiR (by
                      simp only [Finset.mem_image, Finset.mem_univ, true_and]
                      exact ⟨a, h⟩))).1 a ≠ U.1.1 b := by
                intro a b h
                revert h
                refine Fin.addCases ?_ ?_ a
                · intro a h
                  exact hRU a b (by
                    simpa only [orderedTupleAppend, Fin.append_left,
                      orderedTupleSingleton] using h)
                · intro a h
                  apply hiU
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  exact ⟨b, by
                    simpa only [orderedTupleAppend, Fin.append_right,
                      orderedTupleSingleton] using h.symm⟩
              have hRconsU : ∀ a b, R.1 a ≠
                  (orderedTupleAppend (orderedTupleSingleton i.1) U.1 (by
                    intro a b h
                    exact hiU (by
                      simp only [Finset.mem_image, Finset.mem_univ, true_and]
                      exact ⟨b, h.symm⟩))).1 b := by
                intro a b h
                revert h
                refine Fin.addCases ?_ ?_ b
                · intro b h
                  apply hiR
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  exact ⟨a, by
                    simpa only [orderedTupleAppend, Fin.append_left,
                      orderedTupleSingleton] using h⟩
                · intro b h
                  exact hRU a b (by
                    simpa only [orderedTupleAppend, Fin.append_right,
                      orderedTupleSingleton] using h)
              have hassoc := orderedTupleAppendAtConsAssoc hpt (by omega) R U.1 i.1
                hiR hRU hiU hRcons hRsingleU hRconsU
              simpa [eFinal, sourceNormalizationInsideTuple,
                orderedTupleAppendAt, orderedTupleContextAt, orderedTupleContext,
                retained, orderedTupleCast, Function.comp_apply] using
                (congrArg f hassoc).symm
      have hCfull :
          (∑ x : C,
              f (sourceNormalizationInsideTuple hpt R I
                ⟨orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact ⟨x.2.2.2.1, x.2.2.2.2⟩
                  · exact x.1.2 a⟩)) =
            ∑ T : {T : OrderedTuple (t + 1) n //
                ∀ a, T.1 a ∈ I ∧
                  T.1 a ∉ Finset.univ.image R.1},
      f (sourceNormalizationInsideTuple hpt R I T) := by
        dsimp [C]
        apply Fintype.sum_equiv
          (orderedTupleInsideConsEquiv (t := t) (p := p) (n := n) I R).symm
        intro x
        rfl
      have hFinal :
          (∑ i : InR, ∑ U : InRi i,
            f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
              (retained i) I U)) =
            ∑ T : {T : OrderedTuple (t + 1) n //
                ∀ a, T.1 a ∈ I ∧
                  T.1 a ∉ Finset.univ.image R.1},
              f (sourceNormalizationInsideTuple hpt R I T) := by
        calc
          _ = ∑ x : C,
              f (sourceNormalizationInsideTuple hpt R I
                ⟨orderedTupleCons x.1.1 ⟨x.2.1, x.2.2.1⟩, by
                  intro a
                  obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
                  · exact ⟨x.2.2.2.1, x.2.2.2.2⟩
                  · exact x.1.2 a⟩) := hBtoC
          _ = _ := hCfull
      calc
        (∑ T : {T : OrderedTuple (t + 1) n // ∀ a, T.1 a ∉ I},
            f (sourceNormalizationOutsideTuple hpt R I hRI T)) =
            (-1 : ℝ) ^ (t + 1) *
              (∑ i : InR, ∑ U : InRi i,
                f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                  (retained i) I U)) := by
          calc
            _ = -∑ i : InR, ((-1 : ℝ) ^ t *
                (∑ U : InRi i,
                  f (sourceNormalizationInsideTuple (by omega : (p + 1) + t = r)
                    (retained i) I U))) := hafterIH
            _ = _ := hfactor
        _ = (-1 : ℝ) ^ (t + 1) *
              (∑ T : {T : OrderedTuple (t + 1) n //
                  ∀ a, T.1 a ∈ I ∧
                    T.1 a ∉ Finset.univ.image R.1},
                f (sourceNormalizationInsideTuple hpt R I T)) := by
          rw [hFinal]


/-- **`V_d(S_n)`** (`TR19-141` Definition 2.7): the span of the monomials of degree at most
`d`.  `F` has degree at most `d` when `F ∈ permDegreeLE n d`. -/
def permDegreeLE (n d : ℕ) : Submodule ℝ (Equiv.Perm (Fin n) → ℝ) :=
  Submodule.span ℝ {F | ∃ k, k ≤ d ∧ ∃ S T : OrderedTuple k n, F = permMonomial S T}

theorem coefficientRepresentation_mem_permDegreeLE {k n : ℕ}
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    coefficientRepresentation a ∈ permDegreeLE n k := by
  classical
  have hsum : coefficientRepresentation a =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        a S T • permMonomial S T := by
    funext π
    simp [coefficientRepresentation]
  rw [hsum]
  refine Submodule.sum_mem _ ?_
  intro S _
  refine Submodule.sum_mem _ ?_
  intro T _
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, le_rfl, S, T, rfl⟩)

/-- The normalized source-side degree-`k+1` sum before adding its lower-degree correction. -/
def sourceNormalizedRepresentation {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    Equiv.Perm (Fin n) → ℝ :=
  fun π =>
    ∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
      ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        sourceNormalizedCoefficient a S T i *
          permMonomial (orderedTupleCons S i) T π

/-- The full coefficient array represented by `sourceNormalizedRepresentation`. -/
def sourceNormalizedCoefficientArray {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ :=
  fun P T =>
    sourceNormalizedCoefficient a (orderedTupleTail P) T (orderedTupleConsHead P)

theorem sourceNormalizedRepresentation_eq_coefficientRepresentation_sourceNormalizedCoefficientArray
    {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    sourceNormalizedRepresentation a =
      coefficientRepresentation (sourceNormalizedCoefficientArray a) := by
  classical
  funext π
  unfold sourceNormalizedRepresentation coefficientRepresentation
    sourceNormalizedCoefficientArray
  let e := orderedTupleConsEquiv (k := k) (n := n)
  calc
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
        ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
          sourceNormalizedCoefficient a S T i *
            permMonomial (orderedTupleCons S i) T π) =
        ∑ S : OrderedTuple k n, ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
          ∑ T : OrderedTuple (k + 1) n,
            sourceNormalizedCoefficient a S T i *
              permMonomial (orderedTupleCons S i) T π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      rw [Finset.sum_comm]
    _ = ∑ x : (Σ S : OrderedTuple k n,
          {i : Fin n // i ∉ Finset.univ.image S.1}),
          ∑ T : OrderedTuple (k + 1) n,
            sourceNormalizedCoefficient a x.1 T x.2 *
              permMonomial (orderedTupleCons x.1 x.2) T π := by
      exact (Fintype.sum_sigma (fun x :
          (Σ S : OrderedTuple k n,
            {i : Fin n // i ∉ Finset.univ.image S.1}) =>
        ∑ T : OrderedTuple (k + 1) n,
          sourceNormalizedCoefficient a x.1 T x.2 *
            permMonomial (orderedTupleCons x.1 x.2) T π)).symm
    _ = ∑ P : OrderedTuple (k + 1) n, ∑ T : OrderedTuple (k + 1) n,
          sourceNormalizedCoefficientArray a P T *
            permMonomial P T π := by
      apply Fintype.sum_equiv e
      intro x
      refine Finset.sum_congr rfl ?_
      intro T hT
      dsimp [e, orderedTupleConsEquiv, sourceNormalizedCoefficientArray]
      have htail : orderedTupleTail (orderedTupleCons x.1 x.2) = x.1 :=
        orderedTupleTail_cons x.1 x.2
      cases htail
      congr 1

theorem sum_sourceNormalizedCoefficientArray_eq_zero {k n : ℕ} (hkn : k < n)
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple k n) (T : OrderedTuple (k + 1) n) :
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
      sourceNormalizedCoefficientArray a (orderedTupleCons S i) T) = 0 := by
  calc
    (∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        sourceNormalizedCoefficientArray a (orderedTupleCons S i) T) =
        ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
          sourceNormalizedCoefficient a S T i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      dsimp [sourceNormalizedCoefficientArray]
      have htail : orderedTupleTail (orderedTupleCons S i) = S :=
        orderedTupleTail_cons S i
      cases htail
      congr 1
    _ = 0 := sum_sourceNormalizedCoefficient_eq_zero hkn a S T

theorem sourceNormalizedRepresentation_mem_permDegreeLE {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    sourceNormalizedRepresentation a ∈ permDegreeLE n (k + 1) := by
  rw [sourceNormalizedRepresentation_eq_coefficientRepresentation_sourceNormalizedCoefficientArray]
  exact coefficientRepresentation_mem_permDegreeLE _

/-- The source correction before folding its inner monomial sum, as in Claim 6.3 of FKLM. -/
def sourceCorrectionExpandedRepresentation {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    Equiv.Perm (Fin n) → ℝ :=
  fun π =>
    ∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
      ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
        sourceCorrectionCoefficient a S T *
          permMonomial (orderedTupleCons S i) T π

theorem coefficientRepresentation_eq_sourceNormalized_add_sourceCorrectionExpandedRepresentation
    {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    coefficientRepresentation a =
      sourceNormalizedRepresentation a + sourceCorrectionExpandedRepresentation a := by
  classical
  funext π
  unfold coefficientRepresentation sourceNormalizedRepresentation
    sourceCorrectionExpandedRepresentation
  let e := orderedTupleConsEquiv (k := k) (n := n)
  calc
    (∑ P : OrderedTuple (k + 1) n, ∑ T : OrderedTuple (k + 1) n,
        a P T * permMonomial P T π) =
        ∑ x : (Σ S : OrderedTuple k n,
          {i : Fin n // i ∉ Finset.univ.image S.1}),
          ∑ T : OrderedTuple (k + 1) n,
            a (orderedTupleCons x.1 x.2) T *
              permMonomial (orderedTupleCons x.1 x.2) T π := by
      symm
      apply Fintype.sum_equiv e
      intro x
      rfl
    _ = ∑ x : (Σ S : OrderedTuple k n,
          {i : Fin n // i ∉ Finset.univ.image S.1}),
          ∑ T : OrderedTuple (k + 1) n,
            (sourceNormalizedCoefficient a x.1 T x.2 +
              sourceCorrectionCoefficient a x.1 T) *
              permMonomial (orderedTupleCons x.1 x.2) T π := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      refine Finset.sum_congr rfl ?_
      intro T hT
      rw [sourceCoefficient_eq_normalized_add_correction
        (a := a) (S := x.1) (T := T) (i := x.2)]
    _ = (∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
          ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
            sourceNormalizedCoefficient a S T i *
              permMonomial (orderedTupleCons S i) T π) +
        (∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
          ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
            sourceCorrectionCoefficient a S T *
              permMonomial (orderedTupleCons S i) T π) := by
      calc
        (∑ x : (Σ S : OrderedTuple k n,
            {i : Fin n // i ∉ Finset.univ.image S.1}),
            ∑ T : OrderedTuple (k + 1) n,
              (sourceNormalizedCoefficient a x.1 T x.2 +
                sourceCorrectionCoefficient a x.1 T) *
                permMonomial (orderedTupleCons x.1 x.2) T π) =
            ∑ S : OrderedTuple k n, ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
              ∑ T : OrderedTuple (k + 1) n,
                (sourceNormalizedCoefficient a S T i +
                  sourceCorrectionCoefficient a S T) *
                  permMonomial (orderedTupleCons S i) T π := by
          exact Fintype.sum_sigma (fun x :
              (Σ S : OrderedTuple k n,
                {i : Fin n // i ∉ Finset.univ.image S.1}) =>
            ∑ T : OrderedTuple (k + 1) n,
              (sourceNormalizedCoefficient a x.1 T x.2 +
                sourceCorrectionCoefficient a x.1 T) *
                permMonomial (orderedTupleCons x.1 x.2) T π)
        _ = (∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
              ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
                sourceNormalizedCoefficient a S T i *
                  permMonomial (orderedTupleCons S i) T π) +
            (∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
              ∑ i : {i : Fin n // i ∉ Finset.univ.image S.1},
                sourceCorrectionCoefficient a S T *
                  permMonomial (orderedTupleCons S i) T π) := by
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro S hS
            exact Finset.sum_comm
          · refine Finset.sum_congr rfl ?_
            intro S hS
            exact Finset.sum_comm

/-- The same correction after the paper's exact inner monomial-sum fold. -/
def sourceCorrectionRepresentation {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    Equiv.Perm (Fin n) → ℝ :=
  fun π =>
    ∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
      sourceCorrectionCoefficient a S T *
        permMonomial S (orderedTupleTail T) π

theorem sourceCorrectionExpandedRepresentation_eq {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    sourceCorrectionExpandedRepresentation a = sourceCorrectionRepresentation a := by
  funext π
  simp only [sourceCorrectionExpandedRepresentation, sourceCorrectionRepresentation]
  refine Finset.sum_congr rfl ?_
  intro S _
  refine Finset.sum_congr rfl ?_
  intro T _
  rw [← Finset.mul_sum]
  have hfold := congrFun (permMonomial_sum_orderedTupleCons_eq S T) π
  simp only [Finset.sum_apply] at hfold
  exact congrArg (fun x => sourceCorrectionCoefficient a S T * x)
    hfold

theorem sourceCorrectionRepresentation_mem_permDegreeLE {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    sourceCorrectionRepresentation a ∈ permDegreeLE n k := by
  classical
  have hsum : sourceCorrectionRepresentation a =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple (k + 1) n,
        sourceCorrectionCoefficient a S T •
          permMonomial S (orderedTupleTail T) := by
    funext π
    simp [sourceCorrectionRepresentation]
  rw [hsum]
  refine Submodule.sum_mem _ ?_
  intro S _
  refine Submodule.sum_mem _ ?_
  intro T _
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, le_rfl, S, orderedTupleTail T, rfl⟩)

/-- The normalized target-side degree-`k+1` sum before adding its lower-degree correction. -/
def targetNormalizedRepresentation {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    Equiv.Perm (Fin n) → ℝ :=
  fun π =>
    ∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
      ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        targetNormalizedCoefficient a S T j *
          permMonomial S (orderedTupleCons T j) π

/-- The full coefficient array represented by `targetNormalizedRepresentation`. -/
def targetNormalizedCoefficientArray {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ :=
  fun S P =>
    targetNormalizedCoefficient a S (orderedTupleTail P) (orderedTupleConsHead P)

theorem targetNormalizedRepresentation_eq_coefficientRepresentation_targetNormalizedCoefficientArray
    {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    targetNormalizedRepresentation a =
      coefficientRepresentation (targetNormalizedCoefficientArray a) := by
  classical
  funext π
  unfold targetNormalizedRepresentation coefficientRepresentation
    targetNormalizedCoefficientArray
  let e := orderedTupleConsEquiv (k := k) (n := n)
  calc
    (∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
        ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
          targetNormalizedCoefficient a S T j *
            permMonomial S (orderedTupleCons T j) π) =
        ∑ S : OrderedTuple (k + 1) n,
          ∑ x : (Σ T : OrderedTuple k n,
            {j : Fin n // j ∉ Finset.univ.image T.1}),
            targetNormalizedCoefficient a S x.1 x.2 *
              permMonomial S (orderedTupleCons x.1 x.2) π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      exact (Fintype.sum_sigma (fun x :
          (Σ T : OrderedTuple k n,
            {j : Fin n // j ∉ Finset.univ.image T.1}) =>
        targetNormalizedCoefficient a S x.1 x.2 *
          permMonomial S (orderedTupleCons x.1 x.2) π)).symm
    _ = ∑ S : OrderedTuple (k + 1) n, ∑ P : OrderedTuple (k + 1) n,
          targetNormalizedCoefficientArray a S P *
            permMonomial S P π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      apply Fintype.sum_equiv e
      intro x
      dsimp [e, orderedTupleConsEquiv, targetNormalizedCoefficientArray]
      have htail : orderedTupleTail (orderedTupleCons x.1 x.2) = x.1 :=
        orderedTupleTail_cons x.1 x.2
      cases htail
      congr 1

theorem sum_targetNormalizedCoefficientArray_eq_zero {k n : ℕ} (hkn : k < n)
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ)
    (S : OrderedTuple (k + 1) n) (T : OrderedTuple k n) :
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
      targetNormalizedCoefficientArray a S (orderedTupleCons T j)) = 0 := by
  calc
    (∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        targetNormalizedCoefficientArray a S (orderedTupleCons T j)) =
        ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
          targetNormalizedCoefficient a S T j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      dsimp [targetNormalizedCoefficientArray]
      have htail : orderedTupleTail (orderedTupleCons T j) = T :=
        orderedTupleTail_cons T j
      cases htail
      congr 1
    _ = 0 := sum_targetNormalizedCoefficient_eq_zero hkn a S T

theorem targetNormalizedRepresentation_mem_permDegreeLE {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    targetNormalizedRepresentation a ∈ permDegreeLE n (k + 1) := by
  rw [targetNormalizedRepresentation_eq_coefficientRepresentation_targetNormalizedCoefficientArray]
  exact coefficientRepresentation_mem_permDegreeLE _

/-- The target correction before folding its inner target-coordinate sum. -/
def targetCorrectionExpandedRepresentation {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    Equiv.Perm (Fin n) → ℝ :=
  fun π =>
    ∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
      ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
        targetCorrectionCoefficient a S T *
          permMonomial S (orderedTupleCons T j) π

theorem coefficientRepresentation_eq_targetNormalized_add_targetCorrectionExpandedRepresentation
    {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    coefficientRepresentation a =
      targetNormalizedRepresentation a + targetCorrectionExpandedRepresentation a := by
  classical
  funext π
  unfold coefficientRepresentation targetNormalizedRepresentation
    targetCorrectionExpandedRepresentation
  let e := orderedTupleConsEquiv (k := k) (n := n)
  calc
    (∑ S : OrderedTuple (k + 1) n, ∑ P : OrderedTuple (k + 1) n,
        a S P * permMonomial S P π) =
        ∑ S : OrderedTuple (k + 1) n,
          ∑ x : (Σ T : OrderedTuple k n,
            {j : Fin n // j ∉ Finset.univ.image T.1}),
            a S (orderedTupleCons x.1 x.2) *
              permMonomial S (orderedTupleCons x.1 x.2) π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      symm
      apply Fintype.sum_equiv e
      intro x
      rfl
    _ = ∑ S : OrderedTuple (k + 1) n,
          ∑ x : (Σ T : OrderedTuple k n,
            {j : Fin n // j ∉ Finset.univ.image T.1}),
            (targetNormalizedCoefficient a S x.1 x.2 +
              targetCorrectionCoefficient a S x.1) *
              permMonomial S (orderedTupleCons x.1 x.2) π := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [targetCoefficient_eq_normalized_add_correction
        (a := a) (S := S) (T := x.1) (j := x.2)]
    _ = (∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
          ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
            targetNormalizedCoefficient a S T j *
              permMonomial S (orderedTupleCons T j) π) +
        (∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
          ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
            targetCorrectionCoefficient a S T *
              permMonomial S (orderedTupleCons T j) π) := by
      calc
        (∑ S : OrderedTuple (k + 1) n,
            ∑ x : (Σ T : OrderedTuple k n,
              {j : Fin n // j ∉ Finset.univ.image T.1}),
              (targetNormalizedCoefficient a S x.1 x.2 +
                targetCorrectionCoefficient a S x.1) *
                permMonomial S (orderedTupleCons x.1 x.2) π) =
            ∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
              ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
                (targetNormalizedCoefficient a S T j +
                  targetCorrectionCoefficient a S T) *
                  permMonomial S (orderedTupleCons T j) π := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          exact Fintype.sum_sigma (fun x :
              (Σ T : OrderedTuple k n,
                {j : Fin n // j ∉ Finset.univ.image T.1}) =>
            (targetNormalizedCoefficient a S x.1 x.2 +
              targetCorrectionCoefficient a S x.1) *
              permMonomial S (orderedTupleCons x.1 x.2) π)
        _ = (∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
              ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
                targetNormalizedCoefficient a S T j *
                  permMonomial S (orderedTupleCons T j) π) +
            (∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
              ∑ j : {j : Fin n // j ∉ Finset.univ.image T.1},
                targetCorrectionCoefficient a S T *
                  permMonomial S (orderedTupleCons T j) π) := by
          simp only [add_mul, Finset.sum_add_distrib]

/-- The same target correction after the paper's exact target monomial-sum fold. -/
def targetCorrectionRepresentation {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    Equiv.Perm (Fin n) → ℝ :=
  fun π =>
    ∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
      targetCorrectionCoefficient a S T *
        permMonomial (orderedTupleTail S) T π

theorem targetCorrectionExpandedRepresentation_eq {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    targetCorrectionExpandedRepresentation a = targetCorrectionRepresentation a := by
  funext π
  simp only [targetCorrectionExpandedRepresentation, targetCorrectionRepresentation]
  refine Finset.sum_congr rfl ?_
  intro S _
  refine Finset.sum_congr rfl ?_
  intro T _
  rw [← Finset.mul_sum]
  have hfold := congrFun (permMonomial_sum_orderedTupleCons_target_eq S T) π
  simp only [Finset.sum_apply] at hfold
  exact congrArg (fun x => targetCorrectionCoefficient a S T * x)
    hfold

theorem targetCorrectionRepresentation_mem_permDegreeLE {k n : ℕ}
    (a : OrderedTuple (k + 1) n → OrderedTuple (k + 1) n → ℝ) :
    targetCorrectionRepresentation a ∈ permDegreeLE n k := by
  classical
  have hsum : targetCorrectionRepresentation a =
      ∑ S : OrderedTuple (k + 1) n, ∑ T : OrderedTuple k n,
        targetCorrectionCoefficient a S T •
          permMonomial (orderedTupleTail S) T := by
    funext π
    simp [targetCorrectionRepresentation]
  rw [hsum]
  refine Submodule.sum_mem _ ?_
  intro S _
  refine Submodule.sum_mem _ ?_
  intro T _
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, le_rfl, orderedTupleTail S, T, rfl⟩)

/-! The degree spaces are stable under the left and right actions of `S_n`, the `V_{A,B}`
bimodule property of FKLM, §2: composing a monomial on the left changes its target tuple, while
composing on the right changes its source tuple. -/

theorem permMonomial_comp (τ σ : Equiv.Perm (Fin n)) (S T : OrderedTuple k n) :
    (fun π => permMonomial S T (τ * π * σ)) =
      permMonomial
        (⟨fun a => σ (S.1 a), σ.injective.comp S.2⟩ : OrderedTuple k n)
        (⟨fun a => τ.symm (T.1 a), τ.symm.injective.comp T.2⟩ : OrderedTuple k n) := by
  funext π
  unfold permMonomial
  by_cases h : ∀ a, (τ * π * σ) (S.1 a) = T.1 a
  · rw [ite_eq_left h]
    have h' : ∀ a, π (σ (S.1 a)) = τ.symm (T.1 a) := by
      intro a
      have ha := h a
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at ha
      simpa using congrArg τ.symm ha
    rw [ite_eq_left h']
  · rw [ite_eq_right h]
    have h' : ¬∀ a, π (σ (S.1 a)) = τ.symm (T.1 a) := by
      intro h'
      apply h
      intro a
      have ha := h' a
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      simpa using congrArg τ ha
    rw [ite_eq_right h']

/-- The paper's observation `V_n = V_{n-1}`: for a full ordered tuple, the last prescribed
source/target value is forced by bijectivity once the other `n - 1` values are prescribed. -/
theorem permMonomial_full_eq_castSucc {m : ℕ} (S T : OrderedTuple (m + 1) (m + 1)) :
    permMonomial S T =
      permMonomial
        (⟨S.1 ∘ Fin.castSucc, S.2.comp (Fin.castSucc_injective m)⟩ : OrderedTuple m (m + 1))
        (⟨T.1 ∘ Fin.castSucc, T.2.comp (Fin.castSucc_injective m)⟩ : OrderedTuple m (m + 1)) := by
  have hTsurj : Function.Surjective T.1 := Finite.surjective_of_injective T.2
  funext π
  unfold permMonomial
  have hiff :
      (∀ a, π (S.1 a) = T.1 a) ↔
        ∀ a : Fin m, π (S.1 (Fin.castSucc a)) = T.1 (Fin.castSucc a) := by
    constructor
    · intro h a
      exact h _
    · intro h a
      obtain ⟨a, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
      · exact h a
      · obtain ⟨b, hb⟩ := hTsurj (π (S.1 (Fin.last m)))
        obtain ⟨b, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last b
        · exfalso
          apply Fin.castSucc_ne_last b
          apply S.2
          apply π.injective
          exact (h b).trans hb
        · exact hb.symm
  change (if ∀ a, π (S.1 a) = T.1 a then 1 else 0) =
    (if ∀ a : Fin m, π (S.1 (Fin.castSucc a)) = T.1 (Fin.castSucc a) then 1 else 0)
  by_cases hp : ∀ a, π (S.1 a) = T.1 a
  · simp [hp]
  · have hq : ¬(∀ a : Fin m, π (S.1 (Fin.castSucc a)) = T.1 (Fin.castSucc a)) := by
      intro hq
      exact hp (hiff.mpr hq)
    simp [hp, hq]

theorem permDegreeLE_top_eq_pred (n : ℕ) :
    permDegreeLE n n = permDegreeLE n (n - 1) := by
  apply le_antisymm
  · intro F hF
    induction hF using Submodule.span_induction with
    | mem G hG =>
        obtain ⟨k, hk, S, T, rfl⟩ := hG
        by_cases hkn : k ≤ n - 1
        · exact Submodule.subset_span ⟨k, hkn, S, T, rfl⟩
        · have hk_eq : k = n := by omega
          subst k
          cases n with
          | zero => omega
          | succ m =>
              rw [permMonomial_full_eq_castSucc]
              exact Submodule.subset_span ⟨m, by omega, _, _, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add G H _ _ hG hH => exact Submodule.add_mem _ hG hH
    | smul c G _ hG => exact Submodule.smul_mem _ c hG
  · refine Submodule.span_le.2 ?_
    rintro G ⟨k, hk, S, T, rfl⟩
    exact Submodule.subset_span ⟨k, by omega, S, T, rfl⟩

theorem permDegreeLE_comp {n d : ℕ} {F : Equiv.Perm (Fin n) → ℝ}
    (hF : F ∈ permDegreeLE n d) (τ σ : Equiv.Perm (Fin n)) :
    (fun π => F (τ * π * σ)) ∈ permDegreeLE n d := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
      obtain ⟨k, hk, S, T, rfl⟩ := hG
      rw [permMonomial_comp]
      exact Submodule.subset_span ⟨k, hk, _, _, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add G H _ _ hG hH =>
      change (fun π => G (τ * π * σ) + H (τ * π * σ)) ∈ permDegreeLE n d
      exact Submodule.add_mem _ hG hH
  | smul c G _ hG =>
      change (fun π => c * G (τ * π * σ)) ∈ permDegreeLE n d
      exact Submodule.smul_mem _ c hG

/-- `E_{π : π(S) = T}[F(π)²]`, the conditional second moment of `TR19-141` Definition 2.8. -/
def permCondSq {k n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (S T : OrderedTuple k n) : ℝ :=
  (∑ π ∈ univ.filter fun π : Equiv.Perm (Fin n) => ∀ a, π (S.1 a) = T.1 a, F π ^ 2)
    / ((univ.filter fun π : Equiv.Perm (Fin n) => ∀ a, π (S.1 a) = T.1 a).card : ℝ)

/-- **`ε`-pseudo-randomness on `S_n`** (`TR19-141` Definition 2.8). -/
def IsPseudoRandomPerm {n : ℕ} (d : ℕ) (ε : ℝ) (F : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∀ S T : OrderedTuple d n, permCondSq F S T ≤ ε

/-- Every ordered source/target tuple pair extends to a permutation. -/
theorem exists_perm_apply_orderedTuple {k n : ℕ} (S T : OrderedTuple k n) :
    ∃ π : Equiv.Perm (Fin n), ∀ a, π (S.1 a) = T.1 a := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair S.1 T.1 S.2 T.2
  exact ⟨π, hπ⟩

/-- On its own conditioning fibre, a scalar monomial has constant second moment `c²`. -/
theorem permCondSq_smul_permMonomial_eq {k n : ℕ} (c : ℝ)
    (S T : OrderedTuple k n) :
    permCondSq (fun π => c * permMonomial S T π) S T = c ^ 2 := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π : Equiv.Perm (Fin n) => ∀ a, π (S.1 a) = T.1 a
  have hU : U.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple S T
    exact ⟨π, by simp [U, hπ]⟩
  have hUcard : (U.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hU)
  have hsum :
      (∑ π ∈ U, (c * permMonomial S T π) ^ 2) = (U.card : ℝ) * c ^ 2 := by
    calc
      (∑ π ∈ U, (c * permMonomial S T π) ^ 2) = ∑ π ∈ U, c ^ 2 := by
        apply Finset.sum_congr rfl
        intro π hπ
        have hcond : ∀ a, π (S.1 a) = T.1 a := by
          simpa [U] using hπ
        simp [permMonomial, hcond]
      _ = (U.card : ℝ) * c ^ 2 := by
        simp [nsmul_eq_mul]
  change (∑ π ∈ U, (c * permMonomial S T π) ^ 2) / (U.card : ℝ) = c ^ 2
  rw [hsum]
  field_simp [hUcard]

/-- Theorem 2.9 for a single scaled monomial `c · 1_{π(S) = T}`.  A general function of degree `d`
is a combination of many monomials, and the general theorem must control their interactions. -/
theorem hypercontractivity_symmetricGroup_monomial {n d : ℕ} {ε : ℝ} (c : ℝ)
    (S T : OrderedTuple d n)
    (hpr : IsPseudoRandomPerm d ε (fun π => c * permMonomial S T π)) :
    (∑ π : Equiv.Perm (Fin n), (c * permMonomial S T π) ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ 2 ^ (40 * d ^ 2) * ε ^ 2 := by
  have hcond : c ^ 2 ≤ ε := by
    have h := hpr S T
    rw [permCondSq_smul_permMonomial_eq] at h
    exact h
  have hfour : c ^ 4 ≤ ε ^ 2 := by
    have hsq : c ^ 2 * c ^ 2 ≤ ε * ε :=
      mul_self_le_mul_self (sq_nonneg c) hcond
    calc
      c ^ 4 = c ^ 2 * c ^ 2 := by ring
      _ ≤ ε * ε := hsq
      _ = ε ^ 2 := by ring
  have hpoint : ∀ π : Equiv.Perm (Fin n),
      (c * permMonomial S T π) ^ 4 ≤ c ^ 4 := by
    intro π
    by_cases hπ : ∀ a, π (S.1 a) = T.1 a
    · simp [permMonomial, hπ]
    · simp [permMonomial, hπ]
      positivity
  have hsum :
      (∑ π : Equiv.Perm (Fin n), (c * permMonomial S T π) ^ 4) ≤
        ∑ π : Equiv.Perm (Fin n), c ^ 4 :=
    Finset.sum_le_sum (fun π _ => hpoint π)
  have hcardpos : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    positivity
  have havg :
      (∑ π : Equiv.Perm (Fin n), (c * permMonomial S T π) ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ c ^ 4 := by
    calc
      (∑ π : Equiv.Perm (Fin n), (c * permMonomial S T π) ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
          (∑ π : Equiv.Perm (Fin n), c ^ 4) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hcardpos)
      _ = c ^ 4 := by simp
  have hconstant : (1 : ℝ) ≤ (2 : ℝ) ^ (40 * d ^ 2) := by
    exact one_le_pow₀ (by norm_num)
  calc
    (∑ π : Equiv.Perm (Fin n), (c * permMonomial S T π) ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ c ^ 4 := havg
    _ ≤ ε ^ 2 := hfour
    _ = 1 * ε ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (40 * d ^ 2) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hconstant (sq_nonneg ε)

/-- Conditioning on a full source/target tuple leaves exactly one permutation. -/
theorem permCondSq_full_eq {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    permCondSq F
        (⟨id, Function.injective_id⟩ : OrderedTuple n n)
        (⟨π, π.injective⟩ : OrderedTuple n n) = F π ^ 2 := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun ρ : Equiv.Perm (Fin n) => ∀ a, ρ a = π a
  have hU : U = {π} := by
    ext ρ
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact Equiv.ext h
    · intro h
      subst ρ
      intro a
      rfl
  change (∑ ρ ∈ U, F ρ ^ 2) / (U.card : ℝ) = F π ^ 2
  rw [hU]
  simp

/-- Conditioning on all but one source/target coordinate also leaves exactly one permutation. -/
theorem permCondSq_castSucc_eq {m : ℕ} (F : Equiv.Perm (Fin (m + 1)) → ℝ)
    (π : Equiv.Perm (Fin (m + 1))) :
    permCondSq F
        (⟨Fin.castSucc, Fin.castSucc_injective m⟩ : OrderedTuple m (m + 1))
        (⟨fun a : Fin m => π (Fin.castSucc a),
          π.injective.comp (Fin.castSucc_injective m)⟩ : OrderedTuple m (m + 1)) =
      F π ^ 2 := by
  classical
  let U : Finset (Equiv.Perm (Fin (m + 1))) :=
    univ.filter fun ρ : Equiv.Perm (Fin (m + 1)) =>
      ∀ a : Fin m, ρ (Fin.castSucc a) = π (Fin.castSucc a)
  have hU : U = {π} := by
    ext ρ
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply Equiv.ext
      intro x
      obtain ⟨a, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last x
      · exact h a
      · obtain ⟨b, hb⟩ := π.surjective (ρ (Fin.last m))
        obtain ⟨b, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last b
        · exfalso
          apply Fin.castSucc_ne_last b
          apply ρ.injective
          exact (h b).trans hb
        · exact hb.symm
    · intro h
      subst ρ
      intro a
      rfl
  change (∑ ρ ∈ U, F ρ ^ 2) / (U.card : ℝ) = F π ^ 2
  rw [hU]
  simp

/-- The canonical all-but-two conditioning fibre has exactly two permutations. -/
theorem card_permTwoTailFiber_eq_two {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) :
    let U : Finset (Equiv.Perm (Fin (m + 2))) :=
      univ.filter fun ρ : Equiv.Perm (Fin (m + 2)) =>
        ∀ i : Fin m, ρ (Fin.castSucc (Fin.castSucc i)) =
          π (Fin.castSucc (Fin.castSucc i))
    U.card = 2 := by
  classical
  dsimp
  let a : Fin (m + 2) := Fin.castSucc (Fin.last m)
  let b : Fin (m + 2) := Fin.last (m + 1)
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap a b
  let U : Finset (Equiv.Perm (Fin (m + 2))) :=
    univ.filter fun ρ : Equiv.Perm (Fin (m + 2)) =>
      ∀ i : Fin m, ρ (Fin.castSucc (Fin.castSucc i)) =
        π (Fin.castSucc (Fin.castSucc i))
  have hs0a (i : Fin m) :
      (Fin.castSucc (Fin.castSucc i) : Fin (m + 2)) ≠ a := by
    dsimp [a]
    intro he
    apply Fin.castSucc_ne_last i
    exact Fin.castSucc_inj.mp he
  have hs0b (i : Fin m) :
      (Fin.castSucc (Fin.castSucc i) : Fin (m + 2)) ≠ b := by
    dsimp [b]
    exact Fin.castSucc_ne_last (Fin.castSucc i)
  have hab : a ≠ b := by
    dsimp [a, b]
    exact Fin.castSucc_ne_last (Fin.last m)
  have hprefix (ρ π : Equiv.Perm (Fin (m + 2)))
      (h : ∀ i : Fin m, ρ (Fin.castSucc (Fin.castSucc i)) =
        π (Fin.castSucc (Fin.castSucc i))) :
      ρ = π ∨ ρ = π * Equiv.swap a b := by
    by_cases hpa : ρ a = π a
    · left
      apply Equiv.ext
      intro x
      obtain ⟨y, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last x
      · obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last y
        · exact h i
        · exact hpa
      · obtain ⟨z, hz⟩ := π.surjective (ρ b)
        obtain ⟨y, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last z
        · obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last y
          · exfalso
            apply hs0b i
            apply ρ.injective
            exact (h i).trans hz
          · exfalso
            apply hab
            apply ρ.injective
            exact hpa.trans hz
        · exact hz.symm
    · have ha_alt : ρ a = π b := by
        obtain ⟨z, hz⟩ := π.surjective (ρ a)
        obtain ⟨y, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last z
        · obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last y
          · exfalso
            apply hs0a i
            apply ρ.injective
            exact (h i).trans hz
          · exfalso
            exact hpa hz.symm
        · exact hz.symm
      have hb_alt : ρ b = π a := by
        obtain ⟨z, hz⟩ := π.surjective (ρ b)
        obtain ⟨y, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last z
        · obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last y
          · exfalso
            apply hs0b i
            apply ρ.injective
            exact (h i).trans hz
          · exact hz.symm
        · exfalso
          apply hab
          apply ρ.injective
          exact ha_alt.trans hz
      right
      apply Equiv.ext
      intro x
      obtain ⟨y, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last x
      · obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last y
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
            (by exact hs0a i) (by exact hs0b i)]
          exact h i
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          exact ha_alt
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact hb_alt
  have hupper : U.card ≤ 2 := by
    have hsub : U ⊆ {π, π * σ} := by
      intro ρ hρ
      have hpref : ∀ i : Fin m, ρ (Fin.castSucc (Fin.castSucc i)) =
          π (Fin.castSucc (Fin.castSucc i)) := by
        simpa [U] using hρ
      rcases hprefix ρ π hpref with hρ | hρ
      · simp [hρ]
      · simp [hρ, σ, a, b]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hne : π ≠ π * σ := by
    intro heq
    have hval := congrArg (fun ρ : Equiv.Perm (Fin (m + 2)) => ρ a) heq
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hval
    apply hab
    exact π.injective hval
  have hlower : 2 ≤ U.card := by
    have hsub : {π, π * σ} ⊆ U := by
      intro ρ hρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl
      · simp [U]
      · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
          (by exact hs0a i) (by exact hs0b i)]
    have hcardpair : ({π, π * σ} : Finset (Equiv.Perm (Fin (m + 2)))).card = 2 := by
      simp [hne]
    calc
      2 = ({π, π * σ} : Finset (Equiv.Perm (Fin (m + 2)))).card := hcardpair.symm
      _ ≤ U.card := Finset.card_le_card hsub
  exact Nat.le_antisymm hupper hlower

/-- The canonical all-but-three conditioning fibre has exactly six permutations. -/
theorem card_permThreeTailFiber_eq_six {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) :
    let U : Finset (Equiv.Perm (Fin (m + 3))) :=
      univ.filter fun ρ : Equiv.Perm (Fin (m + 3)) =>
        ∀ i : Fin m, ρ (Fin.castSucc (Fin.castSucc (Fin.castSucc i))) =
          π (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
    U.card = 6 := by
  classical
  dsimp
  let P : Fin m → Fin (m + 3) :=
    fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i))
  let Q : Fin m → Fin (m + 3) := fun i => π (P i)
  have hP : Function.Injective P :=
    (Fin.castSucc_injective (m + 2)).comp
      ((Fin.castSucc_injective (m + 1)).comp (Fin.castSucc_injective m))
  have hQ : Function.Injective Q := π.injective.comp hP
  let s : Set (Fin (m + 3)) := Set.range P
  let t : Set (Fin (m + 3)) := Set.range Q
  let eP : Fin m ≃ s := Equiv.ofInjective P hP
  let eQ : Fin m ≃ t := Equiv.ofInjective Q hQ
  let e₀ : s ≃ t := eP.symm.trans eQ
  let U : Finset (Equiv.Perm (Fin (m + 3))) :=
    univ.filter fun ρ : Equiv.Perm (Fin (m + 3)) =>
      ∀ i : Fin m, ρ (P i) = Q i
  let UType := {ρ : Equiv.Perm (Fin (m + 3)) // ∀ i : Fin m, ρ (P i) = Q i}
  let Fiber := {e : Equiv.Perm (Fin (m + 3)) // ∀ x : s, e x = e₀ x}
  let : Finite Fiber :=
    Finite.of_injective (fun e => e.1) (by
      intro e₁ e₂ h
      exact Subtype.ext h)
  let : Fintype Fiber := Fintype.ofFinite _
  let : Fintype s := Fintype.ofFinite _
  let : Fintype t := Fintype.ofFinite _
  let : Fintype (sᶜ : Set (Fin (m + 3))) := Fintype.ofFinite _
  let : Fintype (tᶜ : Set (Fin (m + 3))) := Fintype.ofFinite _
  have hs : Fintype.card s = m := by
    have h := Fintype.card_congr eP
    simpa using h.symm
  have ht : Fintype.card t = m := by
    have h := Fintype.card_congr eQ
    simpa using h.symm
  have hsc' :
      Fintype.card {x : Fin (m + 3) // ¬ x ∈ s} =
        Fintype.card (Fin (m + 3)) - Fintype.card s :=
    Fintype.card_subtype_compl (fun x : Fin (m + 3) => x ∈ s)
  have htc' :
      Fintype.card {x : Fin (m + 3) // ¬ x ∈ t} =
        Fintype.card (Fin (m + 3)) - Fintype.card t :=
    Fintype.card_subtype_compl (fun x : Fin (m + 3) => x ∈ t)
  have hsc : Fintype.card (sᶜ : Set (Fin (m + 3))) = 3 := by
    calc
      Fintype.card (sᶜ : Set (Fin (m + 3))) =
          Fintype.card {x : Fin (m + 3) // ¬ x ∈ s} :=
        Fintype.card_congr (Set.equivOfEq (by ext x; rfl))
      _ = Fintype.card (Fin (m + 3)) - Fintype.card s := hsc'
      _ = 3 := by rw [hs]; simp
  have htc : Fintype.card (tᶜ : Set (Fin (m + 3))) = 3 := by
    calc
      Fintype.card (tᶜ : Set (Fin (m + 3))) =
          Fintype.card {x : Fin (m + 3) // ¬ x ∈ t} :=
        Fintype.card_congr (Set.equivOfEq (by ext x; rfl))
      _ = Fintype.card (Fin (m + 3)) - Fintype.card t := htc'
      _ = 3 := by rw [ht]; simp
  have he0 (i : Fin m) :
      e₀ (⟨P i, ⟨i, rfl⟩⟩ : s) = (⟨Q i, ⟨i, rfl⟩⟩ : t) := by
    change eQ (eP.symm (⟨P i, ⟨i, rfl⟩⟩ : s)) =
      (⟨Q i, ⟨i, rfl⟩⟩ : t)
    have hEP : (⟨P i, ⟨i, rfl⟩⟩ : s) = eP i := by
      rfl
    rw [hEP, eP.symm_apply_apply]
    rfl
  have hiff (ρ : Equiv.Perm (Fin (m + 3))) :
      (∀ i : Fin m, ρ (P i) = Q i) ↔
        (∀ x : s, ρ x = e₀ x) := by
    constructor
    · intro h x
      obtain ⟨i, hi⟩ := x.property
      have hx : x = (⟨P i, ⟨i, rfl⟩⟩ : s) := by
        apply Subtype.ext
        exact hi.symm
      rw [hx, he0]
      exact h i
    · intro h i
      have hx := h (⟨P i, ⟨i, rfl⟩⟩ : s)
      rw [he0] at hx
      exact hx
  let eU : UType ≃ Fiber :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun ρ => hiff ρ)
  have hFiber : Fintype.card Fiber = 6 := by
    have eCompAll : Fiber ≃
        ((sᶜ : Set (Fin (m + 3))) ≃ (tᶜ : Set (Fin (m + 3)))) := by
      dsimp [Fiber]
      exact Equiv.Set.compl e₀
    let eExt : Fiber := ⟨e₀.extendSubtype, by
      intro x
      exact Equiv.extendSubtype_apply_of_mem e₀ x x.property⟩
    let eComp : (sᶜ : Set (Fin (m + 3))) ≃ (tᶜ : Set (Fin (m + 3))) :=
      eCompAll eExt
    calc
      Fintype.card Fiber =
          Fintype.card ((sᶜ : Set (Fin (m + 3))) ≃ (tᶜ : Set (Fin (m + 3)))) :=
        Fintype.card_congr eCompAll
      _ = Nat.factorial (Fintype.card (sᶜ : Set (Fin (m + 3)))) := by
        exact Fintype.card_equiv eComp
      _ = 6 := by rw [hsc]; norm_num
  have hUType : Fintype.card UType = 6 := by
    rw [Fintype.card_congr eU, hFiber]
  have hUcard : U.card = 6 := by
    have hcard := Fintype.card_subtype
      (fun ρ : Equiv.Perm (Fin (m + 3)) =>
        ∀ i : Fin m, ρ (P i) = Q i)
    simpa [U] using hcard.symm.trans hUType
  simpa [U, P, Q] using hUcard

/-- The permutations agreeing with `π` on the first `m` points form a fibre of size `k!`. -/
theorem card_permPrefixFiber_eq_factorial {m k : ℕ} (π : Equiv.Perm (Fin (m + k))) :
    let U : Finset (Equiv.Perm (Fin (m + k))) :=
      univ.filter fun ρ : Equiv.Perm (Fin (m + k)) =>
        ∀ i : Fin m, ρ (Fin.castAdd k i) = π (Fin.castAdd k i)
    U.card = Nat.factorial k := by
  classical
  dsimp
  let P : Fin m → Fin (m + k) := Fin.castAdd k
  let Q : Fin m → Fin (m + k) := fun i => π (P i)
  have hP : Function.Injective P := Fin.castAdd_injective m k
  have hQ : Function.Injective Q := π.injective.comp hP
  let s : Set (Fin (m + k)) := Set.range P
  let t : Set (Fin (m + k)) := Set.range Q
  let eP : Fin m ≃ s := Equiv.ofInjective P hP
  let eQ : Fin m ≃ t := Equiv.ofInjective Q hQ
  let e₀ : s ≃ t := eP.symm.trans eQ
  let U : Finset (Equiv.Perm (Fin (m + k))) :=
    univ.filter fun ρ : Equiv.Perm (Fin (m + k)) =>
      ∀ i : Fin m, ρ (P i) = Q i
  let UType := {ρ : Equiv.Perm (Fin (m + k)) // ∀ i : Fin m, ρ (P i) = Q i}
  let Fiber := {e : Equiv.Perm (Fin (m + k)) // ∀ x : s, e x = e₀ x}
  let : Finite Fiber :=
    Finite.of_injective (fun e => e.1) (by
      intro e₁ e₂ h
      exact Subtype.ext h)
  let : Fintype Fiber := Fintype.ofFinite _
  let : Fintype s := Fintype.ofFinite _
  let : Fintype t := Fintype.ofFinite _
  let : Fintype (sᶜ : Set (Fin (m + k))) := Fintype.ofFinite _
  let : Fintype (tᶜ : Set (Fin (m + k))) := Fintype.ofFinite _
  have hs : Fintype.card s = m := by
    have h := Fintype.card_congr eP
    simpa using h.symm
  have ht : Fintype.card t = m := by
    have h := Fintype.card_congr eQ
    simpa using h.symm
  have hsc' :
      Fintype.card {x : Fin (m + k) // ¬ x ∈ s} =
        Fintype.card (Fin (m + k)) - Fintype.card s :=
    Fintype.card_subtype_compl (fun x : Fin (m + k) => x ∈ s)
  have htc' :
      Fintype.card {x : Fin (m + k) // ¬ x ∈ t} =
        Fintype.card (Fin (m + k)) - Fintype.card t :=
    Fintype.card_subtype_compl (fun x : Fin (m + k) => x ∈ t)
  have hsc : Fintype.card (sᶜ : Set (Fin (m + k))) = k := by
    calc
      Fintype.card (sᶜ : Set (Fin (m + k))) =
          Fintype.card {x : Fin (m + k) // ¬ x ∈ s} :=
        Fintype.card_congr (Set.equivOfEq (by ext x; rfl))
      _ = Fintype.card (Fin (m + k)) - Fintype.card s := hsc'
      _ = k := by rw [hs]; simp
  have htc : Fintype.card (tᶜ : Set (Fin (m + k))) = k := by
    calc
      Fintype.card (tᶜ : Set (Fin (m + k))) =
          Fintype.card {x : Fin (m + k) // ¬ x ∈ t} :=
        Fintype.card_congr (Set.equivOfEq (by ext x; rfl))
      _ = Fintype.card (Fin (m + k)) - Fintype.card t := htc'
      _ = k := by rw [ht]; simp
  have he0 (i : Fin m) :
      e₀ (⟨P i, ⟨i, rfl⟩⟩ : s) = (⟨Q i, ⟨i, rfl⟩⟩ : t) := by
    change eQ (eP.symm (⟨P i, ⟨i, rfl⟩⟩ : s)) =
      (⟨Q i, ⟨i, rfl⟩⟩ : t)
    have hEP : (⟨P i, ⟨i, rfl⟩⟩ : s) = eP i := by
      rfl
    rw [hEP, eP.symm_apply_apply]
    rfl
  have hiff (ρ : Equiv.Perm (Fin (m + k))) :
      (∀ i : Fin m, ρ (P i) = Q i) ↔
        (∀ x : s, ρ x = e₀ x) := by
    constructor
    · intro h x
      obtain ⟨i, hi⟩ := x.property
      have hx : x = (⟨P i, ⟨i, rfl⟩⟩ : s) := by
        apply Subtype.ext
        exact hi.symm
      rw [hx, he0]
      exact h i
    · intro h i
      have hx := h (⟨P i, ⟨i, rfl⟩⟩ : s)
      rw [he0] at hx
      exact hx
  let eU : UType ≃ Fiber :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun ρ => hiff ρ)
  have hFiber : Fintype.card Fiber = Nat.factorial k := by
    have eCompAll : Fiber ≃
        ((sᶜ : Set (Fin (m + k))) ≃ (tᶜ : Set (Fin (m + k)))) := by
      dsimp [Fiber]
      exact Equiv.Set.compl e₀
    let eExt : Fiber := ⟨e₀.extendSubtype, by
      intro x
      exact Equiv.extendSubtype_apply_of_mem e₀ x x.property⟩
    let eComp : (sᶜ : Set (Fin (m + k))) ≃ (tᶜ : Set (Fin (m + k))) :=
      eCompAll eExt
    calc
      Fintype.card Fiber =
          Fintype.card ((sᶜ : Set (Fin (m + k))) ≃ (tᶜ : Set (Fin (m + k)))) :=
        Fintype.card_congr eCompAll
      _ = Nat.factorial (Fintype.card (sᶜ : Set (Fin (m + k)))) := by
        exact Fintype.card_equiv eComp
      _ = Nat.factorial k := by rw [hsc]
  have hUType : Fintype.card UType = Nat.factorial k := by
    rw [Fintype.card_congr eU, hFiber]
  have hUcard : U.card = Nat.factorial k := by
    have hcard := Fintype.card_subtype
      (fun ρ : Equiv.Perm (Fin (m + k)) =>
        ∀ i : Fin m, ρ (P i) = Q i)
    simpa [U] using hcard.symm.trans hUType
  simpa [U, P, Q] using hUcard

/-- Theorem 2.9 at full degree `d = n`.  Every full conditioning fibre is a singleton, so
pseudo-randomness bounds `F²` pointwise; no degree expansion is needed. -/
theorem hypercontractivity_symmetricGroup_top_degree {n : ℕ} {ε : ℝ}
    (F : Equiv.Perm (Fin n) → ℝ) (hpr : IsPseudoRandomPerm n ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ 2 ^ (40 * n ^ 2) * ε ^ 2 := by
  have hpoint : ∀ π : Equiv.Perm (Fin n), F π ^ 2 ≤ ε := by
    intro π
    have h := hpr
      (⟨id, Function.injective_id⟩ : OrderedTuple n n)
      (⟨π, π.injective⟩ : OrderedTuple n n)
    rw [permCondSq_full_eq] at h
    exact h
  have hfourpoint : ∀ π : Equiv.Perm (Fin n), F π ^ 4 ≤ ε ^ 2 := by
    intro π
    have hsq : F π ^ 2 * F π ^ 2 ≤ ε * ε :=
      mul_self_le_mul_self (sq_nonneg (F π)) (hpoint π)
    calc
      F π ^ 4 = F π ^ 2 * F π ^ 2 := by ring
      _ ≤ ε * ε := hsq
      _ = ε ^ 2 := by ring
  have hsum :
      (∑ π : Equiv.Perm (Fin n), F π ^ 4) ≤
        ∑ π : Equiv.Perm (Fin n), ε ^ 2 :=
    Finset.sum_le_sum (fun π _ => hfourpoint π)
  have hcardpos : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    positivity
  have havg :
      (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε ^ 2 := by
    calc
      (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
          (∑ π : Equiv.Perm (Fin n), ε ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hcardpos)
      _ = ε ^ 2 := by simp
  have hconstant : (1 : ℝ) ≤ (2 : ℝ) ^ (40 * n ^ 2) := by
    exact one_le_pow₀ (by norm_num)
  calc
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε ^ 2 := havg
    _ = 1 * ε ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (40 * n ^ 2) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hconstant (sq_nonneg ε)

/-- Theorem 2.9 in degree zero.  The degree-zero space contains only constant functions, so the
pseudo-randomness condition is exactly the required second-moment bound. -/
theorem hypercontractivity_symmetricGroup_degree_zero {n : ℕ} {ε : ℝ}
    (F : Equiv.Perm (Fin n) → ℝ)
    (hdeg : F ∈ permDegreeLE n 0) (hpr : IsPseudoRandomPerm 0 ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ 2 ^ (40 * (0 : ℕ) ^ 2) * ε ^ 2 := by
  classical
  have hconst_of_mem :
      ∀ G : Equiv.Perm (Fin n) → ℝ, G ∈ permDegreeLE n 0 →
        ∃ c : ℝ, G = fun _ => c := by
    intro G hG0
    induction hG0 using Submodule.span_induction with
    | mem G hG =>
        obtain ⟨k, hk, S, T, rfl⟩ := hG
        have hk0 : k = 0 := by omega
        subst k
        refine ⟨1, ?_⟩
        funext π
        simp [permMonomial]
    | zero =>
        refine ⟨0, ?_⟩
        rfl
    | add G H _ _ hG hH =>
        obtain ⟨c, hc⟩ := hG
        obtain ⟨d, hd⟩ := hH
        refine ⟨c + d, ?_⟩
        funext π
        change G π + H π = c + d
        rw [hc, hd]
    | smul b G _ hG =>
        obtain ⟨c, hc⟩ := hG
        refine ⟨b * c, ?_⟩
        funext π
        change b * G π = b * c
        rw [hc]
  obtain ⟨c, hc⟩ := hconst_of_mem F hdeg
  let S0 : OrderedTuple 0 n :=
    ⟨Fin.elim0, by intro a; exact Fin.elim0 a⟩
  let T0 : OrderedTuple 0 n :=
    ⟨Fin.elim0, by intro a; exact Fin.elim0 a⟩
  have hcond : c ^ 2 ≤ ε := by
    have h := hpr S0 T0
    simpa [permCondSq, hc, S0, T0] using h
  have hfour : c ^ 4 ≤ ε ^ 2 := by
    have hsq : c ^ 2 * c ^ 2 ≤ ε * ε :=
      mul_self_le_mul_self (sq_nonneg c) hcond
    calc
      c ^ 4 = c ^ 2 * c ^ 2 := by ring
      _ ≤ ε * ε := hsq
      _ = ε ^ 2 := by ring
  calc
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = c ^ 4 := by
          simp [hc]
    _ ≤ ε ^ 2 := hfour
    _ = 2 ^ (40 * (0 : ℕ) ^ 2) * ε ^ 2 := by norm_num

/-- Theorem 2.9 on `S_{d+k}` whenever `(k!)² ≤ 2^{40 d²}`: the fibres of the first `d` coordinates
have `k!` elements, and the resulting pointwise bound fits inside the theorem's constant. -/
theorem hypercontractivity_symmetricGroup_prefix_endpoint {d k : ℕ} {ε : ℝ}
    (F : Equiv.Perm (Fin (d + k)) → ℝ)
    (hpr : IsPseudoRandomPerm d ε F)
    (hfactor : (Nat.factorial k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (40 * d ^ 2)) :
    (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ)
      ≤ 2 ^ (40 * d ^ 2) * ε ^ 2 := by
  let U (π : Equiv.Perm (Fin (d + k))) : Finset (Equiv.Perm (Fin (d + k))) :=
    univ.filter fun ρ : Equiv.Perm (Fin (d + k)) =>
      ∀ i : Fin d, ρ (Fin.castAdd k i) = π (Fin.castAdd k i)
  have hcard (π : Equiv.Perm (Fin (d + k))) : (U π).card = Nat.factorial k := by
    dsimp [U]
    simpa using card_permPrefixFiber_eq_factorial π
  have hcardpos (π : Equiv.Perm (Fin (d + k))) : 0 < (U π).card := by
    rw [hcard]
    exact Nat.factorial_pos k
  have hpoint :
      ∀ π : Equiv.Perm (Fin (d + k)),
        F π ^ 4 ≤ (Nat.factorial k : ℝ) ^ 2 * ε ^ 2 := by
    intro π
    have hcond : (∑ ρ ∈ U π, F ρ ^ 2) / ((U π).card : ℝ) ≤ ε := by
      have h := hpr
        (⟨Fin.castAdd k, Fin.castAdd_injective d k⟩ : OrderedTuple d (d + k))
        (⟨fun i : Fin d => π (Fin.castAdd k i),
          π.injective.comp (Fin.castAdd_injective d k)⟩ : OrderedTuple d (d + k))
      simpa [permCondSq, U] using h
    have hsum : ∑ ρ ∈ U π, F ρ ^ 2 ≤ ε * ((U π).card : ℝ) := by
      exact (div_le_iff₀ (by exact_mod_cast hcardpos π)).mp hcond
    have hsum0 : 0 ≤ ∑ ρ ∈ U π, F ρ ^ 2 := by
      exact Finset.sum_nonneg (fun ρ _ => sq_nonneg _)
    have havg0 : 0 ≤ (∑ ρ ∈ U π, F ρ ^ 2) / ((U π).card : ℝ) := by
      exact div_nonneg hsum0 (by positivity)
    have hε0 : 0 ≤ ε := havg0.trans hcond
    have hXleY : F π ^ 2 ≤ ∑ ρ ∈ U π, F ρ ^ 2 := by
      exact Finset.single_le_sum (fun ρ _ => sq_nonneg _) (by simp [U])
    have hcardreal : ((U π).card : ℝ) = (Nat.factorial k : ℝ) := by
      exact_mod_cast hcard π
    have hYle :
        (∑ ρ ∈ U π, F ρ ^ 2) ≤ (Nat.factorial k : ℝ) * ε := by
      calc
        (∑ ρ ∈ U π, F ρ ^ 2) ≤ ε * ((U π).card : ℝ) := hsum
        _ = ε * (Nat.factorial k : ℝ) := by rw [hcardreal]
        _ = (Nat.factorial k : ℝ) * ε := by ring
    have hX2leY2 :
        (F π ^ 2) ^ 2 ≤ (∑ ρ ∈ U π, F ρ ^ 2) ^ 2 := by
      simpa [pow_two] using
        (mul_self_le_mul_self (sq_nonneg (F π)) hXleY)
    have hY2le :
        (∑ ρ ∈ U π, F ρ ^ 2) ^ 2 ≤
          ((Nat.factorial k : ℝ) * ε) ^ 2 := by
      simpa [pow_two] using (mul_self_le_mul_self hsum0 hYle)
    calc
      F π ^ 4 = (F π ^ 2) ^ 2 := by ring
      _ ≤ (∑ ρ ∈ U π, F ρ ^ 2) ^ 2 := hX2leY2
      _ ≤ ((Nat.factorial k : ℝ) * ε) ^ 2 := hY2le
      _ = (Nat.factorial k : ℝ) ^ 2 * ε ^ 2 := by ring
  have hsum :
      (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 4) ≤
        ∑ π : Equiv.Perm (Fin (d + k)),
          (Nat.factorial k : ℝ) ^ 2 * ε ^ 2 :=
    Finset.sum_le_sum (fun π _ => hpoint π)
  have hcardpos' : 0 < (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) := by
    positivity
  have havg :
      (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) ≤
        (Nat.factorial k : ℝ) ^ 2 * ε ^ 2 := by
    calc
      (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 4) /
            (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) ≤
          (∑ π : Equiv.Perm (Fin (d + k)),
              (Nat.factorial k : ℝ) ^ 2 * ε ^ 2) /
            (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hcardpos')
      _ = (Nat.factorial k : ℝ) ^ 2 * ε ^ 2 := by simp
  calc
    (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) ≤
      (Nat.factorial k : ℝ) ^ 2 * ε ^ 2 := havg
    _ ≤ 2 ^ (40 * d ^ 2) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hfactor (sq_nonneg ε)

/-! ### Theorem 2.9: source and normalizations

`hypercontractivity_symmetricGroup` is stated in `Slice.SymmetricGroup.Theorem29`, downstream of
this file: its proof uses `Slice.SymmetricGroup.AnalyticGlobal`, which imports the definitions
and estimates here.

The proof follows the direct approach of FKLM, §6, whose targets are Theorem 6.8 and
Corollary 6.12.  It uses finite combinatorics and Boolean-cube Fourier analysis.  (The coupling
approach of FKLM §3/§5 needs symmetric-group representation theory and an `n²`-step greedy
coupling.)

The main ingredients are:

* the normalized coefficients and coordinate symmetry in this file, and the layered normalized
  representation of `Slice.SymmetricGroup.NormalizedRepresentation`, constructed by an
  orthogonal-complement argument;
* the `p = 1/n` lift of `Slice.SymmetricGroup.PBiased.Lift`, its character expansion, and
  `cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper`;
* the one-coordinate estimate of `Slice.SymmetricGroup.PBiased.KLLMEndpoint` and the
  `p`-biased fourth-moment bound `kllm_pBiased_fourth_moment_bound` of Keevash–Lifshitz–Long–Minzer.

FKLM's theorem does not apply verbatim, for the following reasons:

* `IsPseudoRandomPerm d ε F` bounds conditional second moments by `ε` on restrictions of exactly
  `d` coordinates.  FKLM's parameter is `ε²`, its bounded-global condition ranges over at most
  `d` coordinates, and its reasonability theorem uses `2d`.  Averaging over extensions handles
  shorter restrictions; `permCondSq_le_of_pseudoRandomPerm_amplified` handles up to `2d`
  coordinates with loss `2^(10*d)` under `4*d ≤ n`.
* Restriction bounds must be compared with analytic influences of the normalized coefficients.
  FKLM state this comparison as a remark; the version with constant one is false.
  `Slice.SymmetricGroup.DegreeOne.Sharpness` gives the shifted-dictator counterexample and
  `Slice.SymmetricGroup.DegreeOne.Endpoint` the degree-one comparison with loss four.
* Corollary 6.12 has an unspecified constant in `2^{C·d log d}`, asymptotic factors, and a
  large-dimension requirement.  The statement here has the explicit constant `2^{40 d²}` for
  `d ≤ n`.  Homogeneous-layer estimates must also be combined to treat the filtered space
  `permDegreeLE n d`.

The corrections to FKLM recorded in `ERRATA.md` affect these normalizations:

* E227: the `p`-biased fourth-moment theorem needs a noise operator.  Without it,
  `g(x) = x_i - p` is a counterexample for small `p`, including the application `p = 1/n`.
* E225: analytic influence uses `n^{-r}`, not `n^{-(r+s)}`.
* E226: the symmetric-group bound needs a `2^{O(d)}` prefactor, even at degree one.
* E223: item 2 of Claim 6.3 (the coefficient change) is false (`n = 3`, `t = 2`); its
  noncommuting projections do not justify the printed induction.  The orthogonal-complement
  proof of the normalized representation avoids that induction.

For the homogeneous degree-`d` lift, `T_ρ g = ρ^d g`, so removing noise gives
`‖g‖₄⁴ = ρ^{-4d}‖T_ρ g‖₄⁴`.  The corrected influence normalization compensates for the
coordinate-dependent noise powers, leaving a `2^{O(d)}` cost to absorb into `2^{40 d²}`.

The proof treats `d = 0`, `d = n`, `n - d ∈ {1,…,9}`, degrees one and two, and `n ≤ 2^(19*d)`
separately.  The remaining case needs a higher-degree comparison between canonical coefficients
and restrictions, with an explicit loss, before the analytic-global fourth-moment estimate
applies.  This is the `TODO(higher-degree-bridge)` in
`exists_analyticallyGlobal_of_pseudoRandom_large` (`Slice.SymmetricGroup.HigherDegreeBridge`).
-/

/-! ## Hypercontractivity on `S_{2n,n}` (`TR19-141` §2.2) -/

/-- A system of `k` *disjoint pairs* in `[2n]`: the paper's
`S = (i₁, i₁', …, i_k, i_k') ∈ [2n]_{2k}`, written as two families with all `2k` entries distinct. -/
def IsPairSystem {k n : ℕ} (S₁ S₂ : Fin k → Fin (2 * n)) : Prop :=
  Function.Injective fun p : Fin k × Bool => if p.2 then S₁ p.1 else S₂ p.1

/-- The "monomial" `1_{π(S) = T}` on `S_{2n,n}` (`TR19-141` Definition 2.10): `π` maps both
members of the `a`-th pair to `T a`. -/
def twoToOneMonomial {k n : ℕ} (S₁ S₂ : Fin k → Fin (2 * n)) (T : Fin k → Fin n) :
    TwoToOne (Fin (2 * n)) (Fin n) → ℝ :=
  fun π => if ∀ a, π.1 (S₁ a) = T a ∧ π.1 (S₂ a) = T a then 1 else 0

/-- **`V_d(S_{2n,n})`** (`TR19-141` Definition 2.10). -/
def twoToOneDegreeLE (n d : ℕ) : Submodule ℝ (TwoToOne (Fin (2 * n)) (Fin n) → ℝ) :=
  Submodule.span ℝ
    {F | ∃ k, k ≤ d ∧ ∃ S₁ S₂ : Fin k → Fin (2 * n), ∃ T : Fin k → Fin n,
      IsPairSystem S₁ S₂ ∧ Function.Injective T ∧ F = twoToOneMonomial S₁ S₂ T}

/-- The conditional second moment of `TR19-141` Definition 2.11. -/
def twoToOneCondSq {k n : ℕ} (F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ)
    (S₁ S₂ : Fin k → Fin (2 * n)) (T : Fin k → Fin n) : ℝ :=
  (∑ π ∈ univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
      ∀ a, π.1 (S₁ a) = T a ∧ π.1 (S₂ a) = T a, F π ^ 2)
    / ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
      ∀ a, π.1 (S₁ a) = T a ∧ π.1 (S₂ a) = T a).card : ℝ)

/-- **`ε`-pseudo-randomness on `S_{2n,n}`** (`TR19-141` Definition 2.11).

Note the asymmetry the paper flags in Remark 2.12(1): for a degree-`d` function the condition is
imposed at `|S| = 4d`, `|T| = 2d`, not at `|S| = 2d`, `|T| = d`. -/
def IsPseudoRandomTwoToOne {n : ℕ} (d : ℕ) (ε : ℝ) (F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ) :
    Prop :=
  ∀ S₁ S₂ : Fin (2 * d) → Fin (2 * n), ∀ T : Fin (2 * d) → Fin n,
    IsPairSystem S₁ S₂ → Function.Injective T → twoToOneCondSq F S₁ S₂ T ≤ ε
/-! ## Fibre matching for `d`-to-1 maps

All of Theorem 2.13's counting rests on one combinatorial fact: **two `d`-to-1 maps `A → B` that
agree on a set `W` differ by a permutation of `A` fixing `W` pointwise**.  With `W = ∅` this says
that all fibres of the lifting map `S_{2n} ↠ S_{2n,n}` have the same size (the paper's "`2^n`-to-1";
we never need the value `2^n`, only that it is constant).  With `W` the image of a conditioning
tuple it says the same for the *conditioned* lifting map, which is what turns the paper's
"uniformly sampling `π̃` such that `π̃(S̃) = T̃` leads to uniformly sampling `π` …" into a proof. -/

section FibreMatching

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- Off a set `W` on which two `d`-to-1 maps agree, their fibres still have equal size. -/
theorem card_filter_notMem_eq {d : ℕ} {π ρ : A → B} (hπ : IsDToOne d π) (hρ : IsDToOne d ρ)
    {W : Finset A} (hW : ∀ a ∈ W, π a = ρ a) (b : B) :
    (univ.filter fun a => a ∉ W ∧ π a = b).card
      = (univ.filter fun a => a ∉ W ∧ ρ a = b).card := by
  classical
  have hsplit : ∀ f : A → B, (univ.filter fun a => a ∈ W ∧ f a = b).card
      + (univ.filter fun a => a ∉ W ∧ f a = b).card
      = (univ.filter fun a => f a = b).card := by
    intro f
    have e1 : (univ.filter fun a => a ∈ W ∧ f a = b)
        = (univ.filter fun a => f a = b).filter (fun a => a ∈ W) := by
      ext a; simp only [mem_filter, mem_univ, true_and]; tauto
    have e2 : (univ.filter fun a => a ∉ W ∧ f a = b)
        = (univ.filter fun a => f a = b).filter (fun a => a ∉ W) := by
      ext a; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [e1, e2, Finset.card_filter_add_card_filter_not]
  have hWeq : (univ.filter fun a => a ∈ W ∧ π a = b)
      = (univ.filter fun a => a ∈ W ∧ ρ a = b) := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hW a h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hW a h1]; exact h2⟩
  have hπ' := hsplit π
  have hρ' := hsplit ρ
  rw [hπ b] at hπ'
  rw [hρ b] at hρ'
  rw [hWeq] at hπ'
  omega

/-- **Relative fibre matching.**  Two `d`-to-1 maps `π, ρ : A → B` that agree on a finite set `W`
are related by a permutation `σ` of `A` that fixes `W` pointwise: `π ∘ σ = ρ`.

Taking `W = ∅` this is the plain statement that any two `d`-to-1 maps differ by a permutation of
the source. -/
theorem exists_perm_comp_eq_fixing {d : ℕ} {π ρ : A → B} (hπ : IsDToOne d π) (hρ : IsDToOne d ρ)
    {W : Finset A} (hW : ∀ a ∈ W, π a = ρ a) :
    ∃ σ : Equiv.Perm A, (∀ a, π (σ a) = ρ a) ∧ ∀ a ∈ W, σ a = a := by
  classical
  have hcardsub : ∀ (f : A → B) (b : B),
      Fintype.card {a : {x : A // x ∉ W} // f a.1 = b}
        = (univ.filter fun a : A => a ∉ W ∧ f a = b).card := by
    intro f b
    rw [Fintype.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : A => x ∉ W) (fun x : A => f x = b)),
      Fintype.card_subtype]
  have hfib : ∀ b : B,
      Nonempty ({a : {x : A // x ∉ W} // ρ a.1 = b} ≃ {a : {x : A // x ∉ W} // π a.1 = b}) := by
    intro b
    refine Fintype.card_eq.1 ?_
    rw [hcardsub ρ b, hcardsub π b, card_filter_notMem_eq hπ hρ hW b]
  let e : ∀ b : B, {a : {x : A // x ∉ W} // ρ a.1 = b} ≃ {a : {x : A // x ∉ W} // π a.1 = b} :=
    fun b => (hfib b).some
  refine ⟨Equiv.Perm.subtypeCongr (1 : Equiv.Perm {x : A // x ∈ W}) (Equiv.ofFiberEquiv e), ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ W
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ ha]
      simpa using hW a ha
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ ha]
      exact Equiv.ofFiberEquiv_map e ⟨a, ha⟩
  · intro a ha
    rw [Equiv.Perm.subtypeCongr.left_apply _ _ ha]
    rfl

end FibreMatching

/-! ## The lifting `S_{2n} ↠ S_{2n,n}` -/

section Lift

variable {n : ℕ}

/-- The paper's pairing of `[2n]` into the `n` consecutive pairs `{2j-1, 2j}`, i.e. `k ↦ ⌈k/2⌉`.
Formally: the first component of the splitting `Fin (2n) ≃ Fin n × Bool`. -/
def halve (n : ℕ) : Fin (2 * n) → Fin n := fun k => (finTwoMulEquiv n k).1

theorem isDToOne_halve (n : ℕ) : IsDToOne 2 (halve n) :=
  isDToOne_two_of_prodEquiv (finTwoMulEquiv n)

/-- **The lifting map** of `TR19-141` Theorem 2.13, `S_{2n} → S_{2n,n}`: given `π̃`, the 2-to-1
map `π` determined by `π(π̃(2j-1)) = π(π̃(2j)) = j`, i.e. `π = halve ∘ π̃⁻¹`. -/
def liftMap (n : ℕ) (τ : Equiv.Perm (Fin (2 * n))) : TwoToOne (Fin (2 * n)) (Fin n) :=
  ⟨fun i => halve n (τ.symm i),
    isDToOne_comp (f := ⇑τ.symm) (π := halve n) τ.symm.bijective (isDToOne_halve n)⟩

@[simp]
theorem liftMap_apply (τ : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    (liftMap n τ).1 i = halve n (τ.symm i) := rfl

/-- `liftMap n τ = π` says exactly that `π ∘ τ = halve`. -/
theorem liftMap_eq_iff {τ : Equiv.Perm (Fin (2 * n))} {π : TwoToOne (Fin (2 * n)) (Fin n)} :
    liftMap n τ = π ↔ ∀ k, π.1 (τ k) = halve n k := by
  constructor
  · rintro rfl k
    rw [liftMap_apply, Equiv.symm_apply_apply]
  · intro h
    apply Subtype.ext
    funext i
    have hi := h (τ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    rw [liftMap_apply, hi]

/-- The conditioning set on `S_{2n}`: the permutations with `τ(S a) = T a` for all `a`. -/
def condPerm (n : ℕ) {k : ℕ} (S T : Fin k → Fin (2 * n)) : Finset (Equiv.Perm (Fin (2 * n))) :=
  univ.filter fun τ => ∀ a, τ (S a) = T a

/-- The conditioning set on `S_{2n,n}` attached to a **partial specification** `P`, a finite set of
pairs `(i, j)` demanding `π(i) = j`.  Using a set of pairs rather than a tuple is what lets
Remark 2.12 extend a specification without dependent-length bookkeeping. -/
def condSpec (n : ℕ) (P : Finset (Fin (2 * n) × Fin n)) :
    Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
  univ.filter fun π => ∀ p ∈ P, π.1 p.1 = p.2

@[simp]
theorem mem_condSpec {P : Finset (Fin (2 * n) × Fin n)} {π : TwoToOne (Fin (2 * n)) (Fin n)} :
    π ∈ condSpec n P ↔ ∀ p ∈ P, π.1 p.1 = p.2 := by
  simp [condSpec]

@[simp]
theorem mem_condPerm {k : ℕ} {S T : Fin k → Fin (2 * n)} {τ : Equiv.Perm (Fin (2 * n))} :
    τ ∈ condPerm n S T ↔ ∀ a, τ (S a) = T a := by
  simp [condPerm]

/-- The specification induced on `S_{2n,n}` by conditioning `τ(S) = T` upstairs: `π(T a) = ⌈S a/2⌉`.
This is the paper's "uniformly sampling `π̃` with `π̃(S̃) = T̃` uniformly samples `π` with
`π(i₁) = ⌈j₁/2⌉, …`". -/
def inducedSpec (n : ℕ) {k : ℕ} (S T : Fin k → Fin (2 * n)) : Finset (Fin (2 * n) × Fin n) :=
  image (fun a => (T a, halve n (S a))) univ

theorem liftMap_mem_condSpec {k : ℕ} {S T : Fin k → Fin (2 * n)}
    {τ : Equiv.Perm (Fin (2 * n))} (hτ : τ ∈ condPerm n S T) :
    liftMap n τ ∈ condSpec n (inducedSpec n S T) := by
  rw [mem_condPerm] at hτ
  rw [mem_condSpec]
  rintro p hp
  simp only [inducedSpec, mem_image, mem_univ, true_and] at hp
  obtain ⟨a, rfl⟩ := hp
  rw [liftMap_apply, ← hτ a, Equiv.symm_apply_apply]

/-- Any two `π`s satisfying the induced specification agree on the image of `T`. -/
theorem agree_of_mem_inducedSpec {k : ℕ} {S T : Fin k → Fin (2 * n)}
    {π π' : TwoToOne (Fin (2 * n)) (Fin n)}
    (hπ : π ∈ condSpec n (inducedSpec n S T)) (hπ' : π' ∈ condSpec n (inducedSpec n S T)) (a) :
    π.1 (T a) = π'.1 (T a) := by
  rw [mem_condSpec] at hπ hπ'
  have hmem : (T a, halve n (S a)) ∈ inducedSpec n S T := by
    simp only [inducedSpec, mem_image, mem_univ, true_and]
    exact ⟨a, rfl⟩
  rw [hπ _ hmem, hπ' _ hmem]

/-- **All fibres of the conditioned lifting map have the same size.**  This is the exact content of
the paper's "uniformly sampling `π̃` such that `π̃(S̃) = T̃` leads to uniformly sampling `π` …". -/
theorem card_condPerm_fiber_eq {k : ℕ} (S T : Fin k → Fin (2 * n))
    (π π' : TwoToOne (Fin (2 * n)) (Fin n)) (hagree : ∀ a, π.1 (T a) = π'.1 (T a)) :
    ((condPerm n S T).filter fun τ => liftMap n τ = π).card
      = ((condPerm n S T).filter fun τ => liftMap n τ = π').card := by
  classical
  obtain ⟨σ, hσ, hσW⟩ :=
    exists_perm_comp_eq_fixing π'.2 π.2 (W := image T univ) (by
      intro i hi
      simp only [mem_image, mem_univ, true_and] at hi
      obtain ⟨a, rfl⟩ := hi
      exact (hagree a).symm)
  have hfix : ∀ a, σ (T a) = T a := by
    intro a
    exact hσW _ (by simp only [mem_image, mem_univ, true_and]; exact ⟨a, rfl⟩)
  refine Finset.card_bij' (fun τ _ => σ * τ) (fun τ _ => σ⁻¹ * τ) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_filter, mem_condPerm] at hτ ⊢
    refine ⟨?_, ?_⟩
    · intro a
      rw [Equiv.Perm.mul_apply, hτ.1 a, hfix a]
    · rw [liftMap_eq_iff]
      intro l
      rw [Equiv.Perm.mul_apply, hσ (τ l)]
      exact (liftMap_eq_iff.1 hτ.2) l
  · intro τ hτ
    simp only [mem_filter, mem_condPerm] at hτ ⊢
    refine ⟨?_, ?_⟩
    · intro a
      rw [Equiv.Perm.mul_apply, hτ.1 a]
      have hinv : σ⁻¹ (σ (T a)) = T a := by simp
      rwa [hfix a] at hinv
    · rw [liftMap_eq_iff]
      intro l
      have hl := (liftMap_eq_iff.1 hτ.2) l
      have hstep : π.1 (σ⁻¹ (τ l)) = π'.1 (σ (σ⁻¹ (τ l))) := (hσ _).symm
      rw [Equiv.Perm.mul_apply, hstep]
      simpa using hl
  · intro τ _
    simp
  · intro τ _
    simp

/-- **The conditioned averages agree.**  Averaging `h ∘ liftMap` over `{τ : τ(S) = T}` equals
averaging `h` over `{π : π(T a) = ⌈S a/2⌉}`. -/
theorem avg_condPerm_liftMap {k : ℕ} (S T : Fin k → Fin (2 * n))
    (h : TwoToOne (Fin (2 * n)) (Fin n) → ℝ) (hne : (condPerm n S T).Nonempty) :
    (∑ τ ∈ condPerm n S T, h (liftMap n τ)) / ((condPerm n S T).card : ℝ)
      = (∑ π ∈ condSpec n (inducedSpec n S T), h π)
          / ((condSpec n (inducedSpec n S T)).card : ℝ) := by
  classical
  set PP := condPerm n S T with hPP
  set CC := condSpec n (inducedSpec n S T) with hCC
  obtain ⟨τ₀, hτ₀⟩ := hne
  have hmaps : ∀ τ ∈ PP, liftMap n τ ∈ CC := fun τ hτ => liftMap_mem_condSpec hτ
  set π₀ := liftMap n τ₀ with hπ₀
  have hπ₀mem : π₀ ∈ CC := hmaps _ hτ₀
  set c := (PP.filter fun τ => liftMap n τ = π₀).card with hc
  have hconst : ∀ π ∈ CC, (PP.filter fun τ => liftMap n τ = π).card = c :=
    fun π hπ => card_condPerm_fiber_eq S T π π₀ (fun a => agree_of_mem_inducedSpec hπ hπ₀mem a)
  have hsum : ∀ g : TwoToOne (Fin (2 * n)) (Fin n) → ℝ,
      ∑ τ ∈ PP, g (liftMap n τ) = (c : ℝ) * ∑ π ∈ CC, g π := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun τ => g (liftMap n τ)), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro π hπ
    rw [Finset.sum_congr rfl (fun τ hτ => by
      rw [(Finset.mem_filter.1 hτ).2]), Finset.sum_const, hconst π hπ, nsmul_eq_mul]
  have hcard : ((PP.card : ℝ)) = (c : ℝ) * (CC.card : ℝ) := by
    have := hsum (fun _ => (1 : ℝ))
    simpa using this
  have hcpos : 0 < c := by
    have : τ₀ ∈ PP.filter fun τ => liftMap n τ = π₀ :=
      Finset.mem_filter.2 ⟨hτ₀, rfl⟩
    exact Finset.card_pos.2 ⟨τ₀, this⟩
  rw [hsum h, hcard, mul_div_mul_left _ _ (by exact_mod_cast hcpos.ne')]

/-- The unconditional case: the fourth (or any) moment of `F` over `S_{2n,n}` equals that of its
lifting over `S_{2n}`.  This is the paper's `E_π[F⁴] = E_π̃[G⁴]`. -/
theorem avg_liftMap (h : TwoToOne (Fin (2 * n)) (Fin n) → ℝ) :
    (∑ τ : Equiv.Perm (Fin (2 * n)), h (liftMap n τ))
        / (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)
      = (∑ π : TwoToOne (Fin (2 * n)) (Fin n), h π)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
  classical
  have h0 : condPerm n (k := 0) Fin.elim0 Fin.elim0 = (univ : Finset (Equiv.Perm (Fin (2 * n)))) := by
    ext τ; simp [condPerm]
  have h1 : inducedSpec n (k := 0) Fin.elim0 Fin.elim0 = (∅ : Finset (Fin (2 * n) × Fin n)) := by
    simp [inducedSpec]
  have h2 : condSpec n (∅ : Finset (Fin (2 * n) × Fin n))
      = (univ : Finset (TwoToOne (Fin (2 * n)) (Fin n))) := by
    ext π; simp [condSpec]
  have hne : (condPerm n (k := 0) Fin.elim0 Fin.elim0).Nonempty := by
    rw [h0]; exact univ_nonempty
  have := avg_condPerm_liftMap (n := n) (k := 0) Fin.elim0 Fin.elim0 h hne
  rw [h0, h1, h2] at this
  simpa [Finset.card_univ] using this

end Lift

/-! ## The lifting has degree `2d` (`TR19-141` Theorem 2.13, step 2)

The paper: "the lifting of a degree-`k` monomial `1_{π(S)=T}` with `S = (i₁,i₁′,…,i_k,i_k′)`,
`T = (j₁,…,j_k)` is exactly `∑_{S̃} 1_{π̃(S̃)=T̃}` over the `2^k` orderings within pairs, where
`T̃ = (2j₁−1, 2j₁, …, 2j_k−1, 2j_k)`."

Here `T̃` is `liftTgt` (a tuple of length `2k` in `[2n]`, namely the pairs `i_a, i_a'` listed in
order) and the `2^k` choices `S̃` are `liftSrc T b` for `b : Fin k → Bool`.  Note that the paper's
`S` and `T` swap roles under the lifting: downstairs `π` maps `S`-points to `T`-values, upstairs
`π̃` maps the *slots* `2j-1, 2j` to the points `i_a, i_a'`. -/

section Degree

variable {n : ℕ}

/-- The `2k` *targets* of a lifted monomial: the members of the `a`-th pair, in order. -/
def liftTgt {k : ℕ} (S₁ S₂ : Fin k → Fin (2 * n)) : Fin (2 * k) → Fin (2 * n) :=
  fun c => cond (finTwoMulEquiv k c).2 (S₁ (finTwoMulEquiv k c).1) (S₂ (finTwoMulEquiv k c).1)

/-- The `2k` *sources* of a lifted monomial: the two slots `2·T a - 1`, `2·T a` of the pair
`T a`, assigned to `S₁ a` and `S₂ a` in the orientation prescribed by `b a`. -/
def liftSrc {k : ℕ} (T : Fin k → Fin n) (b : Fin k → Bool) : Fin (2 * k) → Fin (2 * n) :=
  fun c => (finTwoMulEquiv n).symm
    (T (finTwoMulEquiv k c).1,
      cond (finTwoMulEquiv k c).2 (!(b (finTwoMulEquiv k c).1)) (b (finTwoMulEquiv k c).1))

theorem liftTgt_apply {k : ℕ} (S₁ S₂ : Fin k → Fin (2 * n)) (c : Fin (2 * k)) :
    liftTgt S₁ S₂ c
      = (fun p : Fin k × Bool => if p.2 then S₁ p.1 else S₂ p.1) (finTwoMulEquiv k c) := by
  rcases h : (finTwoMulEquiv k c).2 <;> simp [liftTgt, h]

theorem liftTgt_injective {k : ℕ} {S₁ S₂ : Fin k → Fin (2 * n)} (hpair : IsPairSystem S₁ S₂) :
    Function.Injective (liftTgt S₁ S₂) := by
  intro c c' hcc
  rw [liftTgt_apply, liftTgt_apply] at hcc
  exact (finTwoMulEquiv k).injective (hpair hcc)

theorem liftSrc_injective {k : ℕ} {T : Fin k → Fin n} (hT : Function.Injective T)
    (b : Fin k → Bool) : Function.Injective (liftSrc T b) := by
  intro c c' hcc
  refine (finTwoMulEquiv k).injective ?_
  have h := (finTwoMulEquiv n).symm.injective hcc
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
  have ha : (finTwoMulEquiv k c).1 = (finTwoMulEquiv k c').1 := hT h1
  refine Prod.ext ha ?_
  rw [ha] at h2
  rcases hs : (finTwoMulEquiv k c).2 <;> rcases hs' : (finTwoMulEquiv k c').2 <;>
    rw [hs, hs'] at h2 <;> simp_all

/-- `S₁ a ≠ S₂ a`: the two members of a pair are distinct. -/
theorem ne_of_isPairSystem {k : ℕ} {S₁ S₂ : Fin k → Fin (2 * n)} (hpair : IsPairSystem S₁ S₂)
    (a : Fin k) : S₁ a ≠ S₂ a := by
  intro h
  have : ((a, true) : Fin k × Bool) = (a, false) := hpair (by simpa using h)
  simp at this

/-- `halve` read off the splitting. -/
theorem halve_eq_fst (i : Fin (2 * n)) : halve n i = (finTwoMulEquiv n i).1 := rfl

/-- **The lifting of a degree-`k` monomial is the sum of `2^k` degree-`2k` monomials.**  This is
the paper's `∑_{S̃} 1_{π̃(S̃)=T̃}`. -/
theorem liftMonomial_eq_sum {k : ℕ} {S₁ S₂ : Fin k → Fin (2 * n)} {T : Fin k → Fin n}
    (hpair : IsPairSystem S₁ S₂) (hT : Function.Injective T) (τ : Equiv.Perm (Fin (2 * n))) :
    twoToOneMonomial S₁ S₂ T (liftMap n τ)
      = ∑ b : Fin k → Bool,
          permMonomial (⟨liftSrc T b, liftSrc_injective hT b⟩ : OrderedTuple (2 * k) (2 * n))
            (⟨liftTgt S₁ S₂, liftTgt_injective hpair⟩ : OrderedTuple (2 * k) (2 * n)) τ := by
  classical
  set u : Fin k → Fin n × Bool := fun a => finTwoMulEquiv n (τ.symm (S₁ a)) with hu
  set v : Fin k → Fin n × Bool := fun a => finTwoMulEquiv n (τ.symm (S₂ a)) with hv
  -- the downstairs condition
  have hQ : (∀ a, (liftMap n τ).1 (S₁ a) = T a ∧ (liftMap n τ).1 (S₂ a) = T a)
      ↔ ∀ a, (u a).1 = T a ∧ (v a).1 = T a := by
    simp only [liftMap_apply, halve_eq_fst, hu, hv]
  -- the upstairs condition, for a fixed orientation `b`
  have hP : ∀ b : Fin k → Bool,
      (∀ c : Fin (2 * k), τ (liftSrc T b c) = liftTgt S₁ S₂ c)
        ↔ ∀ a, u a = (T a, !(b a)) ∧ v a = (T a, b a) := by
    intro b
    constructor
    · intro h a
      have h1 := h ((finTwoMulEquiv k).symm (a, true))
      have h2 := h ((finTwoMulEquiv k).symm (a, false))
      simp only [liftSrc, liftTgt, Equiv.apply_symm_apply, Bool.cond_true, Bool.cond_false] at h1 h2
      constructor
      · rw [hu]
        simp only
        rw [← h1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      · rw [hv]
        simp only
        rw [← h2, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · intro h c
      rcases hs : (finTwoMulEquiv k c).2 with _ | _
      · have h2 := (h (finTwoMulEquiv k c).1).2
        simp only [liftSrc, liftTgt, hs, Bool.cond_false]
        rw [← h2, hv]
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      · have h1 := (h (finTwoMulEquiv k c).1).1
        simp only [liftSrc, liftTgt, hs, Bool.cond_true]
        rw [← h1, hu]
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  -- the two members of a pair land on distinct slots
  have huv : ∀ a, u a ≠ v a := by
    intro a hne
    exact ne_of_isPairSystem hpair a (τ.symm.injective ((finTwoMulEquiv n).injective hne))
  rw [twoToOneMonomial]
  simp only [permMonomial]
  rw [Finset.sum_boole]
  by_cases hq : ∀ a, (liftMap n τ).1 (S₁ a) = T a ∧ (liftMap n τ).1 (S₂ a) = T a
  · rw [ite_eq_left hq]
    have hq' := hQ.1 hq
    have hone : (univ.filter fun b : Fin k → Bool =>
        ∀ c : Fin (2 * k), τ (liftSrc T b c) = liftTgt S₁ S₂ c) = {fun a => (v a).2} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      constructor
      · rw [mem_filter]
        refine ⟨mem_univ _, (hP _).2 ?_⟩
        intro a
        have hva : v a = (T a, (v a).2) := by
          rw [← (hq' a).2]
        refine ⟨?_, hva⟩
        have hbool : (u a).2 = !((v a).2) := by
          have h1 : (u a).1 = (v a).1 := by rw [(hq' a).1, (hq' a).2]
          have hne := huv a
          rcases hx : (u a).2 with _ | _ <;> rcases hy : (v a).2 with _ | _
          · exact absurd (Prod.ext_iff.2 ⟨h1, by rw [hx, hy]⟩) hne
          · rfl
          · rfl
          · exact absurd (Prod.ext_iff.2 ⟨h1, by rw [hx, hy]⟩) hne
        rw [← hbool, ← (hq' a).1]
      · intro b hb
        rw [mem_filter] at hb
        have := (hP b).1 hb.2
        funext a
        rw [((this a).2)]
    rw [hone, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right hq]
    have hempty : (univ.filter fun b : Fin k → Bool =>
        ∀ c : Fin (2 * k), τ (liftSrc T b c) = liftTgt S₁ S₂ c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b _ hb
      refine hq (hQ.2 ?_)
      intro a
      obtain ⟨h1, h2⟩ := (hP b).1 hb a
      exact ⟨by rw [h1], by rw [h2]⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- **`G = F ∘ liftMap` has degree `2d` when `F` has degree `d`** — `TR19-141` Theorem 2.13,
step 2. -/
theorem liftFun_mem_permDegreeLE {d : ℕ} {F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ}
    (hF : F ∈ twoToOneDegreeLE n d) :
    (fun τ => F (liftMap n τ)) ∈ permDegreeLE (2 * n) (2 * d) := by
  classical
  induction hF using Submodule.span_induction with
  | mem F hFmem =>
      obtain ⟨k, hk, S₁, S₂, T, hpair, hT, rfl⟩ := hFmem
      have hsum : (fun τ => twoToOneMonomial S₁ S₂ T (liftMap n τ))
          = ∑ b : Fin k → Bool,
              permMonomial (⟨liftSrc T b, liftSrc_injective hT b⟩ : OrderedTuple (2 * k) (2 * n))
                (⟨liftTgt S₁ S₂, liftTgt_injective hpair⟩ : OrderedTuple (2 * k) (2 * n)) := by
        funext τ
        rw [liftMonomial_eq_sum hpair hT τ]
        simp
      rw [hsum]
      refine Submodule.sum_mem _ ?_
      intro b _
      exact Submodule.subset_span ⟨2 * k, by omega, _, _, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add F₁ F₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c F _ h => exact Submodule.smul_mem _ c h

end Degree

/-! ## Extending partial two-to-one conditions (Remark 2.12)

The pseudo-randomness hypothesis in Definition 2.11 is imposed on complete pair conditions.  The
lifting argument needs the corresponding bound for a partial condition: a list of distinct source
points whose prescribed target values are already realised by a two-to-one map.  The next lemma is
the finite completion step used below; it keeps the conditional second moment intact and does not
replace it by a pointwise bound.
-/

theorem exists_pairSystem_extending_partial {n d k : ℕ} (hdk : k ≤ 2 * d) (hdn : 2 * d ≤ n)
    (S : Fin k → Fin (2 * n)) (T : Fin k → Fin n)
    {π : TwoToOne (Fin (2 * n)) (Fin n)} (hπ : ∀ a, π.1 (S a) = T a) :
    ∃ S₁ S₂ : Fin (2 * d) → Fin (2 * n), ∃ T' : Fin (2 * d) → Fin n,
      IsPairSystem S₁ S₂ ∧ Function.Injective T' ∧
        (∀ a, π.1 (S₁ a) = T' a ∧ π.1 (S₂ a) = T' a) ∧
          (∀ a, ∃ b, (S a = S₁ b ∨ S a = S₂ b) ∧ T a = T' b) := by
  classical
  let U : Finset (Fin n) := (univ : Finset (Fin k)).image T
  have hUcard : U.card ≤ 2 * d := by
    calc
      U.card ≤ (univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
      _ ≤ 2 * d := hdk
  have hcardFin : 2 * d ≤ Fintype.card (Fin n) := by simpa using hdn
  obtain ⟨V, hUV, hVcard⟩ := Finset.exists_superset_card_eq hUcard hcardFin
  let eV : Fin (2 * d) ≃ {j : Fin n // j ∈ V} :=
    (Finset.equivFinOfCardEq hVcard).symm
  let eFib (a : Fin (2 * d)) : Fin 2 ≃
      {i : Fin (2 * n) // π.1 i = (eV a).1} :=
    (Fintype.equivFinOfCardEq (by
      simpa [Fintype.card_subtype] using π.2 (eV a))).symm
  let S₁ : Fin (2 * d) → Fin (2 * n) := fun a => (eFib a 0).1
  let S₂ : Fin (2 * d) → Fin (2 * n) := fun a => (eFib a 1).1
  let T' : Fin (2 * d) → Fin n := fun a => (eV a).1
  have hFib (a : Fin (2 * d)) (b : Fin 2) :
      π.1 ((eFib a b).1) = T' a := (eFib a b).2
  have hPair : IsPairSystem S₁ S₂ := by
    change Function.Injective (fun p : Fin (2 * d) × Bool =>
      if p.2 then S₁ p.1 else S₂ p.1)
    have hinj : Function.Injective (fun p : Fin (2 * d) × Bool =>
        (eFib p.1 (if p.2 then 0 else 1)).1) := by
      intro p q hpq
      have htarget : eV p.1 = eV q.1 := by
        apply Subtype.ext
        calc
          (eV p.1).1 = π.1 (eFib p.1 (if p.2 then 0 else 1)).1 :=
            (hFib p.1 (if p.2 then 0 else 1)).symm
          _ = π.1 (eFib q.1 (if q.2 then 0 else 1)).1 := congrArg π.1 hpq
          _ = (eV q.1).1 := hFib q.1 (if q.2 then 0 else 1)
      have hpq₁ : p.1 = q.1 := eV.injective htarget
      have hpq₂ : (if p.2 then (0 : Fin 2) else 1) = (if q.2 then 0 else 1) := by
        have hsame :
            (eFib p.1 (if p.2 then 0 else 1)).1 =
              (eFib p.1 (if q.2 then 0 else 1)).1 := by
          calc
            (eFib p.1 (if p.2 then 0 else 1)).1 =
                (eFib q.1 (if q.2 then 0 else 1)).1 := hpq
            _ = (eFib p.1 (if q.2 then 0 else 1)).1 := by rw [hpq₁]
        exact (eFib p.1).injective (Subtype.ext hsame)
      have hpqBool : p.2 = q.2 := by
        cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq] at hpq₂ ⊢
      exact Prod.ext hpq₁ hpqBool
    have hconvert :
        (fun p : Fin (2 * d) × Bool => if p.2 then S₁ p.1 else S₂ p.1) =
          (fun p => (eFib p.1 (if p.2 then 0 else 1)).1) := by
      funext p
      cases hp : p.2 <;> simp [S₁, S₂]
    rw [hconvert]
    exact hinj
  have hT' : Function.Injective T' := by
    intro a b hab
    exact eV.injective (Subtype.ext hab)
  refine ⟨S₁, S₂, T', hPair, hT', ?_, ?_⟩
  · intro a
    exact ⟨hFib a 0, hFib a 1⟩
  · intro a
    have haV : T a ∈ V := hUV (by simp [U])
    obtain ⟨b, hb⟩ := eV.surjective ⟨T a, haV⟩
    have htarget : π.1 (S a) = T' b := by
      rw [hπ a]
      exact congrArg Subtype.val hb.symm
    obtain ⟨c, hc⟩ := (eFib b).surjective ⟨S a, htarget⟩
    have hTb : T a = T' b := by
      exact congrArg Subtype.val hb.symm
    refine ⟨b, ?_, hTb⟩
    fin_cases c
    · left
      exact congrArg Subtype.val hc.symm
    · right
      exact congrArg Subtype.val hc.symm

/-- A complete pair condition, the object quantified over by Definition 2.11: two families of
`2d` source points in `[2n]` and the `2d` target values in `[n]` of their pairs. -/

abbrev PairSpec (n d : ℕ) :=
  ((Fin (2 * d) → Fin (2 * n)) × (Fin (2 * d) → Fin (2 * n))) ×
    (Fin (2 * d) → Fin n)

/-- The two-to-one map `π` meets the pair condition `q`: both points of the `a`-th pair map to
the `a`-th target value. -/
def pairSpecCondition {n d : ℕ} (q : PairSpec n d)
    (π : TwoToOne (Fin (2 * n)) (Fin n)) : Prop :=
  ∀ a, π.1 (q.1.1 a) = q.2 a ∧ π.1 (q.1.2 a) = q.2 a

/-- The pair condition `q` extends the partial condition `S ↦ T`: each `S a` is a member of some
pair of `q` whose target value is `T a`. -/
def pairSpecExtends {n d k : ℕ} (S : Fin k → Fin (2 * n)) (T : Fin k → Fin n)
    (q : PairSpec n d) : Prop :=
  ∀ a, ∃ b, (S a = q.1.1 b ∨ S a = q.1.2 b) ∧ T a = q.2 b

/-- The complete pair conditions extending the partial condition `S ↦ T` that are realised by some
two-to-one map: disjoint pairs, injective targets. -/
noncomputable def pairSpecCompletions {n d k : ℕ} (S : Fin k → Fin (2 * n))
    (T : Fin k → Fin n) : Finset (PairSpec n d) := by
  classical
  exact univ.filter fun q =>
    IsPairSystem q.1.1 q.1.2 ∧ Function.Injective q.2 ∧ pairSpecExtends S T q ∧
      (univ.filter (pairSpecCondition q)).Nonempty

/-- The completions of `S ↦ T` that the map `π` meets. -/
noncomputable def pairSpecCompletionFiber {n d k : ℕ} (S : Fin k → Fin (2 * n))
    (T : Fin k → Fin n) (π : TwoToOne (Fin (2 * n)) (Fin n)) :
    Finset (PairSpec n d) := by
  classical
  exact (pairSpecCompletions S T).filter (fun q => pairSpecCondition q π)

theorem card_pairSpecCompletions_fiber_eq {n d k : ℕ}
    (S : Fin k → Fin (2 * n)) (T : Fin k → Fin n)
    (π ρ : TwoToOne (Fin (2 * n)) (Fin n))
    (hπ : ∀ a, π.1 (S a) = T a) (hρ : ∀ a, ρ.1 (S a) = T a) :
    (pairSpecCompletionFiber (d := d) S T π).card =
      (pairSpecCompletionFiber (d := d) S T ρ).card := by
  classical
  let W : Finset (Fin (2 * n)) := (univ : Finset (Fin k)).image S
  have hW : ∀ a ∈ W, π.1 a = ρ.1 a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [hπ b, hρ b]
  obtain ⟨σ, hσ, hσfix⟩ :=
    exists_perm_comp_eq_fixing π.2 ρ.2 (W := W) hW
  have hσfix' : ∀ a ∈ W, σ.symm a = a := by
    intro a ha
    exact (by simpa using (congrArg σ.symm (hσfix a ha)).symm)
  let transform (η : Equiv.Perm (Fin (2 * n))) (q : PairSpec n d) : PairSpec n d :=
    ((fun a => η.symm (q.1.1 a), fun a => η.symm (q.1.2 a)), q.2)
  have htransform_mem : ∀ (η : Equiv.Perm (Fin (2 * n))),
      (∀ a ∈ W, η a = a) → ∀ q ∈ pairSpecCompletions S T,
      transform η q ∈ pairSpecCompletions S T := by
    intro η hη q hq
    have hηsymm : ∀ a ∈ W, η.symm a = a := by
      intro a ha
      simpa using (congrArg η.symm (hη a ha)).symm
    rw [pairSpecCompletions] at hq
    have hq' := Finset.mem_filter.1 hq
    rw [pairSpecCompletions]
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro p r hpr
      apply hq'.2.1
      have hpr' := congrArg η hpr
      cases hp : p.2 <;> cases hr : r.2 <;>
        simpa [transform, hp, hr] using hpr'
    · intro a b hab
      exact hq'.2.2.1 hab
    · intro a
      obtain ⟨b, hb, hTb⟩ := hq'.2.2.2.1 a
      refine ⟨b, ?_, hTb⟩
      rcases hb with hb | hb
      · left
        calc
          S a = η.symm (S a) := (hηsymm (S a) (by simp [W])).symm
          _ = η.symm (q.1.1 b) := congrArg η.symm hb
      · right
        calc
          S a = η.symm (S a) := (hηsymm (S a) (by simp [W])).symm
          _ = η.symm (q.1.2 b) := congrArg η.symm hb
    · obtain ⟨γ, hγ⟩ := hq'.2.2.2.2
      have hγ' := Finset.mem_filter.1 hγ
      let γη : TwoToOne (Fin (2 * n)) (Fin n) :=
        ⟨γ.1 ∘ η, isDToOne_comp η.bijective γ.2⟩
      refine ⟨γη, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro a
      have hγa := hγ'.2 a
      constructor
      · change γ.1 (η (η.symm (q.1.1 a))) = q.2 a
        simpa using hγa.1
      · change γ.1 (η (η.symm (q.1.2 a))) = q.2 a
        simpa using hγa.2
  have hforward (q : PairSpec n d) (hq : q ∈ pairSpecCompletions S T)
      (hπq : pairSpecCondition q π) :
      pairSpecCondition (transform σ q) ρ := by
    intro a
    have hqa := hπq a
    constructor
    · calc
        ρ.1 (σ.symm (q.1.1 a)) = π.1 (σ (σ.symm (q.1.1 a))) := (hσ _).symm
        _ = π.1 (q.1.1 a) := by simp
        _ = q.2 a := hqa.1
    · calc
        ρ.1 (σ.symm (q.1.2 a)) = π.1 (σ (σ.symm (q.1.2 a))) := (hσ _).symm
        _ = π.1 (q.1.2 a) := by simp
        _ = q.2 a := hqa.2
  have hback (q : PairSpec n d) (hq : q ∈ pairSpecCompletions S T)
      (hρq : pairSpecCondition q ρ) :
      pairSpecCondition (transform σ.symm q) π := by
    intro a
    have hqa := hρq a
    constructor
    · calc
        π.1 (σ (q.1.1 a)) = ρ.1 (σ.symm (σ (q.1.1 a))) := by
          simpa using hσ (q.1.1 a)
        _ = ρ.1 (q.1.1 a) := by simp
        _ = q.2 a := hqa.1
    · calc
        π.1 (σ (q.1.2 a)) = ρ.1 (σ.symm (σ (q.1.2 a))) := by
          simpa using hσ (q.1.2 a)
        _ = ρ.1 (q.1.2 a) := by simp
        _ = q.2 a := hqa.2
  refine Finset.card_bij' (fun q _ => transform σ q) (fun q _ => transform σ.symm q) ?_ ?_ ?_ ?_
  · intro q hq
    rw [pairSpecCompletionFiber, Finset.mem_filter] at hq ⊢
    exact ⟨htransform_mem σ hσfix q hq.1, hforward q hq.1 hq.2⟩
  · intro q hq
    rw [pairSpecCompletionFiber, Finset.mem_filter] at hq ⊢
    exact ⟨htransform_mem σ.symm hσfix' q hq.1, hback q hq.1 hq.2⟩
  · intro q _
    apply Prod.ext
    · apply Prod.ext
      · funext a
        simp [transform]
      · funext a
        simp [transform]
    · rfl
  · intro q _
    apply Prod.ext
    · apply Prod.ext
      · funext a
        simp [transform]
      · funext a
        simp [transform]
    · rfl

theorem partial_twoToOne_condSq_le {n d k : ℕ} (hdk : k ≤ 2 * d) (hdn : 2 * d ≤ n)
    (S : Fin k → Fin (2 * n)) (T : Fin k → Fin n)
    (F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ) {ε : ℝ}
    (hpr : IsPseudoRandomTwoToOne d ε F)
    (hne : (condSpec n (univ.image (fun a => (S a, T a)))).Nonempty) :
    (∑ π ∈ condSpec n (univ.image (fun a => (S a, T a))), F π ^ 2) /
        (condSpec n (univ.image (fun a => (S a, T a)))).card
      ≤ ε := by
  classical
  let P : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    condSpec n (univ.image (fun a => (S a, T a)))
  let C (q : PairSpec n d) : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    univ.filter (pairSpecCondition q)
  have hpartial : ∀ π ∈ P, ∀ a, π.1 (S a) = T a := by
    intro π hπ a
    apply (mem_condSpec.1 hπ) (S a, T a)
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨a, rfl⟩
  have hfiber_nonempty : ∀ π ∈ P, (pairSpecCompletionFiber (d := d) S T π).Nonempty := by
    intro π hπ
    obtain ⟨S₁, S₂, T', hpair, hT', hfull, hext⟩ :=
      exists_pairSystem_extending_partial hdk hdn S T (hpartial π hπ)
    let q : PairSpec n d := ((S₁, S₂), T')
    have hq : q ∈ pairSpecCompletions S T := by
      rw [pairSpecCompletions, Finset.mem_filter]
      refine ⟨mem_univ _, hpair, hT', hext, ?_⟩
      exact ⟨π, by
        rw [Finset.mem_filter]
        exact ⟨mem_univ _, hfull⟩⟩
    refine ⟨q, ?_⟩
    rw [pairSpecCompletionFiber, Finset.mem_filter]
    exact ⟨hq, hfull⟩
  obtain ⟨π₀, hπ₀⟩ := hne
  have hcard_fiber : ∀ π ∈ P,
      (pairSpecCompletionFiber (d := d) S T π).card =
        (pairSpecCompletionFiber (d := d) S T π₀).card := by
    intro π hπ
    exact card_pairSpecCompletions_fiber_eq S T π π₀ (hpartial π hπ) (hpartial π₀ hπ₀)
  have hCsub : ∀ q ∈ pairSpecCompletions S T, C q ⊆ P := by
    intro q hq π hπq
    have hq' := Finset.mem_filter.1 (show q ∈ (univ.filter fun q =>
      IsPairSystem q.1.1 q.1.2 ∧ Function.Injective q.2 ∧ pairSpecExtends S T q ∧
        (univ.filter (pairSpecCondition q)).Nonempty) by
      simpa [pairSpecCompletions] using hq)
    have hπq' := Finset.mem_filter.1 (show π ∈ C q by simpa [C] using hπq)
    rw [mem_condSpec]
    intro p hp
    obtain ⟨a, ha, hpa⟩ := Finset.mem_image.1 hp
    rw [← hpa]
    obtain ⟨b, hb, hTb⟩ := hq'.2.2.2.1 a
    rcases hb with hb | hb
    · rw [hb, hTb]
      exact (hπq'.2 b).1
    · rw [hb, hTb]
      exact (hπq'.2 b).2
  have hbound : ∀ q ∈ pairSpecCompletions S T,
      (∑ π ∈ C q, F π ^ 2) ≤ ε * (C q).card := by
    intro q hq
    have hq' := Finset.mem_filter.1 (show q ∈ (univ.filter fun q =>
      IsPairSystem q.1.1 q.1.2 ∧ Function.Injective q.2 ∧ pairSpecExtends S T q ∧
        (univ.filter (pairSpecCondition q)).Nonempty) by
      simpa [pairSpecCompletions] using hq)
    have hdiv : (∑ π ∈ C q, F π ^ 2) / (C q).card ≤ ε := by
      change (∑ π ∈ univ.filter (pairSpecCondition q), F π ^ 2) /
          (univ.filter (pairSpecCondition q)).card ≤ ε
      have hh := hpr q.1.1 q.1.2 q.2 hq'.2.1 hq'.2.2.1
      unfold twoToOneCondSq at hh
      have hfilter :
          (univ.filter (pairSpecCondition q)) =
            (univ.filter (fun π =>
              ∀ a, π.1 (q.1.1 a) = q.2 a ∧ π.1 (q.1.2 a) = q.2 a)) := by
        ext π
        simp [pairSpecCondition]
      rw [hfilter]
      exact hh
    have hcardpos : 0 < ((C q).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (by simpa [C] using hq'.2.2.2.2)
    exact (div_le_iff₀ hcardpos).1 hdiv
  let Q := pairSpecCompletions (d := d) S T
  let R : Finset (Sigma (fun _ : PairSpec n d => TwoToOne (Fin (2 * n)) (Fin n))) :=
    Q.sigma C
  have hRmaps : ∀ x ∈ R, x.2 ∈ P := by
    intro x hx
    have hx' : x.1 ∈ Q ∧ x.2 ∈ C x.1 := by
      simpa [R] using hx
    exact hCsub x.1 hx'.1 hx'.2
  have hdouble (g : TwoToOne (Fin (2 * n)) (Fin n) → ℝ) :
      (∑ q ∈ Q, ∑ π ∈ C q, g π) =
        ∑ π ∈ P, (pairSpecCompletionFiber (d := d) S T π).card * g π := by
    have hsum_sigma : (∑ q ∈ Q, ∑ π ∈ C q, g π) =
        ∑ x ∈ R, g x.2 := by
      simpa [R, Q] using Finset.sum_sigma' Q C (fun _ π => g π)
    have hfiber (π : TwoToOne (Fin (2 * n)) (Fin n)) :
        (R.filter (fun x => x.2 = π)).card =
          (pairSpecCompletionFiber (d := d) S T π).card := by
      refine Finset.card_bij' (fun x _ => x.1) (fun q _ => Sigma.mk q π) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.1 hx
        have hxR : x.1 ∈ Q ∧ x.2 ∈ C x.1 := by
          simpa [R] using hx'.1
        rw [pairSpecCompletionFiber, Finset.mem_filter]
        exact ⟨hxR.1, by simpa [C, hx'.2] using hxR.2⟩
      · intro q hq
        rw [pairSpecCompletionFiber, Finset.mem_filter] at hq
        rw [Finset.mem_filter]
        refine ⟨?_, rfl⟩
        have hqC : q ∈ Q ∧ π ∈ C q := ⟨hq.1, by simpa [C] using hq.2⟩
        simpa [R] using hqC
      · intro x hx
        cases x with
        | mk q y =>
          have hx' := Finset.mem_filter.1 hx
          have hy : y = π := hx'.2
          subst y
          rfl
      · intro q _
        rfl
    calc
      (∑ q ∈ Q, ∑ π ∈ C q, g π) = ∑ x ∈ R, g x.2 := hsum_sigma
      _ = ∑ π ∈ P, ∑ x ∈ R.filter (fun x => x.2 = π), g x.2 := by
        symm
        exact Finset.sum_fiberwise_of_maps_to hRmaps _
      _ = ∑ π ∈ P, (pairSpecCompletionFiber (d := d) S T π).card * g π := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]),
          Finset.sum_const, nsmul_eq_mul, hfiber]
  have hsum_bound :
      (∑ q ∈ Q, ∑ π ∈ C q, F π ^ 2) ≤
        ε * (∑ q ∈ Q, ((C q).card : ℝ)) := by
    calc
      (∑ q ∈ Q, ∑ π ∈ C q, F π ^ 2) ≤
          ∑ q ∈ Q, ε * ((C q).card : ℝ) := by
            exact Finset.sum_le_sum (fun q hq => hbound q hq)
      _ = ε * (∑ q ∈ Q, ((C q).card : ℝ)) := by
        rw [Finset.mul_sum]
  have hsumF_eq :
      (∑ q ∈ Q, ∑ π ∈ C q, F π ^ 2) =
        (pairSpecCompletionFiber (d := d) S T π₀).card *
          (∑ π ∈ P, F π ^ 2) := by
    rw [hdouble (fun π => F π ^ 2)]
    rw [Finset.sum_congr rfl (fun π hπ => by
      rw [hcard_fiber π hπ])]
    rw [← Finset.mul_sum]
  have hsumCard_eq :
      (∑ q ∈ Q, (C q).card : ℝ) =
        (pairSpecCompletionFiber (d := d) S T π₀).card * (P.card : ℝ) := by
    have h := hdouble (fun _ => (1 : ℝ))
    calc
      (∑ q ∈ Q, ((C q).card : ℝ)) =
          ∑ π ∈ P, ((pairSpecCompletionFiber (d := d) S T π).card : ℝ) := by
            simpa [nsmul_eq_mul] using h
      _ = ∑ π ∈ P,
          ((pairSpecCompletionFiber (d := d) S T π₀).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro π hπ
            rw [hcard_fiber π hπ]
      _ = (pairSpecCompletionFiber (d := d) S T π₀).card * (P.card : ℝ) := by
        simp [nsmul_eq_mul]
        ring
  have hmain :
      (pairSpecCompletionFiber (d := d) S T π₀).card *
          (∑ π ∈ P, F π ^ 2) ≤
        ε * ((pairSpecCompletionFiber (d := d) S T π₀).card * (P.card : ℝ)) := by
    rw [← hsumF_eq, ← hsumCard_eq]
    exact hsum_bound
  have hfiberpos : 0 < ((pairSpecCompletionFiber (d := d) S T π₀).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (hfiber_nonempty π₀ hπ₀)
  have hfinal : (∑ π ∈ P, F π ^ 2) ≤ ε * (P.card : ℝ) := by
    apply le_of_mul_le_mul_left _ hfiberpos
    calc
      (pairSpecCompletionFiber (d := d) S T π₀).card * (∑ π ∈ P, F π ^ 2) ≤
          ε * ((pairSpecCompletionFiber (d := d) S T π₀).card * (P.card : ℝ)) := hmain
      _ = (pairSpecCompletionFiber (d := d) S T π₀).card * (ε * (P.card : ℝ)) := by ring
  have hPpos : 0 < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (by simpa [P] using ⟨π₀, hπ₀⟩)
  simpa [P] using (div_le_iff₀ hPpos).2 hfinal

/-- The pseudo-randomness step of Theorem 2.13: if `F` is `ε`-pseudo-random on `S_{2n,n}` at degree
`d`, its lift `F ∘ liftMap` is `ε`-pseudo-random on `S_{2n}` at degree `2d`.  A condition on
`S_{2n}` fixes the values on `S_{2n,n}` on the image of its target tuple; Remark 2.12 extends that
partial condition to the complete pair condition required by `IsPseudoRandomTwoToOne`. -/
theorem isPseudoRandomPerm_liftFun {n d : ℕ} {ε : ℝ}
    (hdn : 2 * d ≤ n) (F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ)
    (hpr : IsPseudoRandomTwoToOne d ε F) :
    IsPseudoRandomPerm (2 * d) ε (fun τ => F (liftMap n τ)) := by
  intro S T
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair S.1 T.1 S.2 T.2
  have hτmem : τ ∈ condPerm n S.1 T.1 := by
    rw [mem_condPerm]
    exact hτ
  have hne : (condSpec n (inducedSpec n S.1 T.1)).Nonempty := by
    exact ⟨liftMap n τ, liftMap_mem_condSpec hτmem⟩
  have hpartial := partial_twoToOne_condSq_le (n := n) (d := d) (k := 2 * d)
    (by omega) hdn T.1 (fun a => halve n (S.1 a)) F hpr hne
  have havg := avg_condPerm_liftMap (n := n) (k := 2 * d) S.1 T.1
    (fun π => F π ^ 2) ⟨τ, hτmem⟩
  calc
    permCondSq (fun τ => F (liftMap n τ)) S T =
        (∑ π ∈ condSpec n (inducedSpec n S.1 T.1), F π ^ 2) /
          ((condSpec n (inducedSpec n S.1 T.1)).card : ℝ) := by
            simpa [permCondSq, condPerm] using havg
    _ ≤ ε := by
      simpa [inducedSpec] using hpartial

end

end Slice.SymmetricGroup
