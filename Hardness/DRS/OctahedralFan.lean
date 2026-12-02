import Hardness.DRS.Alternation

/-!
# Ky Fan's lemma for the octahedron

This file contains the combinatorial argument that proves `Hardness.DRS.octahedral_tucker` in
`Hardness.DRS.Tucker`.  Nothing here is topological: everything is a statement about *flags*
of sign vectors and about finite sets of integer labels.

## The statement being proved

Write `Σₙ` for the nonzero sign vectors of length `n`, ordered by the face order `Nested`
(`x ⊆ y` when every nonzero coordinate of `x` carries the same sign in `y`).  A **flag** is a
strictly increasing chain in `Σₙ`; a *full* flag has `n` members, so its ranks (support sizes)
are `1, 2, …, n`.  Full flags are the facets of the barycentric subdivision of the boundary of
the `n`-dimensional cross-polytope, a centrally symmetric triangulation of `S^{n-1}`.

Given an antipodal labelling `lam : Σₙ → ℤ \ {0}` with **no complementary nested pair**
(`x ⊆ y → lam x ≠ - lam y`), call a full flag *positively alternating* when its `n` labels are
distinct, have distinct absolute values, and — listed in increasing order of absolute value —
alternate in sign starting with `+`.  `odd_card_paFlags` says that the number of positively
alternating full flags is **odd**.  This is Ky Fan's combinatorial lemma
[K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*,
Ann. of Math. **56** (1952) 431–437] for this particular triangulation.

Tucker's lemma is the immediate corollary: a positively alternating full flag needs `n` distinct
absolute values, so if every `|lam x| ≤ n - 1` there is none, and the count cannot be odd.

## The proof

Induction on `n`, in the shape of the classical path-following (parity) argument
[R. M. Freund, M. J. Todd, *A constructive proof of Tucker's combinatorial lemma*,
JCTA **30** (1981) 321–325; T. Prescott, F. E. Su, *A constructive proof of Ky Fan's
generalization of Tucker's lemma*, JCTA **111** (2005) 257–265], run on the *upper hemisphere*
`Upper` — the sign vectors whose last coordinate is not `-1`.  That subcomplex is the cone over
`Σ_{n-1}` with apex `+e_n`, i.e. a triangulated ball whose boundary is `Σ_{n-1}`, and this is
what lets the induction run inside this one family of complexes rather than for arbitrary
symmetric triangulations.

* a **room** is a full flag inside the upper hemisphere;
* a **door** is a codimension-one flag inside the upper hemisphere whose `n-1` labels are
  distinct and positively alternating;
* `card_extensions`: each door lies in exactly `2` rooms, except the doors that lie in the
  *boundary* `Σ_{n-1}` (all last coordinates `0`), which lie in exactly `1`;
* `odd_card_doors_iff`: a room contains an odd number of doors exactly when its `n` labels are
  distinct and alternating (with either start sign);
* counting the incidences `(room, door)` both ways therefore equates, mod `2`, the number of
  alternating rooms with the number of boundary doors;
* `card_specialUpper`: the alternating rooms are in bijection with the positively alternating
  full flags of `Σₙ` (negation exchanges the two hemispheres and the two start signs);
* `card_bdryDoorFlags`: the boundary doors are exactly the positively alternating full flags of
  `Σ_{n-1}`, which is the inductive hypothesis.

The combinatorial heart of the room count is `odd_card_erase_alternating`, a statement about
finite sets of integers alone: deleting one element from a finite set of nonzero integers with
distinct absolute values leaves a positively alternating set an odd number of times exactly when
the set was alternating to begin with.  It needs `L` nonempty: it is false for `L = ∅`.
-/

namespace Hardness.DRS

open Finset

/-! ### The face order on the octahedron -/

/-- The face order on the octahedron: `x` is a face of `y` when every nonzero coordinate of `x`
carries the same sign in `y`. -/
def Nested {n : ℕ} (x y : Fin n → SignType) : Prop := ∀ i, x i ≠ 0 → y i = x i

instance {n : ℕ} (x y : Fin n → SignType) : Decidable (Nested x y) :=
  inferInstanceAs (Decidable (∀ i, x i ≠ 0 → y i = x i))

theorem signType_neg_neg (a : SignType) : - -a = a := by revert a; decide

theorem neg_fun_ne_zero {n : ℕ} {x : Fin n → SignType} (h : x ≠ 0) : -x ≠ 0 := by
  intro h0
  refine h (funext fun i => ?_)
  have : (-x) i = (0 : Fin n → SignType) i := by rw [h0]
  simp only [Pi.neg_apply, Pi.zero_apply] at this
  have := congrArg (fun a : SignType => -a) this
  simpa [signType_neg_neg] using this

namespace Fan

/-! ### Alternating sets of labels -/

/-- The number of elements of `L` whose absolute value is strictly smaller than `|a|`. -/
def absRank (L : Finset ℤ) (a : ℤ) : ℕ := (L.filter fun b => |b| < |a|).card

/-- `L` is **alternating with start sign `ε`**: its elements are nonzero, no two of them share an
absolute value, and, listed in increasing order of absolute value, their signs alternate,
beginning with `+` exactly when `ε = true`.

The third clause says it without sorting: an element of even `absRank` carries the start sign and
one of odd `absRank` the opposite sign. -/
def Alternating (L : Finset ℤ) (ε : Bool) : Prop :=
  (∀ a ∈ L, a ≠ 0) ∧ (∀ a ∈ L, ∀ b ∈ L, |a| = |b| → a = b) ∧
    ∀ a ∈ L, decide (0 < a) = (ε ^^ decide (Odd (absRank L a)))

instance (L : Finset ℤ) (ε : Bool) : Decidable (Alternating L ε) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Alternating.ne_zero {L : Finset ℤ} {ε : Bool} (h : Alternating L ε) :
    ∀ a ∈ L, a ≠ 0 := h.1

theorem Alternating.abs_inj {L : Finset ℤ} {ε : Bool} (h : Alternating L ε) :
    ∀ a ∈ L, ∀ b ∈ L, |a| = |b| → a = b := h.2.1

/-- An alternating set has one start sign only, as soon as it is nonempty. -/
theorem Alternating.not_both {L : Finset ℤ} (hL : L.Nonempty) (h : Alternating L true) :
    ¬ Alternating L false := by
  obtain ⟨a, ha⟩ := hL
  intro h'
  have h1 := h.2.2 a ha
  have h2 := h'.2.2 a ha
  rw [h1] at h2
  revert h2
  cases (decide (Odd (absRank L a))) <;> simp

/-! #### Negating all the labels flips the start sign -/

theorem absRank_neg (L : Finset ℤ) (a : ℤ) :
    absRank (L.image (fun b => -b)) (-a) = absRank L a := by
  rw [absRank, absRank, Finset.filter_image, Finset.card_image_of_injective _ neg_injective]
  congr 1
  refine Finset.filter_congr fun b _ => ?_
  rw [abs_neg, abs_neg]

theorem image_neg_neg (L : Finset ℤ) : (L.image (fun b => -b)).image (fun b => -b) = L := by
  rw [Finset.image_image]
  simp

theorem alternating_neg_of {L : Finset ℤ} {ε : Bool} (h : Alternating L (!ε)) :
    Alternating (L.image (fun b => -b)) ε := by
  obtain ⟨h0, habs, hsg⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact neg_ne_zero.2 (h0 a ha)
  · intro b hb b' hb' hbb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
    rw [abs_neg, abs_neg] at hbb
    rw [habs a ha a' ha' hbb]
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have hne := h0 a ha
    have hsa := hsg a ha
    have hlt' : decide (0 < -a) = !decide (0 < a) := by
      by_cases hp : (0 : ℤ) < a
      · rw [decide_eq_true hp, Bool.not_true, decide_eq_false (by omega)]
      · rw [decide_eq_false hp, Bool.not_false, decide_eq_true (by omega)]
    rw [absRank_neg, hlt', hsa]
    generalize decide (Odd (absRank L a)) = r
    cases ε <;> cases r <;> decide

theorem alternating_neg (L : Finset ℤ) (ε : Bool) :
    Alternating (L.image (fun b => -b)) ε ↔ Alternating L (!ε) := by
  constructor
  · intro h
    have h' : Alternating ((L.image (fun b => -b)).image (fun b => -b)) (!ε) :=
      alternating_neg_of (by rwa [Bool.not_not])
    rwa [image_neg_neg] at h'
  · exact alternating_neg_of

/-! #### The key of a label -/

theorem bool_xor_eq {x r e : Bool} : (x = (e ^^ r)) ↔ ((x ^^ r) = e) := by
  cases x <;> cases r <;> cases e <;> decide

/-- The **key** of a label in `L`: its sign, corrected by the parity of its rank.  A set with
nonzero elements and distinct absolute values is alternating exactly when its key is constant,
and the start sign is the constant value. -/
def key (L : Finset ℤ) (a : ℤ) : Bool := decide (0 < a) ^^ decide (Odd (absRank L a))

theorem alternating_iff_key {L : Finset ℤ} (h0 : ∀ a ∈ L, a ≠ 0)
    (habs : ∀ a ∈ L, ∀ b ∈ L, |a| = |b| → a = b) (e : Bool) :
    Alternating L e ↔ ∀ a ∈ L, key L a = e := by
  constructor
  · rintro ⟨-, -, h⟩ a ha
    exact bool_xor_eq.1 (h a ha)
  · intro h
    exact ⟨h0, habs, fun a ha => bool_xor_eq.2 (h a ha)⟩

theorem absRank_erase_of_lt {L : Finset ℤ} {a b : ℤ} (h : |b| < |a|) :
    absRank (L.erase a) b = absRank L b := by
  rw [absRank, absRank, Finset.filter_erase, Finset.erase_eq_of_notMem]
  intro hc
  exact absurd (Finset.mem_filter.1 hc).2 (by omega)

theorem absRank_erase_of_gt {L : Finset ℤ} {a b : ℤ} (ha : a ∈ L) (h : |a| < |b|) :
    absRank (L.erase a) b + 1 = absRank L b := by
  rw [absRank, absRank, Finset.filter_erase,
    Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ha, h⟩)]
  have h1 : 1 ≤ (L.filter fun c => |c| < |b|).card :=
    Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
  omega

/-- Deleting a label of larger modulus does not move the rank, so the key is unchanged. -/
theorem key_erase_of_lt {L : Finset ℤ} {a b : ℤ} (h : |b| < |a|) :
    key (L.erase a) b = key L b := by
  rw [key, key, absRank_erase_of_lt h]

/-- Deleting a label of smaller modulus drops the rank by one, so the key flips. -/
theorem key_erase_of_gt {L : Finset ℤ} {a b : ℤ} (ha : a ∈ L) (h : |a| < |b|) :
    key (L.erase a) b = !(key L b) := by
  have hr := absRank_erase_of_gt ha h
  rw [key, key]
  have hpar : decide (Odd (absRank L b)) = !decide (Odd (absRank (L.erase a) b)) := by
    by_cases hp : Odd (absRank (L.erase a) b)
    · rw [decide_eq_true hp, Bool.not_true, decide_eq_false]
      rw [Nat.odd_iff] at hp ⊢
      omega
    · rw [decide_eq_false hp, Bool.not_false, decide_eq_true]
      rw [Nat.odd_iff] at hp ⊢
      omega
  rw [hpar]
  generalize decide (0 < b) = s
  generalize decide (Odd (absRank (L.erase a) b)) = r
  cases s <;> cases r <;> decide

/-- **The deletion lemma for alternating sets.**  Deleting one element from a nonempty finite set
of nonzero integers with distinct absolute values leaves a *positively* alternating set an odd
number of times exactly when the set was alternating to begin with (with either start sign).

This is the combinatorial heart of the room count `odd_card_doors_iff`.  The `Nonempty`
hypothesis is necessary, since for `L = ∅` there are `0` deletions but `∅` is alternating. -/
theorem odd_card_erase_alternating {L : Finset ℤ} (hL : L.Nonempty)
    (h0 : ∀ a ∈ L, a ≠ 0) (habs : ∀ a ∈ L, ∀ b ∈ L, |a| = |b| → a = b) :
    Odd (L.filter fun a => Alternating (L.erase a) true).card ↔
      (Alternating L true ∨ Alternating L false) := by
  classical
  have herase0 : ∀ a : ℤ, ∀ b ∈ L.erase a, b ≠ 0 :=
    fun a b hb => h0 b (Finset.mem_of_mem_erase hb)
  have heraseabs : ∀ a : ℤ, ∀ b ∈ L.erase a, ∀ c ∈ L.erase a, |b| = |c| → b = c :=
    fun a b hb c hc => habs b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc)
  -- deleting `a` leaves a positively alternating set exactly when every `true` key sits below
  -- `a` in modulus and every `false` key above it
  have hchar : ∀ a ∈ L, (Alternating (L.erase a) true ↔
      ((∀ b ∈ L, key L b = true → |b| ≤ |a|) ∧ (∀ b ∈ L, key L b = false → |a| ≤ |b|))) := by
    intro a ha
    rw [alternating_iff_key (herase0 a) (heraseabs a)]
    constructor
    · intro h
      refine ⟨fun b hb hkb => ?_, fun b hb hkb => ?_⟩
      · by_contra hlt
        have hgt : |a| < |b| := by omega
        have hne : b ≠ a := fun hc => by rw [hc] at hgt; omega
        have hk := h b (Finset.mem_erase.2 ⟨hne, hb⟩)
        rw [key_erase_of_gt ha hgt, hkb] at hk
        exact absurd hk (by decide)
      · by_contra hlt
        have hgt : |b| < |a| := by omega
        have hne : b ≠ a := fun hc => by rw [hc] at hgt; omega
        have hk := h b (Finset.mem_erase.2 ⟨hne, hb⟩)
        rw [key_erase_of_lt hgt, hkb] at hk
        exact absurd hk (by decide)
    · rintro ⟨h1, h2⟩ b hb
      obtain ⟨hne, hbL⟩ := Finset.mem_erase.1 hb
      have hne' : |b| ≠ |a| := fun hc => hne (habs b hbL a ha hc)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [key_erase_of_lt hlt]
        cases hkb : key L b
        · exact absurd (h2 b hbL hkb) (by omega)
        · rfl
      · rw [key_erase_of_gt ha hgt]
        cases hkb : key L b
        · rfl
        · exact absurd (h1 b hbL hkb) (by omega)
  set A := L.filter (fun b => key L b = true) with hA
  set B := L.filter (fun b => key L b = false) with hB
  have hAsub : A ⊆ L := Finset.filter_subset _ _
  have hBsub : B ⊆ L := Finset.filter_subset _ _
  have hAB : ∀ b ∈ L, b ∈ A ∨ b ∈ B := by
    intro b hb
    cases hkb : key L b
    · exact Or.inr (Finset.mem_filter.2 ⟨hb, hkb⟩)
    · exact Or.inl (Finset.mem_filter.2 ⟨hb, hkb⟩)
  have hAtrue : Alternating L true ↔ B = ∅ := by
    rw [alternating_iff_key h0 habs]
    constructor
    · intro h
      refine Finset.eq_empty_iff_forall_notMem.2 fun b hb => ?_
      obtain ⟨hbL, hkb⟩ := Finset.mem_filter.1 hb
      rw [h b hbL] at hkb
      exact absurd hkb (by decide)
    · intro h b hb
      cases hkb : key L b
      · exfalso
        have hmem : b ∈ B := Finset.mem_filter.2 ⟨hb, hkb⟩
        rw [h] at hmem
        exact absurd hmem (Finset.notMem_empty b)
      · rfl
  have hAfalse : Alternating L false ↔ A = ∅ := by
    rw [alternating_iff_key h0 habs]
    constructor
    · intro h
      refine Finset.eq_empty_iff_forall_notMem.2 fun b hb => ?_
      obtain ⟨hbL, hkb⟩ := Finset.mem_filter.1 hb
      rw [h b hbL] at hkb
      exact absurd hkb (by decide)
    · intro h b hb
      cases hkb : key L b
      · rfl
      · exfalso
        have hmem : b ∈ A := Finset.mem_filter.2 ⟨hb, hkb⟩
        rw [h] at hmem
        exact absurd hmem (Finset.notMem_empty b)
  have hG : (L.filter fun a => Alternating (L.erase a) true)
      = L.filter (fun a => (∀ b ∈ A, |b| ≤ |a|) ∧ (∀ b ∈ B, |a| ≤ |b|)) := by
    refine Finset.filter_congr fun a ha => ?_
    rw [hchar a ha]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb => h1 b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2,
        fun b hb => h2 b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb hkb => h1 b (Finset.mem_filter.2 ⟨hb, hkb⟩),
        fun b hb hkb => h2 b (Finset.mem_filter.2 ⟨hb, hkb⟩)⟩
  by_cases hBe : B = ∅
  · -- the key is constantly `true`: only the largest-modulus label may be deleted
    have hAall : ∀ b ∈ L, b ∈ A := by
      intro b hb
      rcases hAB b hb with h | h
      · exact h
      · rw [hBe] at h; exact absurd h (Finset.notMem_empty b)
    obtain ⟨al, halL, halmax⟩ := Finset.exists_max_image L (fun b => |b|) hL
    have hsing : (L.filter fun a => Alternating (L.erase a) true) = {al} := by
      rw [hG]
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨halL, ?_, ?_⟩, ?_⟩
      · exact fun b hb => halmax b (hAsub hb)
      · intro b hb; rw [hBe] at hb; exact absurd hb (Finset.notMem_empty b)
      · intro x hx
        obtain ⟨hxL, hx1, -⟩ := Finset.mem_filter.1 hx
        have h1 : |al| ≤ |x| := hx1 al (hAall al halL)
        have h2 : |x| ≤ |al| := halmax x hxL
        exact habs x hxL al halL (by omega)
    rw [hsing, Finset.card_singleton]
    exact ⟨fun _ => Or.inl (hAtrue.2 hBe), fun _ => ⟨0, rfl⟩⟩
  by_cases hAe : A = ∅
  · -- the key is constantly `false`: only the smallest-modulus label may be deleted
    have hBall : ∀ b ∈ L, b ∈ B := by
      intro b hb
      rcases hAB b hb with h | h
      · rw [hAe] at h; exact absurd h (Finset.notMem_empty b)
      · exact h
    obtain ⟨be, hbeL, hbemin⟩ := Finset.exists_min_image L (fun b => |b|) hL
    have hsing : (L.filter fun a => Alternating (L.erase a) true) = {be} := by
      rw [hG]
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hbeL, ?_, ?_⟩, ?_⟩
      · intro b hb; rw [hAe] at hb; exact absurd hb (Finset.notMem_empty b)
      · exact fun b hb => hbemin b (hBsub hb)
      · intro x hx
        obtain ⟨hxL, -, hx2⟩ := Finset.mem_filter.1 hx
        have h1 : |x| ≤ |be| := hx2 be (hBall be hbeL)
        have h2 : |be| ≤ |x| := hbemin x hxL
        exact habs x hxL be hbeL (by omega)
    rw [hsing, Finset.card_singleton]
    exact ⟨fun _ => Or.inr (hAfalse.2 hAe), fun _ => ⟨0, rfl⟩⟩
  -- both keys occur: the deletions come in pairs, and `L` is not alternating
  obtain ⟨al, halA, halmax⟩ :=
    Finset.exists_max_image A (fun b => |b|) (Finset.nonempty_iff_ne_empty.2 hAe)
  obtain ⟨be, hbeB, hbemin⟩ :=
    Finset.exists_min_image B (fun b => |b|) (Finset.nonempty_iff_ne_empty.2 hBe)
  have hne : al ≠ be := by
    intro hc
    have h1 := (Finset.mem_filter.1 halA).2
    have h2 := (Finset.mem_filter.1 hbeB).2
    rw [hc, h2] at h1
    exact absurd h1 (by decide)
  have hrhs : ¬ (Alternating L true ∨ Alternating L false) := by
    rintro (h | h)
    · exact hBe (hAtrue.1 h)
    · exact hAe (hAfalse.1 h)
  have heven : Even (L.filter fun a => Alternating (L.erase a) true).card := by
    by_cases hlt : |al| < |be|
    · have hpair : (L.filter fun a => Alternating (L.erase a) true) = {al, be} := by
        rw [hG]
        refine Finset.Subset.antisymm ?_ ?_
        · intro x hx
          obtain ⟨hxL, hx1, hx2⟩ := Finset.mem_filter.1 hx
          rcases hAB x hxL with hxA | hxB
          · have h1 : |al| ≤ |x| := hx1 al halA
            have h2 : |x| ≤ |al| := halmax x hxA
            exact Finset.mem_insert.2 (Or.inl (habs x hxL al (hAsub halA) (by omega)))
          · have h1 : |x| ≤ |be| := hx2 be hbeB
            have h2 : |be| ≤ |x| := hbemin x hxB
            exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
              (habs x hxL be (hBsub hbeB) (by omega))))
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_filter.2 ⟨hAsub halA, halmax,
              fun b hb => le_trans hlt.le (hbemin b hb)⟩
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_filter.2 ⟨hBsub hbeB,
              fun b hb => le_trans (halmax b hb) hlt.le, hbemin⟩
      rw [hpair, Finset.card_pair hne]
      exact ⟨1, rfl⟩
    · have hempty : (L.filter fun a => Alternating (L.erase a) true) = ∅ := by
        rw [hG]
        refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
        obtain ⟨hxL, hx1, hx2⟩ := Finset.mem_filter.1 hx
        have h1 : |al| ≤ |x| := hx1 al halA
        have h2 : |x| ≤ |be| := hx2 be hbeB
        exact hne (habs al (hAsub halA) be (hBsub hbeB) (by omega))
      rw [hempty, Finset.card_empty]
      exact ⟨0, rfl⟩
  exact ⟨fun h => absurd h (Nat.not_odd_iff_even.2 heven), fun h => absurd h hrhs⟩

/-! ### Flags -/

/-- A **flag**: a strictly increasing chain of nonzero sign vectors, indexed in increasing
order. -/
def IsFlag {k n : ℕ} (c : Fin k → (Fin n → SignType)) : Prop :=
  (∀ i, c i ≠ 0) ∧ ∀ i j : Fin k, i < j → Nested (c i) (c j) ∧ c i ≠ c j

instance {k n : ℕ} (c : Fin k → (Fin n → SignType)) : Decidable (IsFlag c) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem IsFlag.ne_zero {k n : ℕ} {c : Fin k → (Fin n → SignType)} (h : IsFlag c) (i : Fin k) :
    c i ≠ 0 := h.1 i

theorem IsFlag.injective {k n : ℕ} {c : Fin k → (Fin n → SignType)} (h : IsFlag c) :
    Function.Injective c := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (h.2 i j hlt).2
  · exact heq
  · exact absurd hij.symm (h.2 j i hgt).2

/-- A subflag: precomposing with a strictly monotone reindexing. -/
theorem IsFlag.comp {k l n : ℕ} {c : Fin k → (Fin n → SignType)} (h : IsFlag c)
    {e : Fin l → Fin k} (he : StrictMono e) : IsFlag (c ∘ e) :=
  ⟨fun _ => h.1 _, fun _ _ hij => h.2 _ _ (he hij)⟩

theorem neg_inj_fun {n : ℕ} {x y : Fin n → SignType} (h : -x = -y) : x = y := by
  funext t
  have h1 : -(x t) = -(y t) := by
    have := congrFun h t; simpa using this
  have := congrArg (fun a : SignType => -a) h1
  simpa [signType_neg_neg] using this

theorem nested_neg {n : ℕ} {x y : Fin n → SignType} (h : Nested x y) : Nested (-x) (-y) := by
  intro i hi
  simp only [Pi.neg_apply] at hi ⊢
  have hx : x i ≠ 0 := by
    intro h0; rw [h0] at hi; exact hi (by decide)
  rw [h i hx]

theorem IsFlag.neg {k n : ℕ} {c : Fin k → (Fin n → SignType)} (h : IsFlag c) :
    IsFlag (fun i => -(c i)) :=
  ⟨fun i => neg_fun_ne_zero (h.1 i), fun i j hij =>
    ⟨nested_neg (h.2 i j hij).1, fun he => (h.2 i j hij).2 (neg_inj_fun he)⟩⟩

theorem neg_neg_flag {k n : ℕ} (c : Fin k → (Fin n → SignType)) :
    (fun i => -((fun j => -(c j)) i)) = c := by
  funext i t
  simp only [Pi.neg_apply]
  exact signType_neg_neg _

/-! #### Supports, and the top of a full flag -/

/-- The support of a sign vector. -/
def supp {n : ℕ} (x : Fin n → SignType) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0

theorem mem_supp {n : ℕ} {x : Fin n → SignType} {i : Fin n} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

theorem supp_nonempty {n : ℕ} {x : Fin n → SignType} (hx : x ≠ 0) : (supp x).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact ⟨i, mem_supp.2 hi⟩

theorem supp_subset_of_nested {n : ℕ} {x y : Fin n → SignType} (h : Nested x y) :
    supp x ⊆ supp y := by
  intro i hi
  rw [mem_supp] at hi ⊢
  rw [h i hi]
  exact hi

theorem eq_of_nested_of_supp_subset {n : ℕ} {x y : Fin n → SignType} (h : Nested x y)
    (hs : supp y ⊆ supp x) : x = y := by
  refine funext fun i => ?_
  by_cases hi : x i = 0
  · by_cases hj : y i = 0
    · rw [hi, hj]
    · exact absurd (mem_supp.1 (hs (mem_supp.2 hj))) (by rw [hi]; exact fun h => h rfl)
  · exact (h i hi).symm

theorem card_supp_lt_of_nested {n : ℕ} {x y : Fin n → SignType} (h : Nested x y) (hne : x ≠ y) :
    (supp x).card < (supp y).card := by
  refine Finset.card_lt_card (lt_of_le_of_ne (supp_subset_of_nested h) ?_)
  intro heq
  exact hne (eq_of_nested_of_supp_subset h (le_of_eq heq.symm))

/-- Ranks strictly increase along a flag, so the `j`-th member has support at least `j + 1`. -/
theorem card_supp_ge {k n : ℕ} {c : Fin k → (Fin n → SignType)} (hc : IsFlag c) :
    ∀ (j : ℕ) (hj : j < k), j + 1 ≤ (supp (c ⟨j, hj⟩)).card := by
  intro j
  induction j with
  | zero => intro _; exact Finset.card_pos.2 (supp_nonempty (hc.1 _))
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hlt : (⟨j, by omega⟩ : Fin k) < ⟨j + 1, hj⟩ := by simp [Fin.lt_def]
    have h2 := hc.2 _ _ hlt
    have := card_supp_lt_of_nested h2.1 h2.2
    omega

/-- Ranks are bounded above along a full flag too, so the `i`-th member has support exactly
`i + 1`: the ranks of a full flag run through `1, 2, …, n`. -/
theorem card_supp_le {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c) :
    ∀ (t i : ℕ) (hi : i < m + 1), i + t = m → (supp (c ⟨i, hi⟩)).card ≤ i + 1 := by
  intro t
  induction t with
  | zero =>
    intro i hi ht
    have hcard : (supp (c ⟨i, hi⟩)).card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  | succ t ih =>
    intro i hi ht
    have hi' : i + 1 < m + 1 := by omega
    have h1 := ih (i + 1) hi' (by omega)
    have hlt : (⟨i, hi⟩ : Fin (m + 1)) < ⟨i + 1, hi'⟩ := by simp [Fin.lt_def]
    have h2 := hc.2 _ _ hlt
    have := card_supp_lt_of_nested h2.1 h2.2
    omega

theorem card_supp_eq {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c)
    (i : Fin (m + 1)) : (supp (c i)).card = (i : ℕ) + 1 := by
  have h1 := card_supp_ge hc i.val i.isLt
  have h2 := card_supp_le hc (m - i.val) i.val i.isLt (by omega)
  have he : (⟨i.val, i.isLt⟩ : Fin (m + 1)) = i := rfl
  rw [he] at h1 h2
  omega

/-- **The top of a full flag has full support.** -/
theorem supp_last_eq_univ {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c) :
    supp (c (Fin.last m)) = Finset.univ := by
  have h := card_supp_ge hc m (by omega)
  have he : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [he] at h
  refine Finset.eq_univ_of_card _ ?_
  rw [Fintype.card_fin]
  have h2 : (supp (c (Fin.last m))).card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem last_ne_zero {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c)
    (t : Fin (m + 1)) : c (Fin.last m) t ≠ 0 :=
  mem_supp.1 (by rw [supp_last_eq_univ hc]; exact Finset.mem_univ t)

/-- Along a full flag, every nonzero coordinate already carries the sign it has at the top. -/
theorem coord_eq_top {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c)
    (i t : Fin (m + 1)) : c i t = 0 ∨ c i t = c (Fin.last m) t := by
  by_cases h : c i t = 0
  · exact Or.inl h
  · refine Or.inr ?_
    rcases eq_or_lt_of_le (Fin.le_last i) with heq | hlt
    · rw [heq]
    · rw [(hc.2 i (Fin.last m) hlt).1 t h]

/-- The set of labels occurring along a flag. -/
def labels {k n : ℕ} (lam : (Fin n → SignType) → ℤ) (c : Fin k → (Fin n → SignType)) :
    Finset ℤ :=
  Finset.image (fun i => lam (c i)) Finset.univ

theorem mem_labels {k n : ℕ} {lam : (Fin n → SignType) → ℤ} {c : Fin k → (Fin n → SignType)}
    {a : ℤ} : a ∈ labels lam c ↔ ∃ i, lam (c i) = a := by
  simp [labels]

theorem labels_neg {k n : ℕ} (lam : (Fin n → SignType) → ℤ)
    (hanti : ∀ x : Fin n → SignType, lam (-x) = - lam x) (c : Fin k → (Fin n → SignType)) :
    labels lam (fun i => -(c i)) = (labels lam c).image (fun a => -a) := by
  ext a
  simp only [mem_labels, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨lam (c i), ⟨i, rfl⟩, (hanti (c i)).symm⟩
  · rintro ⟨b, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, hanti (c i)⟩

theorem card_labels_le {k n : ℕ} (lam : (Fin n → SignType) → ℤ)
    (c : Fin k → (Fin n → SignType)) : (labels lam c).card ≤ k := by
  rw [labels]
  refine le_trans (Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => lam (c i))) ?_
  simp

/-- The **positively alternating full flags**: what Ky Fan's lemma counts. -/
def paFlags {n : ℕ} (lam : (Fin n → SignType) → ℤ) : Finset (Fin n → (Fin n → SignType)) :=
  Finset.univ.filter fun c =>
    IsFlag c ∧ Alternating (labels lam c) true ∧ (labels lam c).card = n

theorem mem_paFlags {n : ℕ} {lam : (Fin n → SignType) → ℤ} {c : Fin n → (Fin n → SignType)} :
    c ∈ paFlags lam ↔
      IsFlag c ∧ Alternating (labels lam c) true ∧ (labels lam c).card = n := by
  simp [paFlags]

/-! ### The upper hemisphere -/

/-- The upper (closed) hemisphere of the octahedron: the sign vectors whose last coordinate is
not `-1`.  As a subcomplex this is the cone over `Σ_{n-1}` with apex `+e_n`, a ball whose
boundary is `Σ_{n-1}`. -/
def Upper {m : ℕ} (x : Fin (m + 1) → SignType) : Prop := x (Fin.last m) ≠ -1

instance {m : ℕ} (x : Fin (m + 1) → SignType) : Decidable (Upper x) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- A **door**: the label condition on a codimension-one flag. -/
def IsDoor {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (d : Fin m → (Fin (m + 1) → SignType)) : Prop :=
  Alternating (labels lam d) true ∧ (labels lam d).card = m

instance {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (d : Fin m → (Fin (m + 1) → SignType)) : Decidable (IsDoor lam d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The **rooms**: full flags lying in the upper hemisphere. -/
def rooms (m : ℕ) : Finset (Fin (m + 1) → (Fin (m + 1) → SignType)) :=
  Finset.univ.filter fun c => IsFlag c ∧ ∀ i, Upper (c i)

/-- The rooms whose labels are all distinct and alternating (with either start sign). -/
def specialUpper {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    Finset (Fin (m + 1) → (Fin (m + 1) → SignType)) :=
  Finset.univ.filter fun c => (IsFlag c ∧ ∀ i, Upper (c i)) ∧ (labels lam c).card = m + 1 ∧
    (Alternating (labels lam c) true ∨ Alternating (labels lam c) false)

/-- The doors: codimension-one flags in the upper hemisphere with `m` distinct, positively
alternating labels. -/
def doorFlags {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    Finset (Fin m → (Fin (m + 1) → SignType)) :=
  Finset.univ.filter fun d => (IsFlag d ∧ ∀ j, Upper (d j)) ∧ IsDoor lam d

/-- The **boundary** doors: those lying in `Σ_{m}`, i.e. with every last coordinate `0`. -/
def bdryDoorFlags {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    Finset (Fin m → (Fin (m + 1) → SignType)) :=
  Finset.univ.filter fun d => (IsFlag d ∧ ∀ j, d j (Fin.last m) = 0) ∧ IsDoor lam d

/-- The incidences between rooms and the doors they contain, recorded as a pair
`(room, index of the deleted vertex)`. -/
def doorPairs {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    Finset ((Fin (m + 1) → (Fin (m + 1) → SignType)) × Fin (m + 1)) :=
  Finset.univ.filter fun p =>
    (IsFlag p.1 ∧ ∀ i, Upper (p.1 i)) ∧ IsDoor lam (p.1 ∘ Fin.succAbove p.2)

/-- The rooms containing a given door. -/
def extensions {m : ℕ} (d : Fin m → (Fin (m + 1) → SignType)) :
    Finset (Fin (m + 1) → (Fin (m + 1) → SignType)) :=
  Finset.univ.filter fun c =>
    (IsFlag c ∧ ∀ i, Upper (c i)) ∧ ∃ i : Fin (m + 1), c ∘ Fin.succAbove i = d

theorem mem_rooms {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} :
    c ∈ rooms m ↔ IsFlag c ∧ ∀ i, Upper (c i) := by
  rw [rooms, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem mem_specialUpper {m : ℕ} {lam : (Fin (m + 1) → SignType) → ℤ}
    {c : Fin (m + 1) → (Fin (m + 1) → SignType)} :
    c ∈ specialUpper lam ↔ (IsFlag c ∧ ∀ i, Upper (c i)) ∧ (labels lam c).card = m + 1 ∧
      (Alternating (labels lam c) true ∨ Alternating (labels lam c) false) := by
  rw [specialUpper, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem mem_doorFlags {m : ℕ} {lam : (Fin (m + 1) → SignType) → ℤ}
    {d : Fin m → (Fin (m + 1) → SignType)} :
    d ∈ doorFlags lam ↔ (IsFlag d ∧ ∀ j, Upper (d j)) ∧ IsDoor lam d := by
  rw [doorFlags, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem mem_bdryDoorFlags {m : ℕ} {lam : (Fin (m + 1) → SignType) → ℤ}
    {d : Fin m → (Fin (m + 1) → SignType)} :
    d ∈ bdryDoorFlags lam ↔ (IsFlag d ∧ ∀ j, d j (Fin.last m) = 0) ∧ IsDoor lam d := by
  rw [bdryDoorFlags, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem mem_doorPairs {m : ℕ} {lam : (Fin (m + 1) → SignType) → ℤ}
    {p : (Fin (m + 1) → (Fin (m + 1) → SignType)) × Fin (m + 1)} :
    p ∈ doorPairs lam ↔
      (IsFlag p.1 ∧ ∀ i, Upper (p.1 i)) ∧ IsDoor lam (p.1 ∘ Fin.succAbove p.2) := by
  rw [doorPairs, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem mem_extensions {m : ℕ} {d : Fin m → (Fin (m + 1) → SignType)}
    {c : Fin (m + 1) → (Fin (m + 1) → SignType)} :
    c ∈ extensions d ↔
      (IsFlag c ∧ ∀ i, Upper (c i)) ∧ ∃ i : Fin (m + 1), c ∘ Fin.succAbove i = d := by
  rw [extensions, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-! ### The two counts -/

/-! #### Restriction, and the fillings of a gap -/

theorem nested_trans {n : ℕ} {x y z : Fin n → SignType} (h1 : Nested x y) (h2 : Nested y z) :
    Nested x z := by
  intro i hi
  rw [h2 i (by rw [h1 i hi]; exact hi), h1 i hi]

theorem nested_antisymm {n : ℕ} {x y : Fin n → SignType} (h1 : Nested x y) (h2 : Nested y x) :
    x = y :=
  eq_of_nested_of_supp_subset h1 (supp_subset_of_nested h2)

/-- The restriction of a sign vector to a set of coordinates. -/
def restr {n : ℕ} (y : Fin n → SignType) (S : Finset (Fin n)) : Fin n → SignType :=
  fun i => if i ∈ S then y i else 0

theorem restr_apply_of_mem {n : ℕ} {y : Fin n → SignType} {S : Finset (Fin n)} {i : Fin n}
    (h : i ∈ S) : restr y S i = y i := by rw [restr, ite_eq_left h]

theorem restr_apply_of_notMem {n : ℕ} {y : Fin n → SignType} {S : Finset (Fin n)} {i : Fin n}
    (h : i ∉ S) : restr y S i = 0 := by rw [restr, ite_eq_right h]

theorem supp_restr {n : ℕ} (y : Fin n → SignType) (S : Finset (Fin n)) :
    supp (restr y S) = S ∩ supp y := by
  ext i
  rw [mem_supp, Finset.mem_inter, mem_supp]
  by_cases h : i ∈ S
  · rw [restr_apply_of_mem h]; exact ⟨fun hh => ⟨h, hh⟩, fun hh => hh.2⟩
  · rw [restr_apply_of_notMem h]; exact ⟨fun hh => absurd rfl hh, fun hh => absurd hh.1 h⟩

theorem nested_restr {n : ℕ} (y : Fin n → SignType) (S : Finset (Fin n)) :
    Nested (restr y S) y := by
  intro i hi
  by_cases h : i ∈ S
  · rw [restr_apply_of_mem h]
  · rw [restr_apply_of_notMem h] at hi; exact absurd rfl hi

/-- A face of `y` is the restriction of `y` to its own support. -/
theorem restr_supp_self {n : ℕ} {x y : Fin n → SignType} (h : Nested x y) :
    restr y (supp x) = x := by
  funext i
  by_cases hi : i ∈ supp x
  · rw [restr_apply_of_mem hi, h i (mem_supp.1 hi)]
  · rw [restr_apply_of_notMem hi]
    exact (not_not.1 (fun hc => hi (mem_supp.2 hc))).symm

theorem nested_restr_of_subset {n : ℕ} {x y : Fin n → SignType} (h : Nested x y)
    {S : Finset (Fin n)} (hS : supp x ⊆ S) : Nested x (restr y S) := by
  intro i hi
  have hiS : i ∈ S := hS (mem_supp.2 hi)
  rw [restr_apply_of_mem hiS, h i hi]

/-- **Two fillings.**  If `x` is a face of `y` and the support of `y` is two larger, then exactly
two sign vectors lie strictly between them: `x` together with one of the two extra coordinates
of `y`. -/
theorem card_strictly_between {n : ℕ} {x y : Fin n → SignType} (h : Nested x y)
    (hc : (supp y).card = (supp x).card + 2) :
    (Finset.univ.filter fun z : Fin n → SignType =>
      Nested x z ∧ Nested z y ∧ z ≠ x ∧ z ≠ y).card = 2 := by
  classical
  have hxy : supp x ⊆ supp y := supp_subset_of_nested h
  have hcard : (supp y \ supp x).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hxy, hc]; omega
  rw [← hcard]
  refine (Finset.card_bij (fun b _ => restr y (insert b (supp x))) ?_ ?_ ?_).symm
  · intro b hb
    rw [Finset.mem_sdiff] at hb
    have hins : insert b (supp x) ⊆ supp y := Finset.insert_subset hb.1 hxy
    have hsupp : supp (restr y (insert b (supp x))) = insert b (supp x) := by
      rw [supp_restr, Finset.inter_eq_left.2 hins]
    have hcards : (supp (restr y (insert b (supp x)))).card = (supp x).card + 1 := by
      rw [hsupp, Finset.card_insert_of_notMem hb.2]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
      nested_restr_of_subset h (Finset.subset_insert _ _), nested_restr _ _, ?_, ?_⟩
    · intro hz; rw [hz] at hcards; omega
    · intro hz; rw [hz] at hcards; omega
  · intro b hb b' hb' hbb
    rw [Finset.mem_sdiff] at hb hb'
    have hins : insert b (supp x) ⊆ supp y := Finset.insert_subset hb.1 hxy
    have hins' : insert b' (supp x) ⊆ supp y := Finset.insert_subset hb'.1 hxy
    have h1 : insert b (supp x) = insert b' (supp x) := by
      have hcg := congrArg supp hbb
      rwa [supp_restr, supp_restr, Finset.inter_eq_left.2 hins,
        Finset.inter_eq_left.2 hins'] at hcg
    have hb2 : b ∈ insert b' (supp x) := h1 ▸ Finset.mem_insert_self b (supp x)
    rcases Finset.mem_insert.1 hb2 with hh | hh
    · exact hh
    · exact absurd hh hb.2
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨-, hxz, hzy, hzx, hzy'⟩ := hz
    have h1 : supp x ⊆ supp z := supp_subset_of_nested hxz
    have h2 : supp z ⊆ supp y := supp_subset_of_nested hzy
    have hne1 : supp z ≠ supp x := by
      intro hc'
      exact hzx (by rw [← restr_supp_self hzy, hc', restr_supp_self h])
    have hne2 : supp z ≠ supp y := by
      intro hc'
      exact hzy' (by rw [← restr_supp_self hzy, hc', restr_supp_self (fun _ _ => rfl)])
    have hlt1 : (supp x).card < (supp z).card :=
      Finset.card_lt_card (lt_of_le_of_ne h1 (Ne.symm hne1))
    have hlt2 : (supp z).card < (supp y).card :=
      Finset.card_lt_card (lt_of_le_of_ne h2 hne2)
    have hcz : (supp z).card = (supp x).card + 1 := by omega
    have hsd : (supp z \ supp x).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 h1, hcz]; omega
    obtain ⟨b, hbeq⟩ := Finset.card_eq_one.1 hsd
    have hbz : b ∈ supp z := (Finset.mem_sdiff.1 (hbeq ▸ Finset.mem_singleton_self b)).1
    have hbx : b ∉ supp x := (Finset.mem_sdiff.1 (hbeq ▸ Finset.mem_singleton_self b)).2
    refine ⟨b, Finset.mem_sdiff.2 ⟨h2 hbz, hbx⟩, ?_⟩
    have hsz : supp z = insert b (supp x) := by
      refine Finset.Subset.antisymm ?_ (Finset.insert_subset hbz h1)
      intro w hw
      by_cases hwx : w ∈ supp x
      · exact Finset.mem_insert_of_mem hwx
      · have hws : w ∈ supp z \ supp x := Finset.mem_sdiff.2 ⟨hw, hwx⟩
        rw [hbeq, Finset.mem_singleton] at hws
        exact Finset.mem_insert.2 (Or.inl hws)
    rw [← hsz, restr_supp_self hzy]

/-- **Two fillings at the top, one on the boundary.**  If `x` misses exactly the coordinate `q`,
the sign vectors strictly above it are `x` with either sign at `q`; the hemisphere condition
keeps both unless `q` is the last coordinate, when it keeps only `+1`. -/
theorem card_top_fillings {m : ℕ} {x : Fin (m + 1) → SignType} {q : Fin (m + 1)}
    (hx : supp x = ({q} : Finset (Fin (m + 1)))ᶜ) (hux : Upper x) :
    (Finset.univ.filter fun z : Fin (m + 1) → SignType =>
        Nested x z ∧ z ≠ x ∧ Upper z).card = if q = Fin.last m then 1 else 2 := by
  classical
  have hxq : x q = 0 := by
    have hq : q ∉ supp x := by rw [hx]; simp
    exact not_not.1 fun hc => hq (mem_supp.2 hc)
  have hxi : ∀ i, i ≠ q → x i ≠ 0 := by
    intro i hi
    refine mem_supp.1 ?_
    rw [hx]
    simpa using hi
  have hset : (Finset.univ.filter fun z : Fin (m + 1) → SignType =>
        Nested x z ∧ z ≠ x ∧ Upper z)
      = (Finset.univ.filter fun s : SignType => s ≠ 0 ∧ Upper (Function.update x q s)).image
          (fun s => Function.update x q s) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hxz, hzx, huz⟩
      have hzq : z q ≠ 0 := by
        intro h0
        refine hzx (eq_of_nested_of_supp_subset hxz ?_).symm
        intro i hi
        rw [hx]
        simp only [Finset.mem_compl, Finset.mem_singleton]
        intro hiq
        rw [hiq] at hi
        exact (mem_supp.1 hi) h0
      have hzeq : z = Function.update x q (z q) := by
        funext i
        by_cases hi : i = q
        · rw [hi, Function.update_self]
        · rw [Function.update_of_ne hi, hxz i (hxi i hi)]
      exact ⟨z q, ⟨hzq, by rw [← hzeq]; exact huz⟩, hzeq.symm⟩
    · rintro ⟨s, ⟨hs0, hus⟩, rfl⟩
      refine ⟨?_, ?_, hus⟩
      · intro i hi
        have hiq : i ≠ q := fun hc => hi (by rw [hc, hxq])
        rw [Function.update_of_ne hiq]
      · intro hc
        have := congrFun hc q
        rw [Function.update_self, hxq] at this
        exact hs0 this
  rw [hset, Finset.card_image_of_injective _ (fun s s' hss => by
    have := congrFun hss q
    rwa [Function.update_self, Function.update_self] at this)]
  by_cases hq : q = Fin.last m
  · rw [ite_eq_left hq]
    have hcond : ∀ s : SignType, Upper (Function.update x q s) ↔ s ≠ -1 := by
      intro s
      rw [Upper, ← hq, Function.update_self]
    have : (Finset.univ.filter fun s : SignType => s ≠ 0 ∧ Upper (Function.update x q s))
        = Finset.univ.filter fun s : SignType => s ≠ 0 ∧ s ≠ -1 := by
      refine Finset.filter_congr fun s _ => ?_
      rw [hcond s]
    rw [this]
    decide
  · rw [ite_eq_right hq]
    have hcond : ∀ s : SignType, Upper (Function.update x q s) := by
      intro s
      rw [Upper, Function.update_of_ne (fun hc => hq hc.symm)]
      exact hux
    have : (Finset.univ.filter fun s : SignType => s ≠ 0 ∧ Upper (Function.update x q s))
        = Finset.univ.filter fun s : SignType => s ≠ 0 := by
      refine Finset.filter_congr fun s _ => ?_
      exact and_iff_left (hcond s)
    rw [this]
    decide

/-! #### The rank profile of a codimension-one flag -/

/-- Ranks grow by at least one at each step of a flag. -/
theorem card_supp_add_le {k n : ℕ} {c : Fin k → (Fin n → SignType)} (hc : IsFlag c) :
    ∀ (s a : ℕ) (ha : a < k) (hb : a + s < k),
      (supp (c ⟨a, ha⟩)).card + s ≤ (supp (c ⟨a + s, hb⟩)).card := by
  intro s
  induction s with
  | zero => intro a ha hb; simp
  | succ s ih =>
    intro a ha hb
    have hb' : a + s < k := by omega
    have hb'' : a + s + 1 < k := by omega
    have h1 := ih a ha hb'
    have hlt : (⟨a + s, hb'⟩ : Fin k) < ⟨a + s + 1, hb''⟩ := by simp [Fin.lt_def]
    have h2 := hc.2 _ _ hlt
    have h3 := card_supp_lt_of_nested h2.1 h2.2
    have hgoal : (supp (c ⟨a + (s + 1), hb⟩)).card = (supp (c ⟨a + s + 1, hb''⟩)).card := rfl
    rw [hgoal]
    omega

/-- Ranks are bounded above along any flag: the `i`-th member leaves room for the `k - 1 - i`
members above it. -/
theorem card_supp_le_gen {k n : ℕ} {c : Fin k → (Fin n → SignType)} (hc : IsFlag c) :
    ∀ (t a : ℕ) (ha : a < k), a + t + 1 = k → (supp (c ⟨a, ha⟩)).card + t ≤ n := by
  intro t
  induction t with
  | zero =>
    intro a ha _
    have hcard : (supp (c ⟨a, ha⟩)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  | succ t ih =>
    intro a ha ht
    have ha' : a + 1 < k := by omega
    have h1 := ih (a + 1) ha' (by omega)
    have hlt : (⟨a, ha⟩ : Fin k) < ⟨a + 1, ha'⟩ := by simp [Fin.lt_def]
    have h2 := hc.2 _ _ hlt
    have := card_supp_lt_of_nested h2.1 h2.2
    omega

/-- **The rank profile of a codimension-one flag.**  A flag of length `m` in `Σ_{m+1}` has ranks
`1, 2, …` up to a threshold `t` and then `t + 2, t + 3, …`: it misses exactly the rank `t + 1`. -/
theorem exists_threshold {m : ℕ} {d : Fin m → (Fin (m + 1) → SignType)} (hd : IsFlag d) :
    ∃ t : ℕ, t ≤ m ∧ (∀ j : Fin m, (j : ℕ) < t → (supp (d j)).card = (j : ℕ) + 1)
      ∧ (∀ j : Fin m, t ≤ (j : ℕ) → (supp (d j)).card = (j : ℕ) + 2) := by
  classical
  -- the two-sided bound on each rank
  have hlow : ∀ j : Fin m, (j : ℕ) + 1 ≤ (supp (d j)).card := by
    intro j
    have h := card_supp_ge hd j.val j.isLt
    have he : (⟨j.val, j.isLt⟩ : Fin m) = j := rfl
    rwa [he] at h
  have hhigh : ∀ j : Fin m, (supp (d j)).card ≤ (j : ℕ) + 2 := by
    intro j
    have h := card_supp_le_gen hd (m - 1 - j.val) j.val j.isLt (by omega)
    have he : (⟨j.val, j.isLt⟩ : Fin m) = j := rfl
    rw [he] at h
    omega
  set D := Finset.univ.filter (fun j : Fin m => (supp (d j)).card = (j : ℕ) + 1) with hD
  have hdown : ∀ j ∈ D, ∀ j' : Fin m, j' ≤ j → j' ∈ D := by
    intro j hj j' hjj
    rw [hD, Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : (j' : ℕ) ≤ (j : ℕ) := hjj
    have hstep := card_supp_add_le hd ((j : ℕ) - j') j'.val j'.isLt (by omega)
    have he1 : (⟨j'.val, j'.isLt⟩ : Fin m) = j' := rfl
    have he2 : (⟨(j' : ℕ) + ((j : ℕ) - j'), by omega⟩ : Fin m) = j := by
      apply Fin.ext; simp; omega
    rw [he1, he2] at hstep
    have := hlow j'
    omega
  have hmem : ∀ j : Fin m, j ∈ D ↔ (j : ℕ) < D.card := by
    intro j
    constructor
    · intro hj
      have hsub : Finset.Iic j ⊆ D := by
        intro j' hj'
        exact hdown j hj j' (Finset.mem_Iic.1 hj')
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hcard
      by_contra hj
      have hsub : D ⊆ Finset.Iio j := by
        intro j' hj'
        rw [Finset.mem_Iio]
        by_contra hc
        exact hj (hdown j' hj' j (not_lt.1 hc))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  refine ⟨D.card, ?_, ?_, ?_⟩
  · have hle := Finset.card_le_univ D
    rw [Fintype.card_fin] at hle
    exact hle
  · intro j hj
    have := (hmem j).2 hj
    rw [hD, Finset.mem_filter] at this
    exact this.2
  · intro j hj
    have hnot : j ∉ D := fun hc => by
      have := (hmem j).1 hc
      omega
    rw [hD, Finset.mem_filter] at hnot
    have hne : (supp (d j)).card ≠ (j : ℕ) + 1 := fun hcc => hnot ⟨Finset.mem_univ _, hcc⟩
    have hl := hlow j
    have hh := hhigh j
    omega

/-! #### Inserting one vertex into a codimension-one flag -/

theorem upper_of_nested {m : ℕ} {z y : Fin (m + 1) → SignType} (h : Nested z y) (hy : Upper y) :
    Upper z := by
  intro hc
  rw [Upper, h (Fin.last m) (by rw [hc]; decide)] at hy
  exact hy hc

theorem succAbove_lt_self_iff {m : ℕ} (p : Fin (m + 1)) (j : Fin m) :
    p.succAbove j < p ↔ (j : ℕ) < (p : ℕ) := by
  rw [Fin.succAbove_lt_iff_castSucc_lt]
  simp [Fin.lt_def]

theorem lt_succAbove_self_iff {m : ℕ} (p : Fin (m + 1)) (j : Fin m) :
    p < p.succAbove j ↔ (p : ℕ) ≤ (j : ℕ) := by
  rw [Fin.lt_succAbove_iff_le_castSucc]
  simp [Fin.le_def]

/-- Inserting a vertex `z` at position `i` of a flag `d` gives a flag exactly when `z` is
nonzero and sits strictly between the members of `d` below `i` and those above it. -/
theorem isFlag_insertNth {m : ℕ} {d : Fin m → (Fin (m + 1) → SignType)} (hd : IsFlag d)
    (i : Fin (m + 1)) (z : Fin (m + 1) → SignType) :
    IsFlag (Fin.insertNth i z d) ↔
      (z ≠ 0 ∧ (∀ j : Fin m, (j : ℕ) < (i : ℕ) → Nested (d j) z ∧ d j ≠ z)
        ∧ (∀ j : Fin m, (i : ℕ) ≤ (j : ℕ) → Nested z (d j) ∧ z ≠ d j)) := by
  constructor
  · rintro ⟨h0, hmono⟩
    refine ⟨?_, ?_, ?_⟩
    · have := h0 i; rwa [Fin.insertNth_apply_same] at this
    · intro j hj
      have hlt : i.succAbove j < i := (succAbove_lt_self_iff i j).2 hj
      have := hmono _ _ hlt
      rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at this
    · intro j hj
      have hlt : i < i.succAbove j := (lt_succAbove_self_iff i j).2 hj
      have := hmono _ _ hlt
      rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at this
  · rintro ⟨hz0, hbelow, habove⟩
    constructor
    · refine (Fin.forall_iff_succAbove i).2 ⟨?_, ?_⟩
      · rw [Fin.insertNth_apply_same]; exact hz0
      · intro j; rw [Fin.insertNth_apply_succAbove]; exact hd.1 j
    · refine (Fin.forall_iff_succAbove i).2 ⟨?_, ?_⟩
      · refine (Fin.forall_iff_succAbove i).2 ⟨?_, ?_⟩
        · intro hlt; exact absurd hlt (lt_irrefl i)
        · intro j hlt
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          exact habove j ((lt_succAbove_self_iff i j).1 hlt)
      · intro j
        refine (Fin.forall_iff_succAbove i).2 ⟨?_, ?_⟩
        · intro hlt
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          exact hbelow j ((succAbove_lt_self_iff i j).1 hlt)
        · intro j' hlt
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hd.2 j j' ((Fin.strictMono_succAbove i).lt_iff_lt.1 hlt)

theorem upper_insertNth {m : ℕ} {d : Fin m → (Fin (m + 1) → SignType)}
    (hdU : ∀ j, Upper (d j)) (i : Fin (m + 1)) (z : Fin (m + 1) → SignType) :
    (∀ k, Upper (Fin.insertNth (α := fun _ => Fin (m + 1) → SignType) i z d k)) ↔ Upper z := by
  constructor
  · intro h
    have := h i; rwa [Fin.insertNth_apply_same] at this
  · intro h
    refine (Fin.forall_iff_succAbove i).2 ⟨?_, ?_⟩
    · rw [Fin.insertNth_apply_same]; exact h
    · intro j; rw [Fin.insertNth_apply_succAbove]; exact hdU j

/-- **The insertion position is forced.**  A full flag extending `d` inserts its extra vertex at
the one rank `d` misses. -/
theorem insert_index_eq {m : ℕ} {d : Fin m → (Fin (m + 1) → SignType)} {t : ℕ} (htm : t ≤ m)
    (hlow : ∀ j : Fin m, (j : ℕ) < t → (supp (d j)).card = (j : ℕ) + 1)
    (hhigh : ∀ j : Fin m, t ≤ (j : ℕ) → (supp (d j)).card = (j : ℕ) + 2)
    {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c) {i : Fin (m + 1)}
    (hci : c ∘ Fin.succAbove i = d) : (i : ℕ) = t := by
  have hrank : ∀ j : Fin m, (supp (d j)).card = ((i.succAbove j : Fin (m + 1)) : ℕ) + 1 := by
    intro j
    have hdj : d j = c (i.succAbove j) := by rw [← hci]; rfl
    rw [hdj, card_supp_eq hc]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have him : (i : ℕ) < m := by omega
    have h1 : (supp (d ⟨(i : ℕ), him⟩)).card = (i : ℕ) + 1 := hlow ⟨(i : ℕ), him⟩ hlt
    have h2 : i.succAbove ⟨(i : ℕ), him⟩ = (⟨(i : ℕ), him⟩ : Fin m).succ := by
      refine Fin.succAbove_of_le_castSucc i _ ?_
      simp
    have h3 := hrank ⟨(i : ℕ), him⟩
    rw [h2] at h3
    simp only [Fin.val_succ] at h3
    omega
  · have htm' : t < m := by omega
    have h1 : (supp (d ⟨t, htm'⟩)).card = t + 2 := hhigh ⟨t, htm'⟩ (le_refl t)
    have h2 : i.succAbove ⟨t, htm'⟩ = (⟨t, htm'⟩ : Fin m).castSucc := by
      refine Fin.succAbove_of_castSucc_lt i _ ?_
      simp [Fin.lt_def]
      omega
    have h3 := hrank ⟨t, htm'⟩
    rw [h2] at h3
    simp only [Fin.val_castSucc] at h3
    omega

/-- **Each door lies in two rooms, one if it lies in the boundary.**  This is the statement that
the order complex of the upper hemisphere is a pseudomanifold with boundary `Σ_{m}`: a
codimension-one flag misses exactly one rank (`exists_threshold`), the insertion position is
forced (`insert_index_eq`), and there are exactly two ways to fill that rank in
(`card_strictly_between`, `card_top_fillings`) — except when the missing rank is the top one
*and* the flag already uses up all of the first `m` coordinates, when the only admissible top
element is the one with last coordinate `+1`. -/
theorem card_extensions {m : ℕ} (d : Fin m → (Fin (m + 1) → SignType))
    (hd : IsFlag d) (hdU : ∀ j, Upper (d j)) :
    (extensions d).card = if ∀ j, d j (Fin.last m) = 0 then 1 else 2 := by
  classical
  obtain ⟨t, htm, hlow, hhigh⟩ := exists_threshold hd
  have hnest : ∀ j j' : Fin m, (j : ℕ) ≤ (j' : ℕ) → Nested (d j) (d j') := by
    intro j j' h
    rcases eq_or_lt_of_le h with he | hlt
    · have hjj : j = j' := Fin.val_injective he
      rw [hjj]
      exact fun _ _ => rfl
    · exact (hd.2 j j' (Fin.lt_def.2 hlt)).1
  -- the member of `d` just below the missing rank (the zero vector when that rank is `1`)
  obtain ⟨x, hxcard, hxU, hxlast, hbelow⟩ :
      ∃ x : Fin (m + 1) → SignType, (supp x).card = t ∧ Upper x ∧
        (x (Fin.last m) = 0 ↔ ∀ j : Fin m, (j : ℕ) < t → d j (Fin.last m) = 0) ∧
        ∀ z : Fin (m + 1) → SignType,
          (((∀ j : Fin m, (j : ℕ) < t → Nested (d j) z ∧ d j ≠ z) ∧ z ≠ 0)
            ↔ (Nested x z ∧ z ≠ x)) := by
    by_cases h0 : 0 < t
    · have hjlt : t - 1 < m := by omega
      have hjt : ((⟨t - 1, hjlt⟩ : Fin m) : ℕ) < t := by show t - 1 < t; omega
      refine ⟨d ⟨t - 1, hjlt⟩, ?_, hdU _, ?_, ?_⟩
      · have hh := hlow ⟨t - 1, hjlt⟩ hjt
        have hv : ((⟨t - 1, hjlt⟩ : Fin m) : ℕ) = t - 1 := rfl
        rw [hv] at hh
        omega
      · constructor
        · intro hzero j hj
          by_contra hc
          have hn : Nested (d j) (d ⟨t - 1, hjlt⟩) :=
            hnest j ⟨t - 1, hjlt⟩ (by show (j : ℕ) ≤ t - 1; omega)
          rw [hn (Fin.last m) hc] at hzero
          exact hc hzero
        · intro h
          exact h ⟨t - 1, hjlt⟩ hjt
      · intro z
        constructor
        · rintro ⟨hb, -⟩
          obtain ⟨h1, h2⟩ := hb ⟨t - 1, hjlt⟩ hjt
          exact ⟨h1, fun hc => h2 hc.symm⟩
        · rintro ⟨h1, h2⟩
          have hxz : (supp (d ⟨t - 1, hjlt⟩)).card < (supp z).card :=
            card_supp_lt_of_nested h1 (fun hc => h2 hc.symm)
          refine ⟨fun j hj => ⟨nested_trans
            (hnest j ⟨t - 1, hjlt⟩ (by show (j : ℕ) ≤ t - 1; omega)) h1, ?_⟩, ?_⟩
          · intro hc
            have hle : (supp (d j)).card ≤ (supp (d ⟨t - 1, hjlt⟩)).card :=
              Finset.card_le_card (supp_subset_of_nested
                (hnest j ⟨t - 1, hjlt⟩ (by show (j : ℕ) ≤ t - 1; omega)))
            rw [hc] at hle
            omega
          · intro hc
            rw [hc] at hxz
            have hz0 : (supp (0 : Fin (m + 1) → SignType)).card = 0 := by simp [supp]
            omega
    · refine ⟨0, ?_, ?_, ?_, ?_⟩
      · simp only [supp]
        have : ∀ i : Fin (m + 1), ¬ ((0 : Fin (m + 1) → SignType) i ≠ 0) := by
          intro i hc; exact hc rfl
        rw [Finset.filter_false_of_mem (fun i _ => this i), Finset.card_empty]
        omega
      · intro hc
        rw [Pi.zero_apply] at hc
        exact absurd hc (by decide)
      · exact ⟨fun _ j hj => absurd hj (by omega), fun _ => rfl⟩
      · intro z
        constructor
        · rintro ⟨-, hz⟩
          exact ⟨fun i hi => absurd rfl hi, fun hc => hz hc⟩
        · rintro ⟨-, hz⟩
          exact ⟨fun j hj => absurd hj (by omega), hz⟩
  -- the extensions are exactly the sign vectors filling the gap
  have hbij : (extensions d).card =
      (Finset.univ.filter fun z : Fin (m + 1) → SignType =>
        ((∀ j : Fin m, (j : ℕ) < t → Nested (d j) z ∧ d j ≠ z) ∧ z ≠ 0) ∧
        (∀ j : Fin m, t ≤ (j : ℕ) → Nested z (d j) ∧ z ≠ d j) ∧ Upper z).card := by
    refine (Finset.card_bij (fun z _ => Fin.insertNth ⟨t, by omega⟩ z d) ?_ ?_ ?_).symm
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨-, ⟨hb, hz0⟩, ha, hu⟩ := hz
      rw [mem_extensions]
      refine ⟨⟨(isFlag_insertNth hd ⟨t, by omega⟩ z).2 ⟨hz0, hb, ha⟩,
        (upper_insertNth hdU ⟨t, by omega⟩ z).2 hu⟩, ⟨⟨t, by omega⟩, ?_⟩⟩
      funext j
      exact Fin.insertNth_apply_succAbove _ _ _ j
    · intro z _ z' _ hzz
      have hval := congrFun hzz ⟨t, by omega⟩
      rwa [Fin.insertNth_apply_same, Fin.insertNth_apply_same] at hval
    · intro c hc
      rw [mem_extensions] at hc
      obtain ⟨⟨hcf, hcu⟩, i, hci⟩ := hc
      have hit : (i : ℕ) = t := insert_index_eq htm hlow hhigh hcf hci
      have hieq : (⟨t, by omega⟩ : Fin (m + 1)) = i := Fin.val_injective (by show t = (i : ℕ); omega)
      have hcc : Fin.insertNth i (c i) d = c := by
        rw [← hci]
        funext k
        refine Fin.succAboveCases i ?_ ?_ k
        · rw [Fin.insertNth_apply_same]
        · intro j; rw [Fin.insertNth_apply_succAbove]; rfl
      refine ⟨c i, ?_, by rw [hieq]; exact hcc⟩
      rw [Finset.mem_filter]
      have hf := (isFlag_insertNth hd i (c i)).1
      rw [hcc] at hf
      obtain ⟨h0, hb, ha⟩ := hf hcf
      rw [hit] at hb ha
      exact ⟨Finset.mem_univ _, ⟨hb, h0⟩, ha, hcu i⟩
  rw [hbij]
  by_cases htlt : t < m
  · -- the missing rank is not the top one: two fillings, and `d` is not a boundary flag
    have hycard : (supp (d ⟨t, htlt⟩)).card = t + 2 := by
      have hh := hhigh ⟨t, htlt⟩ (by show t ≤ t; omega)
      omega
    have habove : ∀ z : Fin (m + 1) → SignType,
        ((∀ j : Fin m, t ≤ (j : ℕ) → Nested z (d j) ∧ z ≠ d j) ↔
          (Nested z (d ⟨t, htlt⟩) ∧ z ≠ d ⟨t, htlt⟩)) := by
      intro z
      constructor
      · intro h; exact h ⟨t, htlt⟩ (by show t ≤ t; omega)
      · rintro ⟨h1, h2⟩ j hj
        have hn : Nested (d ⟨t, htlt⟩) (d j) := hnest ⟨t, htlt⟩ j (by show t ≤ (j : ℕ); omega)
        refine ⟨nested_trans h1 hn, ?_⟩
        have hlt1 : (supp z).card < (supp (d ⟨t, htlt⟩)).card := card_supp_lt_of_nested h1 h2
        have hle : (supp (d ⟨t, htlt⟩)).card ≤ (supp (d j)).card :=
          Finset.card_le_card (supp_subset_of_nested hn)
        intro hcc
        rw [hcc] at hlt1
        omega
    have hxy : Nested x (d ⟨t, htlt⟩) := by
      have hz : ((∀ j : Fin m, (j : ℕ) < t → Nested (d j) (d ⟨t, htlt⟩) ∧ d j ≠ d ⟨t, htlt⟩)
          ∧ (d ⟨t, htlt⟩) ≠ 0) := by
        refine ⟨fun j hj => ⟨hnest j ⟨t, htlt⟩ (by show (j : ℕ) ≤ t; omega), ?_⟩, hd.1 _⟩
        intro hcc
        have hh := hlow j hj
        rw [hcc, hycard] at hh
        omega
      exact ((hbelow _).1 hz).1
    have hsetEq : (Finset.univ.filter fun z : Fin (m + 1) → SignType =>
          ((∀ j : Fin m, (j : ℕ) < t → Nested (d j) z ∧ d j ≠ z) ∧ z ≠ 0) ∧
          (∀ j : Fin m, t ≤ (j : ℕ) → Nested z (d j) ∧ z ≠ d j) ∧ Upper z)
        = Finset.univ.filter fun z : Fin (m + 1) → SignType =>
            Nested x z ∧ Nested z (d ⟨t, htlt⟩) ∧ z ≠ x ∧ z ≠ d ⟨t, htlt⟩ := by
      refine Finset.filter_congr fun z _ => ?_
      rw [hbelow z, habove z]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩
        exact ⟨h1, h3, h2, h4⟩
      · rintro ⟨h1, h3, h2, h4⟩
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, upper_of_nested h3 (hdU _)⟩
    have hnotb : ¬ ∀ j : Fin m, d j (Fin.last m) = 0 := by
      intro hbd
      have hjm : m - 1 < m := by omega
      have hh := hhigh ⟨m - 1, hjm⟩ (by show t ≤ m - 1; omega)
      have hv : ((⟨m - 1, hjm⟩ : Fin m) : ℕ) = m - 1 := rfl
      rw [hv] at hh
      have hfull : supp (d ⟨m - 1, hjm⟩) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Fintype.card_fin]
        omega
      have hne : d ⟨m - 1, hjm⟩ (Fin.last m) ≠ 0 :=
        mem_supp.1 (by rw [hfull]; exact Finset.mem_univ _)
      exact hne (hbd _)
    rw [hsetEq, card_strictly_between hxy (by rw [hycard, hxcard]), ite_eq_right hnotb]
  · -- the missing rank is the top one
    have habove : ∀ z : Fin (m + 1) → SignType,
        (∀ j : Fin m, t ≤ (j : ℕ) → Nested z (d j) ∧ z ≠ d j) := by
      intro z j hj
      exact absurd hj (by have := j.isLt; omega)
    have hsetEq : (Finset.univ.filter fun z : Fin (m + 1) → SignType =>
          ((∀ j : Fin m, (j : ℕ) < t → Nested (d j) z ∧ d j ≠ z) ∧ z ≠ 0) ∧
          (∀ j : Fin m, t ≤ (j : ℕ) → Nested z (d j) ∧ z ≠ d j) ∧ Upper z)
        = Finset.univ.filter fun z : Fin (m + 1) → SignType =>
            Nested x z ∧ z ≠ x ∧ Upper z := by
      refine Finset.filter_congr fun z _ => ?_
      rw [hbelow z]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, habove z, h3⟩
    have hcompl : ((supp x)ᶜ).card = 1 := by
      rw [Finset.card_compl, hxcard, Fintype.card_fin]
      omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hcompl
    have hxq : supp x = ({q} : Finset (Fin (m + 1)))ᶜ := by
      rw [← hq, compl_compl]
    have hall : (∀ j : Fin m, (j : ℕ) < t → d j (Fin.last m) = 0)
        ↔ (∀ j : Fin m, d j (Fin.last m) = 0) := by
      constructor
      · intro h j; exact h j (by have := j.isLt; omega)
      · intro h j _; exact h j
    have hiff : (q = Fin.last m) ↔ (∀ j : Fin m, d j (Fin.last m) = 0) := by
      rw [← hall, ← hxlast]
      constructor
      · intro hqe
        have hnm : Fin.last m ∉ supp x := by rw [hxq]; simp [hqe]
        exact not_not.1 fun hcc => hnm (mem_supp.2 hcc)
      · intro hx0
        have hmem : Fin.last m ∈ (supp x)ᶜ := by
          rw [Finset.mem_compl]
          intro hcc
          exact (mem_supp.1 hcc) hx0
        rw [hq, Finset.mem_singleton] at hmem
        exact hmem.symm
    rw [hsetEq, card_top_fillings hxq hxU]
    by_cases hb : ∀ j : Fin m, d j (Fin.last m) = 0
    · rw [ite_eq_left (hiff.2 hb), ite_eq_left hb]
    · rw [ite_eq_right (fun hcc => hb (hiff.1 hcc)), ite_eq_right hb]

/-! #### The room count -/

theorem card_compl_singleton {m : ℕ} (i : Fin (m + 1)) :
    (({i}ᶜ : Finset (Fin (m + 1)))).card = m := by
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  omega

/-- Deleting the `i`-th vertex of a full flag deletes the `i`-th label. -/
theorem labels_succAbove {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (c : Fin (m + 1) → (Fin (m + 1) → SignType)) (i : Fin (m + 1)) :
    labels lam (c ∘ Fin.succAbove i) = Finset.image (fun j => lam (c j)) ({i}ᶜ) := by
  rw [labels, ← Fin.image_succAbove_univ i, Finset.image_image]
  rfl

theorem nested_refl {n : ℕ} (x : Fin n → SignType) : Nested x x := fun _ _ => rfl

/-- **No two labels along a flag share an absolute value**, since any two members of a flag are
nested and so cannot carry complementary labels. -/
theorem labels_abs_inj {k m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (hncp : ∀ x y : Fin (m + 1) → SignType, x ≠ 0 → y ≠ 0 → Nested x y → lam x ≠ - lam y)
    {c : Fin k → (Fin (m + 1) → SignType)} (hc : IsFlag c) (i j : Fin k)
    (h : |lam (c i)| = |lam (c j)|) : lam (c i) = lam (c j) := by
  rcases abs_eq_abs.1 h with h' | h'
  · exact h'
  · exfalso
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hncp (c i) (c j) (hc.1 i) (hc.1 j) (hc.2 i j hlt).1 h'
    · subst heq
      exact hncp (c i) (c i) (hc.1 i) (hc.1 i) (nested_refl _) h'
    · exact hncp (c j) (c i) (hc.1 j) (hc.1 i) (hc.2 j i hgt).1 (by omega)

/-- `f` restricted to the complement of `i` has full image exactly when it is injective there. -/
theorem injOn_compl_iff {m : ℕ} (f : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (Finset.image f ({i}ᶜ)).card = m ↔
      ∀ a b : Fin (m + 1), a ≠ i → b ≠ i → f a = f b → a = b := by
  have h : (Finset.image f ({i}ᶜ)).card = m
      ↔ (Finset.image f ({i}ᶜ)).card = (({i}ᶜ : Finset (Fin (m + 1)))).card := by
    rw [card_compl_singleton]
  rw [h, Finset.card_image_iff]
  constructor
  · intro hh a b ha hb hab
    exact hh (by simp [ha]) (by simp [hb]) hab
  · intro hh a ha b hb hab
    simp only [Finset.coe_compl, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_singleton_iff] at ha hb
    exact hh a b ha hb hab

/-- **If `f` is not injective then the indices whose deletion makes it injective come in a
pair.**  There is a unique colliding pair `{j, k}`, and deleting either member of it removes the
one collision; deleting anything else leaves the collision in place. -/
theorem even_card_good {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hle : (Finset.image f Finset.univ).card ≤ m) :
    Even (Finset.univ.filter fun i : Fin (m + 1) => (Finset.image f ({i}ᶜ)).card = m).card := by
  classical
  set S := Finset.univ.filter fun i : Fin (m + 1) => (Finset.image f ({i}ᶜ)).card = m with hS
  have hninj : ∃ j k : Fin (m + 1), j ≠ k ∧ f j = f k := by
    by_contra hc
    push Not at hc
    have hcard : (Finset.image f Finset.univ).card = m + 1 := by
      rw [Finset.card_image_iff.2 ?_, Finset.card_univ, Fintype.card_fin]
      intro a _ b _ hab
      by_contra hne
      exact (hc a b hne) hab
    omega
  obtain ⟨j, k, hjk, hfjk⟩ := hninj
  have hsub : S ⊆ {j, k} := by
    intro i hi
    rw [hS, Finset.mem_filter, injOn_compl_iff] at hi
    by_contra hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    push Not at hc
    exact hjk (hi.2 j k (fun h => hc.1 h.symm) (fun h => hc.2 h.symm) hfjk)
  have hswap : ∀ p q : Fin (m + 1), p ≠ q → f p = f q →
      (∀ a b : Fin (m + 1), a ≠ p → b ≠ p → f a = f b → a = b) →
      (∀ a b : Fin (m + 1), a ≠ q → b ≠ q → f a = f b → a = b) := by
    intro p q hpq hfpq hinj a b ha hb hab
    by_cases hap : a = p
    · by_cases hbp : b = p
      · rw [hap, hbp]
      · exfalso
        have hq : f q = f b := by rw [← hfpq, ← hap, hab]
        exact hb (hinj q b (fun h => hpq h.symm) hbp hq).symm
    · by_cases hbp : b = p
      · exfalso
        have hq : f a = f q := by rw [hab, hbp, hfpq]
        exact ha (hinj a q hap (fun h => hpq h.symm) hq)
      · exact hinj a b hap hbp hab
  have hjS : j ∈ S ↔ k ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, injOn_compl_iff]
    exact ⟨hswap j k hjk hfjk, hswap k j (fun h => hjk h.symm) hfjk.symm⟩
  rcases Finset.eq_empty_or_nonempty S with he | ⟨i, hi⟩
  · rw [he]; exact ⟨0, rfl⟩
  · have hSeq : S = {j, k} := by
      refine Finset.Subset.antisymm hsub ?_
      have hjk' : j ∈ S ∧ k ∈ S := by
        have hmem := hsub hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨hi, hjS.1 hi⟩
        · exact ⟨hjS.2 hi, hi⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hjk'.1
      · exact hjk'.2
    rw [hSeq, Finset.card_pair hjk]
    exact ⟨1, rfl⟩

/-- **A room has an odd number of doors exactly when it is alternating.**  Deleting a vertex of a
full flag either removes its label from the label set (when that label occurs once) or leaves the
set unchanged (when it occurs twice); `odd_card_erase_alternating` then decides the parity. -/
theorem odd_card_doors_iff {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (hne : ∀ x : Fin (m + 1) → SignType, x ≠ 0 → lam x ≠ 0)
    (hncp : ∀ x y : Fin (m + 1) → SignType, x ≠ 0 → y ≠ 0 → Nested x y → lam x ≠ - lam y)
    {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c) :
    Odd (Finset.univ.filter fun i : Fin (m + 1) => IsDoor lam (c ∘ Fin.succAbove i)).card ↔
      ((labels lam c).card = m + 1 ∧
        (Alternating (labels lam c) true ∨ Alternating (labels lam c) false)) := by
  classical
  set f : Fin (m + 1) → ℤ := fun i => lam (c i) with hf
  set L := labels lam c with hLd
  have hLdef : L = Finset.image f Finset.univ := rfl
  have hdoor : ∀ i : Fin (m + 1), IsDoor lam (c ∘ Fin.succAbove i) ↔
      (Alternating (Finset.image f ({i}ᶜ)) true ∧ (Finset.image f ({i}ᶜ)).card = m) := by
    intro i; rw [IsDoor, labels_succAbove]
  have hL0 : ∀ a ∈ L, a ≠ 0 := by
    intro a ha
    rw [hLd, mem_labels] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hne _ (hc.1 i)
  have hLabs : ∀ a ∈ L, ∀ b ∈ L, |a| = |b| → a = b := by
    intro a ha b hb hab
    rw [hLd, mem_labels] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact labels_abs_inj lam hncp hc i j hab
  by_cases hcard : L.card = m + 1
  · -- all `m + 1` labels distinct: the deletions realise exactly the sets `L.erase a`
    have hinj : Function.Injective f := by
      have hio := Finset.injOn_of_card_image_eq (s := (Finset.univ : Finset (Fin (m + 1))))
        (f := f) (by rw [← hLdef, hcard, Finset.card_univ, Fintype.card_fin])
      intro a b hab
      exact hio (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
    have himg : ∀ i : Fin (m + 1), Finset.image f ({i}ᶜ) = L.erase (f i) := by
      intro i
      rw [Finset.compl_singleton, Finset.image_erase hinj, ← hLdef]
    have hcardi : ∀ i : Fin (m + 1), (Finset.image f ({i}ᶜ)).card = m := by
      intro i
      rw [himg i, Finset.card_erase_of_mem (by rw [hLd, mem_labels]; exact ⟨i, rfl⟩), hcard]
      omega
    have hset : (Finset.univ.filter fun i : Fin (m + 1) => IsDoor lam (c ∘ Fin.succAbove i)).card
        = (L.filter fun a => Alternating (L.erase a) true).card := by
      refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter, hdoor, himg] at hi
        exact Finset.mem_filter.2 ⟨by rw [hLd, mem_labels]; exact ⟨i, rfl⟩, hi.2.1⟩
      · intro i _ j _ hij
        exact hinj hij
      · intro a ha
        rw [Finset.mem_filter, hLd, mem_labels] at ha
        obtain ⟨⟨i, rfl⟩, hai⟩ := ha
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hdoor i).2 ⟨by rw [himg i]; exact hai, hcardi i⟩⟩, rfl⟩
    rw [hset, odd_card_erase_alternating (Finset.card_pos.1 (by omega)) hL0 hLabs]
    exact ⟨fun h => ⟨hcard, h⟩, fun h => h.2⟩
  · -- some label repeats: the doors come in pairs
    have hle : L.card ≤ m := by
      have hlab := card_labels_le lam c
      rw [← hLd] at hlab
      omega
    have hle' : (Finset.image f Finset.univ).card ≤ m := by rw [← hLdef]; exact hle
    have himg : ∀ i : Fin (m + 1), (Finset.image f ({i}ᶜ)).card = m →
        Finset.image f ({i}ᶜ) = L := by
      intro i hi
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hi]; exact hle)
      intro a ha
      obtain ⟨jj, -, rfl⟩ := Finset.mem_image.1 ha
      rw [hLd, mem_labels]
      exact ⟨jj, rfl⟩
    have hEven : Even (Finset.univ.filter fun i : Fin (m + 1) =>
        IsDoor lam (c ∘ Fin.succAbove i)).card := by
      by_cases halt : Alternating L true
      · have hEq : (Finset.univ.filter fun i : Fin (m + 1) => IsDoor lam (c ∘ Fin.succAbove i))
            = Finset.univ.filter fun i : Fin (m + 1) => (Finset.image f ({i}ᶜ)).card = m := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdoor]
          exact ⟨fun h => h.2, fun h => ⟨by rw [himg i h]; exact halt, h⟩⟩
        rw [hEq]
        exact even_card_good f hle'
      · have hEq : (Finset.univ.filter fun i : Fin (m + 1) => IsDoor lam (c ∘ Fin.succAbove i))
            = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdoor, Finset.notMem_empty,
            iff_false, not_and]
          intro ha hcm
          exact absurd (by rw [← himg i hcm]; exact ha) halt
        rw [hEq]
        exact ⟨0, rfl⟩
    constructor
    · intro h; exact absurd h (Nat.not_odd_iff_even.2 hEven)
    · intro h; exact absurd h.1 hcard

/-- Casting a natural number to `ZMod 2` reads off its parity. -/
theorem cast_zmod_two (k : ℕ) : (k : ZMod 2) = if Odd k then 1 else 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
  · rw [hj, ite_eq_right (by rw [Nat.odd_iff]; omega)]; push_cast; rw [h2]; ring
  · rw [hj, ite_eq_left (by rw [Nat.odd_iff]; omega)]; push_cast; rw [h2]; ring

/-- The fibre of `doorPairs` over a room is its set of doors. -/
theorem card_fiber_eq_doors {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (c : Fin (m + 1) → (Fin (m + 1) → SignType)) (hc : c ∈ rooms m) :
    ((doorPairs lam).filter fun p => p.1 = c).card
      = (Finset.univ.filter fun i : Fin (m + 1) => IsDoor lam (c ∘ Fin.succAbove i)).card := by
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, mem_doorPairs] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp.2 ▸ (hp.1.2 : _)⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨(c, i), ?_, rfl⟩
    rw [Finset.mem_filter, mem_doorPairs]
    exact ⟨⟨mem_rooms.1 hc, hi.2⟩, rfl⟩

theorem rooms_filter_special {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    (rooms m).filter
        (fun c => (labels lam c).card = m + 1 ∧
          (Alternating (labels lam c) true ∨ Alternating (labels lam c) false))
      = specialUpper lam := by
  ext c
  rw [Finset.mem_filter, mem_rooms, mem_specialUpper]

/-- The incidence count, read off the rooms. -/
theorem card_doorPairs_eq_specialUpper {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (hne : ∀ x : Fin (m + 1) → SignType, x ≠ 0 → lam x ≠ 0)
    (hncp : ∀ x y : Fin (m + 1) → SignType, x ≠ 0 → y ≠ 0 → Nested x y → lam x ≠ - lam y) :
    ((doorPairs lam).card : ZMod 2) = ((specialUpper lam).card : ZMod 2) := by
  classical
  have hmaps : Set.MapsTo
      (fun p : (Fin (m + 1) → (Fin (m + 1) → SignType)) × Fin (m + 1) => p.1)
      ↑(doorPairs lam) ↑(rooms m) := by
    intro p hp
    simp only [Finset.mem_coe, mem_doorPairs] at hp
    simp only [Finset.mem_coe, mem_rooms]
    exact hp.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hterm : ∀ c ∈ rooms m,
      (((doorPairs lam).filter fun p => p.1 = c).card : ZMod 2)
        = if ((labels lam c).card = m + 1 ∧
            (Alternating (labels lam c) true ∨ Alternating (labels lam c) false))
          then (1 : ZMod 2) else 0 := by
    intro c hc
    rw [card_fiber_eq_doors lam c hc, cast_zmod_two]
    simp only [odd_card_doors_iff lam hne hncp (mem_rooms.1 hc).1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, rooms_filter_special]

/-- The boundary doors are the doors all of whose members have last coordinate `0`. -/
theorem doorFlags_filter_bdry {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    (doorFlags lam).filter (fun d => ∀ j, d j (Fin.last m) = 0) = bdryDoorFlags lam := by
  ext d
  rw [Finset.mem_filter, mem_doorFlags, mem_bdryDoorFlags]
  constructor
  · rintro ⟨⟨⟨hflag, -⟩, hdoor⟩, hb⟩
    exact ⟨⟨hflag, hb⟩, hdoor⟩
  · rintro ⟨⟨hflag, hb⟩, hdoor⟩
    refine ⟨⟨⟨hflag, fun j => ?_⟩, hdoor⟩, hb⟩
    rw [Upper, hb j]
    decide

/-- The fibre of `doorPairs` over a door is the set of rooms containing it. -/
theorem card_fiber_eq_extensions {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    {d : Fin m → (Fin (m + 1) → SignType)} (hd : d ∈ doorFlags lam) :
    ((doorPairs lam).filter fun p => p.1 ∘ Fin.succAbove p.2 = d).card
      = (extensions d).card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, mem_doorPairs] at hp
    rw [mem_extensions]
    exact ⟨hp.1.1, ⟨p.2, hp.2⟩⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter, mem_doorPairs] at hp hq
    have hinj : Function.Injective p.1 := hp.1.1.1.injective
    refine Prod.ext hpq ?_
    have h1 : p.1 ∘ Fin.succAbove p.2 = p.1 ∘ Fin.succAbove q.2 := by
      rw [hp.2, ← hq.2, hpq]
    exact Fin.succAbove_left_injective (funext fun j => hinj (congrFun h1 j))
  · intro c hc
    rw [mem_extensions] at hc
    obtain ⟨hflag, i, hi⟩ := hc
    refine ⟨(c, i), ?_, rfl⟩
    rw [Finset.mem_filter, mem_doorPairs]
    exact ⟨⟨hflag, by rw [hi]; exact (mem_doorFlags.1 hd).2⟩, hi⟩

/-- The incidence count, read off the doors. -/
theorem card_doorPairs_eq_bdryDoorFlags {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    ((doorPairs lam).card : ZMod 2) = ((bdryDoorFlags lam).card : ZMod 2) := by
  classical
  have hmaps : Set.MapsTo (fun p : (Fin (m + 1) → (Fin (m + 1) → SignType)) × Fin (m + 1) =>
      p.1 ∘ Fin.succAbove p.2) ↑(doorPairs lam) ↑(doorFlags lam) := by
    intro p hp
    simp only [Finset.mem_coe, mem_doorPairs] at hp
    simp only [Finset.mem_coe, mem_doorFlags]
    exact ⟨⟨hp.1.1.comp (Fin.strictMono_succAbove p.2), fun j => hp.1.2 _⟩, hp.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hterm : ∀ d ∈ doorFlags lam,
      (((doorPairs lam).filter fun p => p.1 ∘ Fin.succAbove p.2 = d).card : ZMod 2)
        = if (∀ j, d j (Fin.last m) = 0) then (1 : ZMod 2) else 0 := by
    intro d hd
    rw [card_fiber_eq_extensions lam hd,
      card_extensions d (mem_doorFlags.1 hd).1.1 (mem_doorFlags.1 hd).1.2]
    split_ifs <;> decide
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, doorFlags_filter_bdry]

/-! ### Transporting the two ends of the count -/

/-- Whether a full flag lies in the upper hemisphere is decided by its top vertex. -/
theorem upper_iff_last {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c) :
    (∀ i, Upper (c i)) ↔ c (Fin.last m) (Fin.last m) = 1 := by
  constructor
  · intro h
    have h1 := h (Fin.last m)
    have h2 := last_ne_zero hc (Fin.last m)
    rcases SignType.eq_zero_or_one_or_neg_one (c (Fin.last m) (Fin.last m)) with h3 | h3 | h3
    · exact absurd h3 h2
    · exact h3
    · exact absurd h3 h1
  · intro h i
    rcases coord_eq_top hc i (Fin.last m) with h' | h'
    · rw [Upper, h']; decide
    · rw [Upper, h', h]; decide

/-- **Negation exchanges the hemispheres.**  Along a full flag every nonzero last coordinate
equals the last coordinate of the top element, which is nonzero because the top element has full
support; so exactly one of `c` and `-c` lies in the upper hemisphere. -/
theorem upper_neg_iff {m : ℕ} {c : Fin (m + 1) → (Fin (m + 1) → SignType)} (hc : IsFlag c) :
    (∀ i, Upper ((fun j => -(c j)) i)) ↔ ¬ (∀ i, Upper (c i)) := by
  rw [upper_iff_last hc.neg, upper_iff_last hc]
  have h0 := last_ne_zero hc (Fin.last m)
  simp only [Pi.neg_apply]
  rcases SignType.eq_zero_or_one_or_neg_one (c (Fin.last m) (Fin.last m)) with h | h | h
  · exact absurd h h0
  · rw [h]; simp
  · rw [h]; simp

theorem labels_neg_card {k m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (hanti : ∀ x : Fin (m + 1) → SignType, lam (-x) = - lam x)
    (c : Fin k → (Fin (m + 1) → SignType)) :
    (labels lam (fun i => -(c i))).card = (labels lam c).card := by
  rw [labels_neg lam hanti c, Finset.card_image_of_injective _ neg_injective]

theorem alternating_labels_neg {k m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (hanti : ∀ x : Fin (m + 1) → SignType, lam (-x) = - lam x)
    (c : Fin k → (Fin (m + 1) → SignType)) (ε : Bool) :
    Alternating (labels lam (fun i => -(c i))) ε ↔ Alternating (labels lam c) (!ε) := by
  rw [labels_neg lam hanti c, alternating_neg]

/-- **The alternating rooms are the positively alternating full flags.**  Negation is a bijection
between the two hemispheres, and it exchanges the two start signs. -/
theorem card_specialUpper {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (hanti : ∀ x : Fin (m + 1) → SignType, lam (-x) = - lam x) :
    (specialUpper lam).card = (paFlags lam).card := by
  classical
  refine Finset.card_bij'
    (fun c _ => if Alternating (labels lam c) true then c else fun i => -(c i))
    (fun b _ => if (∀ i, Upper (b i)) then b else fun i => -(b i)) ?_ ?_ ?_ ?_
  · -- `Φ` lands in `paFlags`
    intro c hc
    simp only [specialUpper, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨⟨hflag, hup⟩, hcard, halt⟩ := hc
    by_cases h : Alternating (labels lam c) true
    · rw [ite_eq_left h, mem_paFlags]
      exact ⟨hflag, h, hcard⟩
    · rw [ite_eq_right h, mem_paFlags]
      refine ⟨hflag.neg, ?_, ?_⟩
      · rw [alternating_labels_neg lam hanti c true]
        exact halt.resolve_left h
      · rw [labels_neg_card lam hanti c]; exact hcard
  · -- `Ψ` lands in `specialUpper`
    intro b hb
    rw [mem_paFlags] at hb
    obtain ⟨hflag, halt, hcard⟩ := hb
    by_cases h : ∀ i, Upper (b i)
    · rw [ite_eq_left h]
      simp only [specialUpper, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hflag, h⟩, hcard, Or.inl halt⟩
    · rw [ite_eq_right h]
      simp only [specialUpper, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hflag.neg, (upper_neg_iff hflag).2 h⟩, ?_, ?_⟩
      · rw [labels_neg_card lam hanti b]; exact hcard
      · exact Or.inr ((alternating_labels_neg lam hanti b false).2 (by simpa using halt))
  · -- `Ψ ∘ Φ = id`
    intro c hc
    simp only [specialUpper, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨⟨hflag, hup⟩, hcard, halt⟩ := hc
    by_cases h : Alternating (labels lam c) true
    · rw [ite_eq_left h, ite_eq_left hup]
    · rw [ite_eq_right h, ite_eq_right ((upper_neg_iff hflag).1.mt (fun hh => hh hup)), neg_neg_flag]
  · -- `Φ ∘ Ψ = id`
    intro b hb
    rw [mem_paFlags] at hb
    obtain ⟨hflag, halt, hcard⟩ := hb
    have hLne : (labels lam b).Nonempty := Finset.card_pos.1 (by omega)
    by_cases h : ∀ i, Upper (b i)
    · rw [ite_eq_left h, ite_eq_left halt]
    · rw [ite_eq_right h, ite_eq_right ?_, neg_neg_flag]
      rw [alternating_labels_neg lam hanti b true]
      exact Alternating.not_both hLne halt

/-! ### Restricting to the equator -/

theorem snoc_ne_zero {m : ℕ} {x : Fin m → SignType} (hx : x ≠ 0) :
    (Fin.snoc x 0 : Fin (m + 1) → SignType) ≠ 0 := by
  intro h0
  refine hx (funext fun i => ?_)
  have := congrFun h0 i.castSucc
  rwa [Fin.snoc_castSucc] at this

theorem snoc_neg {m : ℕ} (x : Fin m → SignType) :
    (Fin.snoc (-x) 0 : Fin (m + 1) → SignType) = -(Fin.snoc x 0) := by
  refine funext fun i => Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last, Pi.neg_apply]
    decide
  · simp only [Fin.snoc_castSucc, Pi.neg_apply]

theorem nested_snoc {m : ℕ} {x y : Fin m → SignType} (h : Nested x y) :
    Nested (Fin.snoc x 0 : Fin (m + 1) → SignType) (Fin.snoc y 0) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro hi
    rw [Fin.snoc_last] at hi
    exact absurd rfl hi
  · intro hi
    rw [Fin.snoc_castSucc] at hi ⊢
    rw [Fin.snoc_castSucc]
    exact h j hi

theorem snoc_init_of_last_zero {m : ℕ} {x : Fin (m + 1) → SignType} (h : x (Fin.last m) = 0) :
    (Fin.snoc (Fin.init x) 0 : Fin (m + 1) → SignType) = x := by
  have hx := Fin.snoc_init_self x
  rw [h] at hx
  exact hx

theorem snoc_zero_zero {m : ℕ} :
    (Fin.snoc (0 : Fin m → SignType) 0 : Fin (m + 1) → SignType) = 0 := by
  refine funext fun i => Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

theorem init_ne_zero {m : ℕ} {x : Fin (m + 1) → SignType} (hx : x ≠ 0)
    (h : x (Fin.last m) = 0) : Fin.init x ≠ 0 := by
  intro h0
  exact hx (by rw [← snoc_init_of_last_zero h, h0, snoc_zero_zero])

theorem nested_init {m : ℕ} {x y : Fin (m + 1) → SignType} (h : Nested x y) :
    Nested (Fin.init x) (Fin.init y) := fun i hi => h i.castSucc hi

theorem init_inj_of_last_zero {m : ℕ} {x y : Fin (m + 1) → SignType}
    (hx : x (Fin.last m) = 0) (hy : y (Fin.last m) = 0) (h : Fin.init x = Fin.init y) : x = y := by
  rw [← snoc_init_of_last_zero hx, ← snoc_init_of_last_zero hy, h]

theorem labels_snoc {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ)
    (b : Fin m → (Fin m → SignType)) :
    labels (fun x : Fin m → SignType => lam (Fin.snoc x 0)) b
      = labels lam (fun j => Fin.snoc (b j) 0) := rfl

/-- **The boundary doors are the positively alternating full flags one dimension down.**  A
boundary door has all last coordinates `0`, so it is `Fin.snoc · 0` of a full flag of `Σ_m`, with
the same labels. -/
theorem card_bdryDoorFlags {m : ℕ} (lam : (Fin (m + 1) → SignType) → ℤ) :
    (bdryDoorFlags lam).card
      = (paFlags fun x : Fin m → SignType => lam (Fin.snoc x 0)).card := by
  classical
  refine Finset.card_bij' (fun d _ => fun j => Fin.init (d j))
    (fun b _ => fun j => Fin.snoc (b j) 0) ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_bdryDoorFlags] at hd
    obtain ⟨⟨hflag, hlast⟩, halt, hcard⟩ := hd
    have hlab : labels (fun x : Fin m → SignType => lam (Fin.snoc x 0))
        (fun j => Fin.init (d j)) = labels lam d := by
      rw [labels_snoc]
      congr 1
      exact funext fun j => snoc_init_of_last_zero (hlast j)
    rw [mem_paFlags, hlab]
    refine ⟨⟨fun i => init_ne_zero (hflag.1 i) (hlast i), fun i j hij =>
      ⟨nested_init (hflag.2 i j hij).1, fun he =>
        (hflag.2 i j hij).2 (init_inj_of_last_zero (hlast i) (hlast j) he)⟩⟩, halt, hcard⟩
  · intro b hb
    rw [mem_paFlags] at hb
    obtain ⟨hflag, halt, hcard⟩ := hb
    have hlab : labels lam (fun j => Fin.snoc (b j) 0)
        = labels (fun x : Fin m → SignType => lam (Fin.snoc x 0)) b := (labels_snoc lam b).symm
    rw [mem_bdryDoorFlags, IsDoor, hlab]
    refine ⟨⟨⟨fun i => snoc_ne_zero (hflag.1 i), fun i j hij =>
      ⟨nested_snoc (hflag.2 i j hij).1, fun he => (hflag.2 i j hij).2 ?_⟩⟩,
      fun j => Fin.snoc_last ..⟩, halt, hcard⟩
    have hi := congrArg Fin.init he
    rwa [Fin.init_snoc, Fin.init_snoc] at hi
  · intro d hd
    rw [mem_bdryDoorFlags] at hd
    exact funext fun j => snoc_init_of_last_zero (hd.1.2 j)
  · intro b _
    funext j
    simp

/-- `Odd` transfers along equality of `ZMod 2` casts. -/
theorem odd_iff_odd_of_cast {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) : Odd a ↔ Odd b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-! ### Ky Fan's lemma -/

/-- **Ky Fan's combinatorial lemma for the octahedron.**  An antipodal labelling of the nonzero
sign vectors of length `n` by nonzero integers with no complementary nested pair has an *odd*
number of positively alternating full flags.

At `n = 0` this is the empty flag, which is vacuously positively alternating: the count is `1`.
The induction step is the path-following count of `card_doorPairs_eq_specialUpper` against
`card_doorPairs_eq_bdryDoorFlags`. -/
theorem odd_card_paFlags : ∀ (n : ℕ) (lam : (Fin n → SignType) → ℤ),
    (∀ x : Fin n → SignType, x ≠ 0 → lam x ≠ 0) →
    (∀ x : Fin n → SignType, lam (-x) = - lam x) →
    (∀ x y : Fin n → SignType, x ≠ 0 → y ≠ 0 → Nested x y → lam x ≠ - lam y) →
    Odd (paFlags lam).card := by
  intro n
  induction n with
  | zero =>
    intro lam _ _ _
    have : paFlags lam = {fun i => i.elim0} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun c _ => funext fun i => i.elim0⟩
      rw [mem_paFlags]
      refine ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩
      · refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;>
          · simp [labels] at ha
      · simp [labels]
    rw [this, Finset.card_singleton]
    exact ⟨0, rfl⟩
  | succ m ih =>
    intro lam hne hanti hncp
    have hne' : ∀ x : Fin m → SignType, x ≠ 0 → lam (Fin.snoc x 0) ≠ 0 :=
      fun x hx => hne _ (snoc_ne_zero hx)
    have hanti' : ∀ x : Fin m → SignType,
        lam (Fin.snoc (-x) 0) = - lam (Fin.snoc x 0) := by
      intro x; rw [snoc_neg, hanti]
    have hncp' : ∀ x y : Fin m → SignType, x ≠ 0 → y ≠ 0 → Nested x y →
        lam (Fin.snoc x 0) ≠ - lam (Fin.snoc y 0) :=
      fun x y hx hy hxy =>
        hncp _ _ (snoc_ne_zero hx) (snoc_ne_zero hy) (nested_snoc hxy)
    refine (odd_iff_odd_of_cast ?_).2 (ih (fun x => lam (Fin.snoc x 0)) hne' hanti' hncp')
    rw [← card_specialUpper lam hanti, ← card_doorPairs_eq_specialUpper lam hne hncp,
      card_doorPairs_eq_bdryDoorFlags lam, card_bdryDoorFlags lam]

/-! ### The octahedral Tucker lemma -/

/-- **Tucker's lemma from Ky Fan's lemma.**  With labels of absolute value at most `n - 1` there
is no positively alternating full flag, since such a flag needs `n` distinct absolute values; so
the count cannot be odd, and the hypothesis of no complementary nested pair must fail. -/
theorem exists_complementary_nested {n : ℕ} (hn : 1 ≤ n) (lam : (Fin n → SignType) → ℤ)
    (hne : ∀ x : Fin n → SignType, x ≠ 0 → lam x ≠ 0)
    (hle : ∀ x : Fin n → SignType, x ≠ 0 → |lam x| ≤ (n : ℤ) - 1)
    (hanti : ∀ x : Fin n → SignType, lam (-x) = - lam x) :
    ∃ x y : Fin n → SignType, x ≠ 0 ∧ y ≠ 0 ∧ Nested x y ∧ lam x = - lam y := by
  by_contra hcon
  push Not at hcon
  have hncp : ∀ x y : Fin n → SignType, x ≠ 0 → y ≠ 0 → Nested x y → lam x ≠ - lam y :=
    fun x y hx hy hxy => hcon x y hx hy hxy
  have hodd := odd_card_paFlags n lam hne hanti hncp
  have hpos : 0 < (paFlags lam).card := by
    rw [Nat.odd_iff] at hodd
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
  rw [mem_paFlags] at hc
  obtain ⟨hflag, halt, hcard⟩ := hc
  -- the `n` labels have `n` distinct absolute values, all in `{1, …, n-1}`
  set L := labels lam c with hL
  have hsub : L.image Int.natAbs ⊆ Finset.Icc 1 (n - 1) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    rw [hL, mem_labels] at ha
    obtain ⟨i, rfl⟩ := ha
    have hx := hflag.ne_zero i
    have h1 : lam (c i) ≠ 0 := hne _ hx
    have h2 : |lam (c i)| ≤ (n : ℤ) - 1 := hle _ hx
    rw [Finset.mem_Icc]
    constructor
    · omega
    · have : (Int.natAbs (lam (c i)) : ℤ) = |lam (c i)| := (Int.abs_eq_natAbs _).symm
      omega
  have hinj : (L.image Int.natAbs).card = L.card :=
    Finset.card_image_of_injOn fun a ha b hb hab =>
      halt.abs_inj a ha b hb (by
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, hab])
  have := Finset.card_le_card hsub
  rw [hinj, hcard, Nat.card_Icc] at this
  omega

end Fan

end Hardness.DRS
