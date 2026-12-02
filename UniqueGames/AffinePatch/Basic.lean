import UniqueGames.LongCode.Basic

/-!
# Affine quotient patches

Affine quotient patches give a coordinate domain of polynomial size, an alternative to the
long-code coordinates.

The long-code coordinate set is exponential in the outer label count.  Here labels live in
`F_q^m = Fin m → ZMod q`, and a local patch (`QuotientPatch`) is a surjective affine map onto a
small space `F_q^r`.  The local coordinates are functions on the small quotient space, whose
cardinality is constant when `q` and `r` are fixed, and the number of patches is at most
`q ^ r * (q ^ m) ^ r` (`QuotientPatch.card_le_polynomial`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The affine outer label space `F_q^m`. -/
abbrev AffineLabelSpace (q m : ℕ) [NeZero q] :=
  Fin m → ZMod q

/-- The small quotient-label space `F_q^r`. -/
abbrev SmallLabelSpace (q r : ℕ) [NeZero q] :=
  Fin r → ZMod q

/-- A local query on a quotient patch: a function `F_q^r → ZMod q`. -/
abbrev SmallQuery (q r : ℕ) [NeZero q] :=
  SmallLabelSpace q r → ZMod q

/--
An affine map `F_q^m → F_q^r`, `x ↦ A x + b`, given by its coefficient matrix `lin` and its
translation vector `shift`.

Storing the coefficients makes the family of such maps a finite type with the explicit
cardinality `q ^ r * (q ^ m) ^ r` (`AffineMapData.card`).
-/
structure AffineMapData (q m r : ℕ) [NeZero q] where
  lin : Fin r → Fin m → ZMod q
  shift : SmallLabelSpace q r

namespace AffineMapData

/-- Affine map data is equivalent to the pair (coefficient matrix, translation vector). -/
def equivProd (q m r : ℕ) [NeZero q] :
    AffineMapData q m r ≃ ((Fin r → Fin m → ZMod q) × SmallLabelSpace q r) where
  toFun A := (A.lin, A.shift)
  invFun p := ⟨p.1, p.2⟩
  left_inv A := by
    cases A
    rfl
  right_inv p := by
    cases p
    rfl

instance instFintype (q m r : ℕ) [NeZero q] :
    Fintype (AffineMapData q m r) :=
  Fintype.ofEquiv _ (equivProd q m r).symm

/-- Evaluate an affine map. -/
def eval {q m r : ℕ} [NeZero q]
    (A : AffineMapData q m r) (x : AffineLabelSpace q m) : SmallLabelSpace q r :=
  fun j => (∑ i : Fin m, A.lin j i * x i) + A.shift j

/-- Composition of affine maps, computed on the coefficients (`comp_eval`). -/
def comp {q m r s : ℕ} [NeZero q]
    (A : AffineMapData q r s) (B : AffineMapData q m r) :
    AffineMapData q m s where
  lin j k := ∑ i : Fin r, A.lin j i * B.lin i k
  shift j := (∑ i : Fin r, A.lin j i * B.shift i) + A.shift j

@[simp]
theorem comp_eval {q m r s : ℕ} [NeZero q]
    (A : AffineMapData q r s) (B : AffineMapData q m r)
    (x : AffineLabelSpace q m) :
    (A.comp B).eval x = A.eval (B.eval x) := by
  ext j
  simp only [eval, comp]
  simp [Finset.sum_mul, Finset.mul_sum, mul_add, add_comm, add_left_comm, mul_assoc]
  rw [Finset.sum_add_distrib]
  rw [add_comm]
  rw [Finset.sum_comm]

/-- There are exactly `q ^ r * (q ^ m) ^ r` affine maps `F_q^m → F_q^r`. -/
theorem card (q m r : ℕ) [NeZero q] :
    Fintype.card (AffineMapData q m r) = q ^ r * (q ^ m) ^ r := by
  calc
    Fintype.card (AffineMapData q m r)
        = Fintype.card ((Fin r → Fin m → ZMod q) × SmallLabelSpace q r) := by
            exact Fintype.card_congr (equivProd q m r)
    _ = (q ^ m) ^ r * q ^ r := by
          simp [SmallLabelSpace, ZMod.card]
    _ = q ^ r * (q ^ m) ^ r := by
          rw [mul_comm]

/-- Exact cardinality of affine-map data, with the matrix exponent flattened. -/
theorem card_eq_pow_mul (q m r : ℕ) [NeZero q] :
    Fintype.card (AffineMapData q m r) = q ^ r * q ^ (m * r) := by
  rw [card, Nat.pow_mul]

end AffineMapData

/--
An affine automorphism of `F_q^m`, given as a pair of affine maps `toMap`, `invMap` that are
inverse to each other.

Quotient patches are pulled back along such automorphisms by `QuotientPatch.pullback`.
-/
structure AffineEquivData (q m : ℕ) [NeZero q] where
  toMap : AffineMapData q m m
  invMap : AffineMapData q m m
  left_inv : ∀ x : AffineLabelSpace q m, invMap.eval (toMap.eval x) = x
  right_inv : ∀ x : AffineLabelSpace q m, toMap.eval (invMap.eval x) = x

namespace AffineEquivData

/-- The underlying equivalence of label spaces. -/
def toEquiv {q m : ℕ} [NeZero q]
    (T : AffineEquivData q m) : AffineLabelSpace q m ≃ AffineLabelSpace q m where
  toFun := T.toMap.eval
  invFun := T.invMap.eval
  left_inv := T.left_inv
  right_inv := T.right_inv

/-- The inverse affine automorphism. -/
def symm {q m : ℕ} [NeZero q]
    (T : AffineEquivData q m) : AffineEquivData q m where
  toMap := T.invMap
  invMap := T.toMap
  left_inv := T.right_inv
  right_inv := T.left_inv

theorem invMap_surjective {q m : ℕ} [NeZero q]
    (T : AffineEquivData q m) :
    Function.Surjective T.invMap.eval := by
  intro x
  refine ⟨T.toMap.eval x, ?_⟩
  exact T.left_inv x

theorem toMap_surjective {q m : ℕ} [NeZero q]
    (T : AffineEquivData q m) :
    Function.Surjective T.toMap.eval := by
  intro x
  refine ⟨T.invMap.eval x, ?_⟩
  exact T.right_inv x

end AffineEquivData

/-- A quotient patch is a surjective affine map `F_q^m → F_q^r`. -/
structure QuotientPatch (q m r : ℕ) [NeZero q] where
  data : AffineMapData q m r
  surj : Function.Surjective data.eval

namespace QuotientPatch

/-- Evaluate the underlying affine quotient. -/
def eval {q m r : ℕ} [NeZero q]
    (P : QuotientPatch q m r) (x : AffineLabelSpace q m) : SmallLabelSpace q r :=
  P.data.eval x

/-- Evaluate a small query after embedding it through the quotient patch. -/
def evalQuery {q m r : ℕ} [NeZero q]
    (P : QuotientPatch q m r) (g : SmallQuery q r) :
    AffineLabelSpace q m → ZMod q :=
  fun x => g (P.eval x)

/-- Pull a quotient patch back along an affine automorphism. -/
def pullback {q m r : ℕ} [NeZero q]
    (P : QuotientPatch q m r) (T : AffineEquivData q m) :
    QuotientPatch q m r where
  data := P.data.comp T.invMap
  surj := by
    intro y
    rcases P.surj y with ⟨x, hx⟩
    refine ⟨T.toMap.eval x, ?_⟩
    rw [AffineMapData.comp_eval, T.left_inv x, hx]

@[simp]
theorem pullback_eval {q m r : ℕ} [NeZero q]
    (P : QuotientPatch q m r) (T : AffineEquivData q m)
    (x : AffineLabelSpace q m) :
    (P.pullback T).eval x = P.eval (T.invMap.eval x) := by
  unfold eval pullback
  exact AffineMapData.comp_eval P.data T.invMap x

/-- Quotient patches are a subtype of affine-map data. -/
def equivSubtype (q m r : ℕ) [NeZero q] :
    QuotientPatch q m r ≃ {A : AffineMapData q m r // Function.Surjective A.eval} where
  toFun P := ⟨P.data, P.surj⟩
  invFun A := ⟨A.1, A.2⟩
  left_inv P := by
    cases P
    rfl
  right_inv A := by
    cases A
    rfl

instance instFintype (q m r : ℕ) [NeZero q] :
    Fintype (QuotientPatch q m r) := by
  classical
  exact Fintype.ofEquiv _ (equivSubtype q m r).symm

theorem card_le_affineMapData (q m r : ℕ) [NeZero q] :
    Fintype.card (QuotientPatch q m r) ≤ Fintype.card (AffineMapData q m r) := by
  classical
  rw [Fintype.card_congr (equivSubtype q m r)]
  exact Fintype.card_subtype_le _

/-- Crude polynomial upper bound on quotient patches for fixed `q` and `r`. -/
theorem card_le_polynomial (q m r : ℕ) [NeZero q] :
    Fintype.card (QuotientPatch q m r) ≤ q ^ r * (q ^ m) ^ r := by
  calc
    Fintype.card (QuotientPatch q m r)
        ≤ Fintype.card (AffineMapData q m r) :=
          card_le_affineMapData q m r
    _ = q ^ r * (q ^ m) ^ r :=
          AffineMapData.card q m r

end QuotientPatch

/-- The coordinate type of a quotient patch: queries `F_q^r → ZMod q`. -/
abbrev QuotientPatchCoord (q r : ℕ) [NeZero q] :=
  SmallQuery q r

@[simp]
theorem smallLabelSpace_card (q r : ℕ) [NeZero q] :
    Fintype.card (SmallLabelSpace q r) = q ^ r := by
  simp [SmallLabelSpace, ZMod.card]

@[simp]
theorem quotientPatchCoord_card (q r : ℕ) [NeZero q] :
    Fintype.card (QuotientPatchCoord q r) = q ^ (q ^ r) := by
  simp [QuotientPatchCoord, SmallQuery, SmallLabelSpace, ZMod.card]

@[simp]
theorem quotientPatchLocalTable_card (q r : ℕ) [NeZero q] :
    Fintype.card (QuotientPatchCoord q r → ZMod q) = q ^ (q ^ (q ^ r)) := by
  rw [Fintype.card_fun, quotientPatchCoord_card, ZMod.card]

end

end
end UniqueGames
