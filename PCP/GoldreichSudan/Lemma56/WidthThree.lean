import PCP.GoldreichSudan.Basic

/-!
# Goldreich–Sudan Lemma 5.6: reduction to width-three linear constraints

The first step of Goldreich and Sudan's inner-verifier construction based on ALMSS
(Arora–Lund–Motwani–Sudan–Szegedy) converts a homogeneous linear system on `q = p * ell`
variables into width-three homogeneous constraints using at most `q^2` auxiliary variables.

For each matrix row `r`, the auxiliary value `y r j` is the inclusive prefix sum

```text
sum_{k <= j} L[r,k] * x k.
```

The prefix table is characterized by one width-two initial equation, width-three successor
equations, and one width-one final equation per row. The final prefix is the complete row dot
product, so all final prefixes vanish exactly when the original assignment satisfies `L`.

The construction uses exactly the paper's budget: the auxiliary index type is
`Fin q x Fin q`, of cardinality `q^2`. No Boolean circuit or Tseitin conversion is involved.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F]

/-- The last coordinate of a nonempty `Fin q`, without forcing `q` into syntactic successor
form. -/
def almssFinLast {q : ℕ} (hq : 0 < q) : Fin q :=
  Fin.cast (Nat.sub_add_cancel hq) (Fin.last (q - 1))

/-- The predecessor-side inclusion `Fin (q-1) -> Fin q` for nonempty `q`. -/
def almssFinCastSucc {q : ℕ} (hq : 0 < q) (j : Fin (q - 1)) : Fin q :=
  Fin.cast (Nat.sub_add_cancel hq) j.castSucc

/-- The successor-side inclusion `Fin (q-1) -> Fin q` for nonempty `q`. -/
def almssFinSucc {q : ℕ} (hq : 0 < q) (j : Fin (q - 1)) : Fin q :=
  Fin.cast (Nat.sub_add_cancel hq) j.succ

@[simp]
theorem almssFinLast_succ (n : ℕ) : almssFinLast (Nat.succ_pos n) = Fin.last n := by
  ext
  simp [almssFinLast]

@[simp]
theorem almssFinCastSucc_succ {n : ℕ} (j : Fin n) :
    almssFinCastSucc (Nat.succ_pos n) j = j.castSucc := by
  ext
  rfl

@[simp]
theorem almssFinSucc_succ {n : ℕ} (j : Fin n) :
    almssFinSucc (Nat.succ_pos n) j = j.succ := by
  ext
  rfl

/-- The `q^2` canonical auxiliary values of the proof of Lemma 5.6: `y r j` is the inclusive prefix
sum of row `r` through column `j`. We write `q = n+1`, since Lemma 5.6 uses this construction only
for the nonempty input vector `q = p*ell` with `p,ell >= 2`. -/
def almssWidthThreeAux {n : ℕ} (L : LinearConditions F (n + 1))
    (x : Fin (n + 1) → F) (r j : Fin (n + 1)) : F :=
  Fin.partialSum (fun k => L.matrix r k * x k) j.succ

/-- The same inclusive prefix table as `almssWidthThreeAux`, at an arbitrary positive arity `q`.
Lemma 5.6 uses `q = p * ell`, which is positive but not syntactically a successor; this definition
avoids a transport through `q - 1`. -/
def almssWidthThreeAuxPositive {q : ℕ} (L : LinearConditions F q)
    (x : Fin q → F) (r j : Fin q) : F :=
  Fin.partialSum (fun k => L.matrix r k * x k) j.succ

/-- The explicit width-three system of the proof of Lemma 5.6.

* `final` has width one: `y[r,q-1] = 0`;
* `initial` has width two: `y[r,0] = L[r,0] * x[0]`;
* `step` has width three: `y[r,j+1] = y[r,j] + L[r,j+1] * x[j+1]`.

Thus this is a conjunction of homogeneous linear equations in the `q + q^2` values `(x,y)`, with
no hidden satisfaction or compatibility hypothesis. -/
def AlmssWidthThreeSat {q : ℕ} (hq : 0 < q) (L : LinearConditions F q)
    (x : Fin q → F) (y : Fin q → Fin q → F) : Prop :=
  (∀ r, y r (almssFinLast hq) = 0) ∧
  (∀ r, y r ⟨0, hq⟩ = L.matrix r ⟨0, hq⟩ * x ⟨0, hq⟩) ∧
  (∀ (r : Fin q) (j : Fin (q - 1)),
      y r (almssFinSucc hq j) = y r (almssFinCastSucc hq j) +
      L.matrix r (almssFinSucc hq j) * x (almssFinSucc hq j))

@[simp]
theorem almssWidthThreeAuxPositive_zero {q : ℕ} (hq : 0 < q)
    (L : LinearConditions F q) (x : Fin q → F) (r : Fin q) :
    almssWidthThreeAuxPositive L x r ⟨0, hq⟩ =
      L.matrix r ⟨0, hq⟩ * x ⟨0, hq⟩ := by
  rw [almssWidthThreeAuxPositive, Fin.partialSum_succ]
  simp

/-- The positive-arity successor equation, with the predecessor and successor inclusions used by
`AlmssWidthThreeSat`. -/
theorem almssWidthThreeAuxPositive_succ {q : ℕ} (hq : 0 < q)
    (L : LinearConditions F q) (x : Fin q → F) (r : Fin q) (j : Fin (q - 1)) :
    almssWidthThreeAuxPositive L x r (almssFinSucc hq j) =
      almssWidthThreeAuxPositive L x r (almssFinCastSucc hq j) +
        L.matrix r (almssFinSucc hq j) * x (almssFinSucc hq j) := by
  unfold almssWidthThreeAuxPositive
  rw [Fin.partialSum_succ]
  have hidx :
      (almssFinSucc hq j).castSucc = (almssFinCastSucc hq j).succ := by
    ext
    rfl
  rw [hidx]

/-- The final positive-arity prefix is the complete matrix-row dot product. -/
theorem almssWidthThreeAuxPositive_last {q : ℕ} (hq : 0 < q)
    (L : LinearConditions F q) (x : Fin q → F) (r : Fin q) :
    almssWidthThreeAuxPositive L x r (almssFinLast hq) = L.matrix.mulVec x r := by
  unfold almssWidthThreeAuxPositive
  have hi : (almssFinLast hq : Fin q).succ = Fin.last q := by
    apply Fin.ext
    simp only [almssFinLast]
    exact Nat.sub_add_cancel hq
  rw [hi, Fin.partialSum, List.sum_take_ofFn]
  rw [Finset.filter_true_of_mem]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _
    simpa using j.isLt

/-- The positive-arity prefix table satisfies the width-three reduction whenever the input
assignment satisfies the original homogeneous system. -/
theorem almssWidthThreeAuxPositive_sat {q : ℕ} (hq : 0 < q)
    (L : LinearConditions F q) (x : Fin q → F) (hsat : L.Sat x) :
    AlmssWidthThreeSat hq L x (almssWidthThreeAuxPositive L x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [almssWidthThreeAuxPositive_last]
    simpa using congrFun hsat r
  · intro r
    exact almssWidthThreeAuxPositive_zero hq L x r
  · intro r j
    exact almssWidthThreeAuxPositive_succ hq L x r j

@[simp]
theorem almssWidthThreeAux_zero {n : ℕ} (L : LinearConditions F (n + 1))
    (x : Fin (n + 1) → F) (r : Fin (n + 1)) :
    almssWidthThreeAux L x r 0 = L.matrix r 0 * x 0 := by
  rw [almssWidthThreeAux, Fin.partialSum_succ]
  simp

/-- The canonical prefix table satisfies each width-three successor equation. -/
theorem almssWidthThreeAux_succ {n : ℕ} (L : LinearConditions F (n + 1))
    (x : Fin (n + 1) → F) (r : Fin (n + 1)) (j : Fin n) :
    almssWidthThreeAux L x r j.succ =
      almssWidthThreeAux L x r j.castSucc + L.matrix r j.succ * x j.succ := by
  rw [almssWidthThreeAux, almssWidthThreeAux, Fin.partialSum_succ]
  have hidx : j.succ.castSucc = j.castSucc.succ := by
    ext
    rfl
  rw [hidx]

/-- The last auxiliary in row `r` is the complete matrix-row dot product. -/
theorem almssWidthThreeAux_last {n : ℕ} (L : LinearConditions F (n + 1))
    (x : Fin (n + 1) → F) (r : Fin (n + 1)) :
    almssWidthThreeAux L x r (Fin.last n) = L.matrix.mulVec x r := by
  unfold almssWidthThreeAux
  have hi : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := by
    ext
    rfl
  rw [hi, Fin.partialSum, List.sum_take_ofFn]
  rw [Finset.filter_true_of_mem]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _
    simpa using j.isLt

/-- **The width-three reduction of the proof of Lemma 5.6.**

The displayed width-three equations hold exactly when `y` is the canonical prefix table and the
original assignment satisfies `L`. In particular, they give both directions of the paper's
existential reduction and show that the auxiliary assignment is unique. -/
theorem almssWidthThreeSat_iff_aux_eq_and_sat {n : ℕ}
    (L : LinearConditions F (n + 1)) (x : Fin (n + 1) → F)
    (y : Fin (n + 1) → Fin (n + 1) → F) :
    AlmssWidthThreeSat (Nat.succ_pos n) L x y ↔ y = almssWidthThreeAux L x ∧ L.Sat x := by
  simp only [AlmssWidthThreeSat, almssFinLast_succ, almssFinCastSucc_succ,
    almssFinSucc_succ, Nat.succ_sub_one]
  constructor
  · rintro ⟨hfinal, hzero, hsucc⟩
    have hy : y = almssWidthThreeAux L x := by
      funext r j
      induction j using Fin.induction with
      | zero =>
          rw [almssWidthThreeAux_zero]
          exact hzero r
      | succ j ih =>
          rw [hsucc r j, almssWidthThreeAux_succ, ih]
    refine ⟨hy, ?_⟩
    rw [LinearConditions.Sat]
    funext r
    have hr := hfinal r
    rw [congrFun (congrFun hy r) (Fin.last n), almssWidthThreeAux_last] at hr
    simpa using hr
  · rintro ⟨rfl, hsat⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r
      rw [almssWidthThreeAux_last]
      simpa using congrFun hsat r
    · exact almssWidthThreeAux_zero L x
    · exact almssWidthThreeAux_succ L x

/-- The auxiliary table has exactly `q^2` positions, the `n = p^2 ell^2` budget of
the proof of Lemma 5.6 after setting `q = p*ell`. -/
theorem card_almssWidthThreeAuxIdx (q : ℕ) :
    Fintype.card (Fin q × Fin q) = q ^ 2 := by
  simp [pow_two]

end

end
end PCP.GoldreichSudan
