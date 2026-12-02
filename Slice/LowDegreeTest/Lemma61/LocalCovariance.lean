import Slice.LowDegreeTest.Lemma61.CoordinateNormalization
import Slice.LowDegreeTest.Lemma61.Observation63
import Slice.LowDegreeTest.BooleanCube.Affine

/-!
# TR26-152 Lemma 6.1: edge restrictions under coordinate permutations

A permutation `σ` of the slice coordinates identifies the restricted domain of an edge
`(a, b)` with that of `(σ a, σ b)`: the edge bit is kept and the remaining slice coordinates are
permuted. Transporting a local polynomial along this identification keeps its degree and its
number of mismatches with the correspondingly permuted function
(`lemma61_exists_permutedLocalPolynomial`). Reversing an edge `(a, b)` to `(b, a)` complements
the edge bit, and the corresponding affine change of variables also keeps degree and mismatch
count (`lemma61_exists_reversedLocalPolynomial`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Image a residual edge slice under an ambient coordinate permutation. -/
def lemma61EdgeSlicePerm {N r : ℕ} (σ : Equiv.Perm (Fin N))
    (a b : Fin N) (y : EdgeSlice N r a b) :
    EdgeSlice N r (σ a) (σ b) :=
  ⟨y.1.image σ, by
    constructor
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      have hcarrier := y.2.1 hx
      simp [edgeCarrier] at hcarrier ⊢
      exact hcarrier
    · rw [Finset.card_image_of_injective _ σ.injective]
      exact y.2.2⟩

/-- The residual edge-slice image is an equivalence. -/
noncomputable def lemma61EdgeSlicePermEquiv {N r : ℕ}
    (σ : Equiv.Perm (Fin N)) (a b : Fin N) :
    EdgeSlice N r a b ≃ EdgeSlice N r (σ a) (σ b) where
  toFun := lemma61EdgeSlicePerm σ a b
  invFun := fun y =>
    ⟨y.1.image σ.symm, by
      constructor
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
        have hcarrier := y.2.1 hx
        simp [edgeCarrier] at hcarrier ⊢
        constructor
        · intro h
          apply hcarrier.1
          calc
            x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
            _ = σ b := congrArg σ h
        · intro h
          apply hcarrier.2
          calc
            x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
            _ = σ a := congrArg σ h
      · rw [Finset.card_image_of_injective _ σ.symm.injective]
        exact y.2.2⟩
  left_inv := by
    intro y
    apply Subtype.ext
    change (y.1.image σ).image σ.symm = y.1
    simp [Finset.image_image]
  right_inv := by
    intro y
    apply Subtype.ext
    change (y.1.image σ.symm).image σ = y.1
    simp [Finset.image_image]

/-- Ambient permutation commutes with completing the edge bit and residual
slice. -/
lemma lemma61_permOnSlice_edgeCompletion
    {N r : ℕ} (σ : Equiv.Perm (Fin N))
    (a b : Fin N) (hab : a ≠ b) (bit : Bool)
    (y : EdgeSlice N r a b) :
    permOnSlice σ (edgeCompletion a b hab bit y) =
      edgeCompletion (σ a) (σ b) (σ.injective.ne hab) bit
        (lemma61EdgeSlicePerm σ a b y) := by
  apply Subtype.ext
  cases bit <;>
    simp [permOnSlice, edgeCompletion, lemma61EdgeSlicePerm, edgeVertex,
      Finset.image_insert]

/-- The identification of `EdgeSlice N r a b` with `EdgeSlice N r b a` (the underlying set is
unchanged). -/
def lemma61EdgeSliceSwap {N r : ℕ} (a b : Fin N)
    (y : EdgeSlice N r a b) : EdgeSlice N r b a :=
  ⟨y.1, by
    constructor
    · intro k hk
      have hcarrier := y.2.1 hk
      simpa [edgeCarrier, and_comm, and_left_comm, and_assoc] using hcarrier
    · exact y.2.2⟩

/-- Reversal is an involutive equivalence of residual edge slices. -/
noncomputable def lemma61EdgeSliceSwapEquiv {N r : ℕ} (a b : Fin N) :
    EdgeSlice N r a b ≃ EdgeSlice N r b a where
  toFun := lemma61EdgeSliceSwap a b
  invFun := lemma61EdgeSliceSwap b a
  left_inv := by intro y; rfl
  right_inv := by intro y; rfl

/-- Reversing the endpoints and complementing the edge bit does not change
the completed ambient slice point. -/
lemma lemma61_edgeCompletion_reverse
    {N r : ℕ} (a b : Fin N) (hab : a ≠ b) (bit : Bool)
    (y : EdgeSlice N r a b) :
    edgeCompletion b a hab.symm (!bit) (lemma61EdgeSliceSwap a b y) =
      edgeCompletion a b hab bit y := by
  apply Subtype.ext
  cases bit <;>
    simp [edgeCompletion, edgeVertex, lemma61EdgeSliceSwap]

/-- The induced coordinate permutation fixes the independent cube variables
and edge bit and applies `σ` to residual ambient variables. -/
def lemma61EdgeVariablePerm {n₁ n : ℕ}
    (σ : Equiv.Perm (Fin (2 * n))) :
    EdgeVariable n₁ n ≃ EdgeVariable n₁ n :=
  Equiv.sumCongr (Equiv.refl (Fin n₁))
    (Equiv.sumCongr (Equiv.refl Unit) σ)

/-- Transport a local edge polynomial along the induced variable
permutation. -/
noncomputable def lemma61EdgePolynomialPerm
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin (2 * n)))
    (p : GroupPolynomial (EdgeVariable n₁ n) G) :
    GroupPolynomial (EdgeVariable n₁ n) G :=
  groupPolynomialMap (lemma61EdgeVariablePerm σ) p

lemma lemma61_edgeCoordinate_perm
    {n₁ n r : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (a b : Fin (2 * n)) (x : BooleanCube n₁) (bit : Bool)
    (y : EdgeSlice (2 * n) r a b) (v : EdgeVariable n₁ n) :
    edgeCoordinate (σ a) (σ b)
        (x, (bit, lemma61EdgeSlicePerm σ a b y))
        (lemma61EdgeVariablePerm σ v) =
      edgeCoordinate a b (x, (bit, y)) v := by
  cases v with
  | inl i => rfl
  | inr v =>
      cases v with
      | inl u => rfl
      | inr k =>
          simp [edgeCoordinate, lemma61EdgeVariablePerm,
            lemma61EdgeSlicePerm]

/-- Evaluation of the transported local polynomial at the transported local
point is exactly the original evaluation. -/
lemma lemma61_eval_edgePolynomialPerm
    {n₁ n r : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin (2 * n))) (a b : Fin (2 * n))
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (x : BooleanCube n₁) (bit : Bool)
    (y : EdgeSlice (2 * n) r a b) :
    GroupPolynomial.eval (lemma61EdgePolynomialPerm σ p)
        (edgeCoordinate (σ a) (σ b))
        (x, (bit, lemma61EdgeSlicePerm σ a b y)) =
      GroupPolynomial.eval p (edgeCoordinate a b) (x, (bit, y)) := by
  calc
    _ = GroupPolynomial.eval p
        (fun q v => edgeCoordinate (σ a) (σ b) q
          (lemma61EdgeVariablePerm σ v))
        (x, (bit, lemma61EdgeSlicePerm σ a b y)) := by
      exact eval_groupPolynomialMap
        (edgeCoordinate (σ a) (σ b)) (lemma61EdgeVariablePerm σ) p
        (x, (bit, lemma61EdgeSlicePerm σ a b y))
    _ = _ := by
      apply eval_groupPolynomial_congr_point
      intro v
      exact lemma61_edgeCoordinate_perm σ a b x bit y v

/-- Complementing the distinguished edge-bit variable transports evaluation
across endpoint reversal. -/
lemma lemma61_eval_edgePolynomialReverse
    {n₁ n r : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin (2 * n))
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (x : BooleanCube n₁) (bit : Bool)
    (y : EdgeSlice (2 * n) r a b) :
    GroupPolynomial.eval
        (affineCoordinateComplementPolynomial
          (edgeBitVariable (n₁ := n₁) (n₀ := n)) p)
        (edgeCoordinate b a)
        (x, (!bit, lemma61EdgeSliceSwap a b y)) =
      GroupPolynomial.eval p (edgeCoordinate a b) (x, (bit, y)) := by
  rw [eval_affineCoordinateComplementPolynomial]
  apply eval_groupPolynomial_congr_point
  intro v
  cases v with
  | inl i =>
      simp [affineCoordinateComplement, edgeCoordinate, edgeBitVariable]
  | inr v =>
      cases v with
      | inl u =>
          cases u
          cases bit <;>
            simp [affineCoordinateComplement, edgeCoordinate, edgeBitVariable]
      | inr k =>
          by_cases hk : k ∈ y.1 <;>
            simp [affineCoordinateComplement, edgeCoordinate,
              edgeBitVariable, lemma61EdgeSliceSwap, hk]

/-- Covariance of local polynomials under a coordinate permutation `σ`: for every degree-`d`
local polynomial `p` on the edge `(a, b)` there is a degree-`d` local polynomial `p'` on the
edge `(σ a, σ b)` whose number of mismatches with the permuted function equals the number of
mismatches of `p` with `f^{(a,b)}`. -/
theorem lemma61_exists_permutedLocalPolynomial
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (2 * n)))
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) :
    ∃ p' : GroupPolynomial (EdgeVariable n₁ n) G,
      p'.HasDegreeAtMost d ∧
      ((Finset.univ : Finset
          (BooleanCube n₁ ×
            (Bool × EdgeSlice (2 * n) (n - 1) (σ a) (σ b)))).filter
        (fun q =>
          f (q.1,
              permOnSlice σ.symm
                ⟨(edgeCompletion (σ a) (σ b) (σ.injective.ne hab)
                    q.2.1 q.2.2).1, by
                  calc
                    _ = (n - 1) + 1 :=
                      (edgeCompletion (σ a) (σ b)
                        (σ.injective.ne hab) q.2.1 q.2.2).2
                    _ = n := by omega⟩) ≠
            GroupPolynomial.eval p' (edgeCoordinate (σ a) (σ b)) q)).card =
        ((Finset.univ : Finset
          (BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b))).filter
        (fun q =>
          f (q.1,
              ⟨(edgeCompletion a b hab q.2.1 q.2.2).1, by
                calc
                  _ = (n - 1) + 1 :=
                    (edgeCompletion a b hab q.2.1 q.2.2).2
                  _ = n := by omega⟩) ≠
            GroupPolynomial.eval p (edgeCoordinate a b) q)).card := by
  classical
  let p' := lemma61EdgePolynomialPerm σ p
  refine ⟨p', hasDegreeAtMost_groupPolynomialMap
    (lemma61EdgeVariablePerm σ) p d hp, ?_⟩
  let Source :=
    BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b)
  let Target :=
    BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) (σ a) (σ b))
  let localEquiv : Source ≃ Target :=
    Equiv.prodCongr (Equiv.refl (BooleanCube n₁))
      (Equiv.prodCongr (Equiv.refl Bool)
        (lemma61EdgeSlicePermEquiv σ a b))
  let sourceError : Finset Source :=
    Finset.univ.filter (fun q =>
      f (q.1,
          ⟨(edgeCompletion a b hab q.2.1 q.2.2).1, by
            calc
              _ = (n - 1) + 1 :=
                (edgeCompletion a b hab q.2.1 q.2.2).2
              _ = n := by omega⟩) ≠
        GroupPolynomial.eval p (edgeCoordinate a b) q)
  let targetError : Finset Target :=
    Finset.univ.filter (fun q =>
      f (q.1,
          permOnSlice σ.symm
            ⟨(edgeCompletion (σ a) (σ b) (σ.injective.ne hab)
                q.2.1 q.2.2).1, by
              calc
                _ = (n - 1) + 1 :=
                  (edgeCompletion (σ a) (σ b)
                    (σ.injective.ne hab) q.2.1 q.2.2).2
                _ = n := by omega⟩) ≠
        GroupPolynomial.eval p' (edgeCoordinate (σ a) (σ b)) q)
  have hpred : ∀ q : Source,
      q ∈ sourceError ↔ localEquiv q ∈ targetError := by
    rintro ⟨x, bit, y⟩
    simp only [sourceError, targetError, Finset.mem_filter,
      Finset.mem_univ, true_and]
    let S : Slice (2 * n) n :=
      ⟨(edgeCompletion a b hab bit y).1, by
        calc
          _ = (n - 1) + 1 := (edgeCompletion a b hab bit y).2
          _ = n := by omega⟩
    let y' : EdgeSlice (2 * n) (n - 1) (σ a) (σ b) :=
      lemma61EdgeSlicePerm σ a b y
    let S' : Slice (2 * n) n :=
      ⟨(edgeCompletion (σ a) (σ b) (σ.injective.ne hab) bit y').1, by
        calc
          _ = (n - 1) + 1 :=
            (edgeCompletion (σ a) (σ b) (σ.injective.ne hab) bit y').2
          _ = n := by omega⟩
    have hforward : permOnSlice σ S = S' := by
      apply Subtype.ext
      change (edgeCompletion a b hab bit y).1.image σ =
        (edgeCompletion (σ a) (σ b) (σ.injective.ne hab) bit
          (lemma61EdgeSlicePerm σ a b y)).1
      exact congrArg Subtype.val
        (lemma61_permOnSlice_edgeCompletion σ a b hab bit y)
    have hinverse : permOnSlice σ.symm S' = S := by
      rw [← hforward]
      exact permOnSlice_inv σ S
    have hfunction :
        f (x, permOnSlice σ.symm S') = f (x, S) := by
      rw [hinverse]
    have hpolynomial :
        GroupPolynomial.eval p' (edgeCoordinate (σ a) (σ b))
            (x, (bit, y')) =
          GroupPolynomial.eval p (edgeCoordinate a b) (x, (bit, y)) := by
      exact lemma61_eval_edgePolynomialPerm σ a b p x bit y
    change f (x, S) ≠
        GroupPolynomial.eval p (edgeCoordinate a b) (x, (bit, y)) ↔
      f (x, permOnSlice σ.symm S') ≠
        GroupPolynomial.eval p' (edgeCoordinate (σ a) (σ b))
          (x, (bit, y'))
    rw [hfunction, hpolynomial]
  let errorEquiv : {q // q ∈ sourceError} ≃ {q // q ∈ targetError} :=
    Equiv.subtypeEquiv localEquiv hpred
  have hcard := Fintype.card_congr errorEquiv
  change targetError.card = sourceError.card
  simpa only [Fintype.card_coe] using hcard.symm

/-- Covariance under reversing an edge: for every degree-`d` local polynomial `p` on `(a, b)`
there is a degree-`d` local polynomial `p'` on `(b, a)` with the same number of mismatches.
`p'` is obtained from `p` by complementing the edge-bit variable. -/
theorem lemma61_exists_reversedLocalPolynomial
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) :
    ∃ p' : GroupPolynomial (EdgeVariable n₁ n) G,
      p'.HasDegreeAtMost d ∧
      ((Finset.univ : Finset
          (BooleanCube n₁ ×
            (Bool × EdgeSlice (2 * n) (n - 1) b a))).filter
        (fun q =>
          f (q.1,
              ⟨(edgeCompletion b a hab.symm q.2.1 q.2.2).1, by
                calc
                  _ = (n - 1) + 1 :=
                    (edgeCompletion b a hab.symm q.2.1 q.2.2).2
                  _ = n := by omega⟩) ≠
            GroupPolynomial.eval p' (edgeCoordinate b a) q)).card =
        ((Finset.univ : Finset
          (BooleanCube n₁ ×
            (Bool × EdgeSlice (2 * n) (n - 1) a b))).filter
        (fun q =>
          f (q.1,
              ⟨(edgeCompletion a b hab q.2.1 q.2.2).1, by
                calc
                  _ = (n - 1) + 1 :=
                    (edgeCompletion a b hab q.2.1 q.2.2).2
                  _ = n := by omega⟩) ≠
            GroupPolynomial.eval p (edgeCoordinate a b) q)).card := by
  classical
  let p' :=
    affineCoordinateComplementPolynomial
      (edgeBitVariable (n₁ := n₁) (n₀ := n)) p
  refine ⟨p', hasDegreeAtMost_affineCoordinateComplementPolynomial
    (edgeBitVariable (n₁ := n₁) (n₀ := n)) p d hp, ?_⟩
  let Source :=
    BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b)
  let Target :=
    BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) b a)
  let localEquiv : Source ≃ Target :=
    Equiv.prodCongr (Equiv.refl (BooleanCube n₁))
      (Equiv.prodCongr assComplementPermutation
        (lemma61EdgeSliceSwapEquiv a b))
  let sourceError : Finset Source :=
    Finset.univ.filter (fun q =>
      f (q.1,
          ⟨(edgeCompletion a b hab q.2.1 q.2.2).1, by
            calc
              _ = (n - 1) + 1 :=
                (edgeCompletion a b hab q.2.1 q.2.2).2
              _ = n := by omega⟩) ≠
        GroupPolynomial.eval p (edgeCoordinate a b) q)
  let targetError : Finset Target :=
    Finset.univ.filter (fun q =>
      f (q.1,
          ⟨(edgeCompletion b a hab.symm q.2.1 q.2.2).1, by
            calc
              _ = (n - 1) + 1 :=
                (edgeCompletion b a hab.symm q.2.1 q.2.2).2
              _ = n := by omega⟩) ≠
        GroupPolynomial.eval p' (edgeCoordinate b a) q)
  have hpred : ∀ q : Source,
      q ∈ sourceError ↔ localEquiv q ∈ targetError := by
    rintro ⟨x, bit, y⟩
    simp only [sourceError, targetError, Finset.mem_filter,
      Finset.mem_univ, true_and]
    let S : Slice (2 * n) n :=
      ⟨(edgeCompletion a b hab bit y).1, by
        calc
          _ = (n - 1) + 1 := (edgeCompletion a b hab bit y).2
          _ = n := by omega⟩
    let y' : EdgeSlice (2 * n) (n - 1) b a :=
      lemma61EdgeSliceSwap a b y
    let S' : Slice (2 * n) n :=
      ⟨(edgeCompletion b a hab.symm (!bit) y').1, by
        calc
          _ = (n - 1) + 1 :=
            (edgeCompletion b a hab.symm (!bit) y').2
          _ = n := by omega⟩
    have hslice : S' = S := by
      apply Subtype.ext
      change (edgeCompletion b a hab.symm (!bit)
          (lemma61EdgeSliceSwap a b y)).1 =
        (edgeCompletion a b hab bit y).1
      exact congrArg Subtype.val
        (lemma61_edgeCompletion_reverse a b hab bit y)
    have hfunction : f (x, S') = f (x, S) := by
      rw [hslice]
    have hpolynomial :
        GroupPolynomial.eval p' (edgeCoordinate b a)
            (x, (!bit, y')) =
          GroupPolynomial.eval p (edgeCoordinate a b) (x, (bit, y)) := by
      exact lemma61_eval_edgePolynomialReverse a b p x bit y
    change f (x, S) ≠
        GroupPolynomial.eval p (edgeCoordinate a b) (x, (bit, y)) ↔
      f (x, S') ≠
        GroupPolynomial.eval p' (edgeCoordinate b a) (x, (!bit, y'))
    rw [hfunction, hpolynomial]
  let errorEquiv : {q // q ∈ sourceError} ≃ {q // q ∈ targetError} :=
    Equiv.subtypeEquiv localEquiv hpred
  have hcard := Fintype.card_congr errorEquiv
  change targetError.card = sourceError.card
  simpa only [Fintype.card_coe] using hcard.symm

end

end Slice.LowDegreeTest
