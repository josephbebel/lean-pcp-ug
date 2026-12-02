import Grassmann.BilinearForms.Fiber.Cylinder.CylinderGeometry

/-!
# Intersections of cross-cylinder frequency strips

Strip intersections and multiplicities for the off-diagonal energy bound.
-/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean

/-- Independent coordinate data on row `i` and on column `i` away from that row. -/
abbrev CrossStripData (n : ℕ) (i : Fin n) :=
  (Fin n → Fin n → F2) × (Away n i → Fin n → F2)

/-- Fill the row and off-row part of the column from independent data. -/
def crossStripOfData {n : ℕ} (i : Fin n)
    (data : CrossStripData n i) : TensorSpace n n n :=
  fun r c k =>
    if hr : r = i then data.1 c k
    else if c = i then data.2 ⟨r, hr⟩ k
    else 0

theorem crossStripOfData_mem {n : ℕ} (i : Fin n)
    (data : CrossStripData n i) : crossStripOfData i data ∈ crossStrip i := by
  change ∀ r c, r ≠ i → c ≠ i → crossStripOfData i data r c = 0
  intro r c hr hc
  funext k
  simp [crossStripOfData, hr, hc]

/-- A strip has exactly one arbitrary third-coordinate vector in each cell
of its row-column cross. -/
def crossStripEquivData {n : ℕ} (i : Fin n) :
    CrossStripData n i ≃ {A : TensorSpace n n n // A ∈ crossStrip i} where
  toFun data := ⟨crossStripOfData i data, crossStripOfData_mem i data⟩
  invFun A := (A.1 i, fun r => A.1 r.1 i)
  left_inv data := by
    apply Prod.ext
    · funext c k
      simp [crossStripOfData]
    · funext r k
      simp [crossStripOfData, r.2]
  right_inv A := by
    apply Subtype.ext
    funext r c k
    by_cases hr : r = i
    · subst r
      simp [crossStripOfData]
    · by_cases hc : c = i
      · subst c
        simp [crossStripOfData, hr]
      · have hz := congrFun (A.2 r c hr hc) k
        simp [crossStripOfData, hr, hc, hz]

/-- The exact single-strip cardinality `|D_i| = 2^(n(2n-1))`. -/
theorem card_crossStrip {n : ℕ} (i : Fin n) :
    Fintype.card {A : TensorSpace n n n // A ∈ crossStrip i} =
      2 ^ (n * (2 * n - 1)) := by
  rw [Fintype.card_congr (crossStripEquivData i).symm]
  simp only [CrossStripData, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  have hF2 : Fintype.card F2 = 2 := by decide
  rw [hF2, card_away]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  rw [← Nat.mul_add]
  congr 1
  have hi := i.isLt
  omega

/-- A tensor is supported on the two cells `(i,j)` and `(j,i)` in its first
two coordinates.  Its third-coordinate vectors remain unrestricted. -/
def SupportedOnCrossPair {n : ℕ} (i j : Fin n) (A : TensorSpace n n n) : Prop :=
  ∀ r c, (r ≠ i ∨ c ≠ j) → (r ≠ j ∨ c ≠ i) → A r c = 0

/-- For distinct indices, simultaneous membership in two cross strips is
exactly support on the two off-diagonal cells joining those indices. -/
theorem crossStrip_pair_support_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : TensorSpace n n n) :
    A ∈ crossStrip i ∧ A ∈ crossStrip j ↔ SupportedOnCrossPair i j A := by
  constructor
  · rintro ⟨hi, hj⟩ r c hfirst hsecond
    by_cases hri : r = i
    · have hcj : c ≠ j := by
        rcases hfirst with h | h
        · exact False.elim (h hri)
        · exact h
      have hrj : r ≠ j := by
        intro hrj
        exact hij (hri.symm.trans hrj)
      exact hj r c hrj hcj
    · by_cases hci : c = i
      · have hrj : r ≠ j := by
          rcases hsecond with h | h
          · exact h
          · exact False.elim (h hci)
        have hcj : c ≠ j := by
          intro hcj
          exact hij (hci.symm.trans hcj)
        exact hj r c hrj hcj
      · exact hi r c hri hci
  · intro h
    constructor
    · intro r c hr hc
      exact h r c (Or.inl hr) (Or.inr hc)
    · intro r c hr hc
      exact h r c (Or.inr hc) (Or.inl hr)

/-- Place two arbitrary third-coordinate vectors in the two cells where
distinct cross strips intersect. -/
def crossPairTensor {n : ℕ} (i j : Fin n)
    (u v : Fin n → F2) : TensorSpace n n n :=
  fun r c k =>
    if r = i ∧ c = j then u k
    else if r = j ∧ c = i then v k
    else 0

theorem crossPairTensor_supported {n : ℕ} (i j : Fin n)
    (u v : Fin n → F2) :
    SupportedOnCrossPair i j (crossPairTensor i j u v) := by
  intro r c hfirst hsecond
  have hnotFirst : ¬(r = i ∧ c = j) := by aesop
  have hnotSecond : ¬(r = j ∧ c = i) := by aesop
  funext k
  simp [crossPairTensor, hnotFirst, hnotSecond]

theorem crossPairTensor_mem_inf {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u v : Fin n → F2) :
    crossPairTensor i j u v ∈ crossStrip i ⊓ crossStrip j := by
  rw [Submodule.mem_inf]
  exact (crossStrip_pair_support_iff hij _).2
    (crossPairTensor_supported i j u v)

/-- Equation (2.9), as an exact finite parametrization by the two free
third-coordinate vectors. -/
def crossStripIntersectionEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((Fin n → F2) × (Fin n → F2)) ≃
      {A : TensorSpace n n n // A ∈ crossStrip i ⊓ crossStrip j} where
  toFun uv := ⟨crossPairTensor i j uv.1 uv.2,
    crossPairTensor_mem_inf hij uv.1 uv.2⟩
  invFun A := (A.1 i j, A.1 j i)
  left_inv uv := by
    apply Prod.ext
    · funext k
      simp [crossPairTensor]
    · funext k
      simp [crossPairTensor, hij, Ne.symm hij]
  right_inv A := by
    apply Subtype.ext
    funext r c k
    have hs : SupportedOnCrossPair i j A.1 :=
      (crossStrip_pair_support_iff hij A.1).1 (Submodule.mem_inf.mp A.2)
    by_cases hfirst : r = i ∧ c = j
    · rcases hfirst with ⟨rfl, rfl⟩
      simp [crossPairTensor]
    · by_cases hsecond : r = j ∧ c = i
      · rcases hsecond with ⟨rfl, rfl⟩
        simp [crossPairTensor, hij, Ne.symm hij]
      · have hfirst' : r ≠ i ∨ c ≠ j := by
          by_cases hri : r = i
          · exact Or.inr (fun hcj => hfirst ⟨hri, hcj⟩)
          · exact Or.inl hri
        have hsecond' : r ≠ j ∨ c ≠ i := by
          by_cases hrj : r = j
          · exact Or.inr (fun hci => hsecond ⟨hrj, hci⟩)
          · exact Or.inl hrj
        have hz := congrFun (hs r c hfirst' hsecond') k
        simp [crossPairTensor, hfirst, hsecond, hz]

/-- The exact pair-intersection count `|D_i ∩ D_j| = 2^(2n)`. -/
theorem card_crossStrip_inf {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card {A : TensorSpace n n n // A ∈ crossStrip i ⊓ crossStrip j} =
      2 ^ (2 * n) := by
  rw [Fintype.card_congr (crossStripIntersectionEquiv hij).symm,
    Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hF2 : Fintype.card F2 = 2 := by decide
  rw [hF2, ← pow_add]
  congr 1
  omega

/-- A tensor in three distinct cross strips is zero. -/
theorem eq_zero_of_mem_three_crossStrips {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (A : TensorSpace n n n)
    (hi : A ∈ crossStrip i) (hj : A ∈ crossStrip j) (hk : A ∈ crossStrip k) :
    A = 0 := by
  funext r c ell
  have hs : SupportedOnCrossPair i j A :=
    (crossStrip_pair_support_iff hij A).1 ⟨hi, hj⟩
  by_cases hfirst : r = i ∧ c = j
  · have hrk : r ≠ k := by
      intro hrk
      exact hik (hfirst.1.symm.trans hrk)
    have hck : c ≠ k := by
      intro hck
      exact hjk (hfirst.2.symm.trans hck)
    exact congrFun (hk r c hrk hck) ell
  · by_cases hsecond : r = j ∧ c = i
    · have hrk : r ≠ k := by
        intro hrk
        exact hjk (hsecond.1.symm.trans hrk)
      have hck : c ≠ k := by
        intro hck
        exact hik (hsecond.2.symm.trans hck)
      exact congrFun (hk r c hrk hck) ell
    · have hfirst' : r ≠ i ∨ c ≠ j := by
        by_cases hri : r = i
        · exact Or.inr (fun hcj => hfirst ⟨hri, hcj⟩)
        · exact Or.inl hri
      have hsecond' : r ≠ j ∨ c ≠ i := by
        by_cases hrj : r = j
        · exact Or.inr (fun hci => hsecond ⟨hrj, hci⟩)
        · exact Or.inl hrj
      exact congrFun (hs r c hfirst' hsecond') ell

/-- The triple intersection of three distinct strips is the zero submodule. -/
theorem crossStrip_inf_inf_eq_bot {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    crossStrip i ⊓ crossStrip j ⊓ crossStrip k = ⊥ := by
  apply le_antisymm
  · intro A hA
    rcases hA with ⟨⟨hi, hj⟩, hk⟩
    change A = 0
    exact eq_zero_of_mem_three_crossStrips hij hik hjk A hi hj hk
  · exact bot_le

/-- Indices of all strips containing a given frequency. -/
def containingCrossStrips {n : ℕ} (A : TensorSpace n n n) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun i => A ∈ crossStrip i

/-- Every nonzero frequency belongs to at most two cross strips. -/
theorem card_containingCrossStrips_le_two {n : ℕ} {A : TensorSpace n n n}
    (hA : A ≠ 0) : (containingCrossStrips A).card ≤ 2 := by
  by_contra hcard
  have hlt : 2 < (containingCrossStrips A).card := by omega
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hlt
  simp only [containingCrossStrips, Finset.mem_filter, Finset.mem_univ,
    true_and] at hi hj hk
  exact hA (eq_zero_of_mem_three_crossStrips hij hik hjk A hi hj hk)

end Grassmann.BilinearForms.Cylinders
