import Grassmann.BilinearForms.Fiber.Strip.AffineStripIncidence
import Grassmann.BilinearForms.PartitionRank.Energy

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

theorem mem_tensorStrip_row_iff {p q r : ℕ} (a : Fin p → F2)
    (A : TensorSpace p q r) :
    A ∈ tensorStrip a 0 ↔ ∃ B, A = tensorOfU a B := by
  constructor
  · rintro ⟨B, D, h⟩
    refine ⟨B, ?_⟩
    rw [h]
    ext i j k
    simp [tensorOfV]
  · rintro ⟨B, rfl⟩
    refine ⟨B, 0, ?_⟩
    ext i j k
    simp [tensorOfU, tensorOfV]

theorem mem_tensorStrip_column_iff {p q r : ℕ} (b : Fin q → F2)
    (A : TensorSpace p q r) :
    A ∈ tensorStrip 0 b ↔ ∃ D, A = tensorOfV b D := by
  constructor
  · rintro ⟨B, D, h⟩
    refine ⟨D, ?_⟩
    rw [h]
    ext i j k
    simp [tensorOfU]
  · rintro ⟨D, rfl⟩
    refine ⟨0, D, ?_⟩
    ext i j k
    simp [tensorOfU, tensorOfV]

/-- The sum of the actual singleton axes is the semantic mixed strip. -/
theorem tensorStrip_sup_axes {p q r : ℕ} (a : Fin p → F2) (b : Fin q → F2) :
    tensorStrip (r := r) a 0 ⊔ tensorStrip 0 b = tensorStrip a b := by
  ext A
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨U, hU, V, hV, rfl⟩
    obtain ⟨B, rfl⟩ := (mem_tensorStrip_row_iff a U).mp hU
    obtain ⟨D, rfl⟩ := (mem_tensorStrip_column_iff b V).mp hV
    exact ⟨B, D, rfl⟩
  · rintro ⟨B, D, rfl⟩
    exact ⟨_, (mem_tensorStrip_row_iff _ _).mpr ⟨B, rfl⟩,
      _, (mem_tensorStrip_column_iff _ _).mpr ⟨D, rfl⟩, rfl⟩

/-- Cross contraction of a column slice exposes its actual vector cofactor. -/
theorem tensorContractU_tensorOfV_eq_outerProduct {p q r : ℕ}
    (x : Fin p → F2) (b : Fin q → F2) (D : MatrixSpace p r) :
    tensorContractU x (tensorOfV b D) = outerProduct b (rowReadout x D) := by
  ext j k
  simp only [tensorContractU, tensorOfV, outerProduct, rowReadout_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tensorContractV_tensorOfU_eq_outerProduct {p q r : ℕ}
    (y : Fin q → F2) (a : Fin p → F2) (B : MatrixSpace q r) :
    tensorContractV y (tensorOfU a B) = outerProduct a (rowReadout y B) := by
  ext i k
  simp only [tensorContractV, tensorOfU, outerProduct, rowReadout_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A different first factor can lie in a mixed strip only on its column axis. -/
theorem tensorOfU_mem_tensorStrip_iff_column {p q r : ℕ}
    (u a : NonzeroVector p) (hua : u ≠ a) (b : Fin q → F2)
    (B : MatrixSpace q r) :
    tensorOfU u.val B ∈ tensorStrip a.val b ↔
      tensorOfU u.val B ∈ tensorStrip 0 b := by
  constructor
  · rintro ⟨M, D, h⟩
    obtain ⟨x, _, hux, hax, _, _⟩ :=
      exists_dualVectors_of_ne u.property a.property (fun he => hua (Subtype.ext he))
    have he := congrArg (tensorContractU x) h
    rw [tensorContractU_tensorOfU, tensorContractU_add, tensorContractU_tensorOfU,
      tensorContractU_tensorOfV_eq_outerProduct, dotProduct_comm x u.val,
      dotProduct_comm x a.val, hux, hax] at he
    have hB : B = outerProduct b (rowReadout x D) := by
      ext j k
      have hk := congrFun (congrFun he j) k
      change 1 * B j k = 0 * M j k + outerProduct b (rowReadout x D) j k at hk
      simp only [one_mul, zero_mul, zero_add] at hk
      exact hk
    apply (mem_tensorStrip_column_iff _ _).mpr
    refine ⟨outerProduct u.val (rowReadout x D), ?_⟩
    rw [hB]
    ext i j k
    simp only [tensorOfU, tensorOfV, outerProduct]
    ring
  · intro h
    rw [← tensorStrip_sup_axes]
    exact Submodule.mem_sup_right h

/-- Two different column factors in strips with the same row have exactly
that row as their common frequency space. -/
theorem tensorStrip_inf_same_left {p q r : ℕ}
    (a : Fin p → F2) (b b' : NonzeroVector q) (hbb' : b ≠ b') :
    tensorStrip (r := r) a b.val ⊓ tensorStrip a b'.val = tensorStrip a 0 := by
  ext A
  constructor
  · rintro ⟨⟨B, D, h⟩, ⟨B', D', h'⟩⟩
    obtain ⟨y, _, hby, hb'y, _, _⟩ :=
      exists_dualVectors_of_ne b.property b'.property (fun he => hbb' (Subtype.ext he))
    have he := congrArg (tensorContractV y) (h.symm.trans h')
    rw [tensorContractV_add, tensorContractV_add,
      tensorContractV_tensorOfU_eq_outerProduct, tensorContractV_tensorOfU_eq_outerProduct,
      tensorContractV_tensorOfV, tensorContractV_tensorOfV,
      dotProduct_comm y b.val, dotProduct_comm y b'.val, hby, hb'y] at he
    have hD : D = outerProduct a (rowReadout y B' - rowReadout y B) := by
      ext i k
      have hk := congrFun (congrFun he i) k
      change a i * rowReadout y B k + 1 * D i k =
        a i * rowReadout y B' k + 0 * D' i k at hk
      change D i k = a i * (rowReadout y B' k - rowReadout y B k)
      linear_combination hk
    apply (mem_tensorStrip_row_iff _ _).mpr
    refine ⟨B + outerProduct b.val (rowReadout y B' - rowReadout y B), ?_⟩
    rw [h, hD]
    ext i j k
    change a i * B j k + b.val j * (a i * (rowReadout y B' - rowReadout y B) k) =
      a i * (B j k + b.val j * (rowReadout y B' - rowReadout y B) k)
    ring
  · intro h
    constructor <;> rw [← tensorStrip_sup_axes] <;> exact Submodule.mem_sup_left h

/-- A different second factor can lie in a mixed strip only on its row axis. -/
theorem tensorOfV_mem_tensorStrip_iff_row {p q r : ℕ}
    (v b : NonzeroVector q) (hvb : v ≠ b) (a : Fin p → F2)
    (D : MatrixSpace p r) :
    tensorOfV v.val D ∈ tensorStrip a b.val ↔
      tensorOfV v.val D ∈ tensorStrip a 0 := by
  constructor
  · rintro ⟨B, M, h⟩
    obtain ⟨y, _, hvy, hby, _, _⟩ :=
      exists_dualVectors_of_ne v.property b.property (fun he => hvb (Subtype.ext he))
    have he := congrArg (tensorContractV y) h
    rw [tensorContractV_tensorOfV, tensorContractV_add,
      tensorContractV_tensorOfU_eq_outerProduct, tensorContractV_tensorOfV,
      dotProduct_comm y v.val, dotProduct_comm y b.val, hvy, hby] at he
    have hD : D = outerProduct a (rowReadout y B) := by
      ext i k
      have hk := congrFun (congrFun he i) k
      change 1 * D i k = outerProduct a (rowReadout y B) i k + 0 * M i k at hk
      simp only [one_mul, zero_mul, add_zero] at hk
      exact hk
    apply (mem_tensorStrip_row_iff _ _).mpr
    refine ⟨outerProduct v.val (rowReadout y B), ?_⟩
    rw [hD]
    ext i j k
    simp only [tensorOfU, tensorOfV, outerProduct]
    ring
  · intro h
    rw [← tensorStrip_sup_axes]
    exact Submodule.mem_sup_left h

/-- Repeated column factors give exactly the column intersection. -/
theorem tensorStrip_inf_same_right {p q r : ℕ}
    (a a' : NonzeroVector p) (haa' : a ≠ a') (b : Fin q → F2) :
    tensorStrip (r := r) a.val b ⊓ tensorStrip a'.val b = tensorStrip 0 b := by
  ext A
  constructor
  · rintro ⟨⟨B, D, h⟩, ⟨B', D', h'⟩⟩
    obtain ⟨x, _, hax, ha'x, _, _⟩ :=
      exists_dualVectors_of_ne a.property a'.property (fun he => haa' (Subtype.ext he))
    have he := congrArg (tensorContractU x) (h.symm.trans h')
    rw [tensorContractU_add, tensorContractU_add,
      tensorContractU_tensorOfV_eq_outerProduct, tensorContractU_tensorOfV_eq_outerProduct,
      tensorContractU_tensorOfU, tensorContractU_tensorOfU,
      dotProduct_comm x a.val, dotProduct_comm x a'.val, hax, ha'x] at he
    have hB : B = outerProduct b (rowReadout x D' - rowReadout x D) := by
      ext j k
      have hk := congrFun (congrFun he j) k
      change 1 * B j k + b j * rowReadout x D k =
        0 * B' j k + b j * rowReadout x D' k at hk
      change B j k = b j * (rowReadout x D' k - rowReadout x D k)
      linear_combination hk
    apply (mem_tensorStrip_column_iff _ _).mpr
    refine ⟨D + outerProduct a.val (rowReadout x D' - rowReadout x D), ?_⟩
    rw [h, hB]
    ext i j k
    change a.val i * (b j * (rowReadout x D' - rowReadout x D) k) + b j * D i k =
      b j * (D i k + a.val i * (rowReadout x D' - rowReadout x D) k)
    ring
  · intro h
    constructor <;> rw [← tensorStrip_sup_axes] <;> exact Submodule.mem_sup_right h

/-- Two distinct singleton row spaces have no nonzero common frequency. -/
theorem tensorStrip_row_inf_row {p q r : ℕ}
    (a a' : NonzeroVector p) (haa' : a ≠ a') :
    tensorStrip (q := q) (r := r) a.val 0 ⊓ tensorStrip a'.val 0 = ⊥ := by
  rw [tensorStrip_inf_same_right a a' haa']
  ext A
  rw [mem_tensorStrip_row_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨B, rfl⟩
    ext i j k
    simp [tensorOfU]
  · rintro rfl
    exact ⟨0, by ext i j k; simp [tensorOfU]⟩

/-- Two distinct singleton column spaces have no nonzero common frequency. -/
theorem tensorStrip_column_inf_column {p q r : ℕ}
    (b b' : NonzeroVector q) (hbb' : b ≠ b') :
    tensorStrip (p := p) (r := r) 0 b.val ⊓ tensorStrip 0 b'.val = ⊥ := by
  rw [tensorStrip_inf_same_left 0 b b' hbb']
  ext A
  rw [mem_tensorStrip_row_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨B, rfl⟩
    ext i j k
    simp [tensorOfU]
  · rintro rfl
    exact ⟨0, by ext i j k; simp [tensorOfU]⟩

/-- An off-column axis meets the strip only along its row intersection. -/
theorem tensorStrip_inf_other_column {p q r : ℕ}
    (a : Fin p → F2) (b b' : NonzeroVector q) (hbb' : b ≠ b') :
    tensorStrip (r := r) a b.val ⊓ tensorStrip 0 b'.val =
      tensorStrip a 0 ⊓ tensorStrip 0 b'.val := by
  ext A
  constructor
  · rintro ⟨hS, hC⟩
    refine ⟨?_, hC⟩
    have hS' : A ∈ tensorStrip a b'.val := by
      rw [← tensorStrip_sup_axes]
      exact Submodule.mem_sup_right hC
    have hh : A ∈ tensorStrip a b.val ⊓ tensorStrip a b'.val := ⟨hS, hS'⟩
    rw [tensorStrip_inf_same_left a b b' hbb'] at hh
    exact hh
  · rintro ⟨hR, hC⟩
    refine ⟨?_, hC⟩
    rw [← tensorStrip_sup_axes]
    exact Submodule.mem_sup_left hR

/-- Two strips with distinct column factors force the tensor into the sum
of their actual two singleton row spaces. -/
theorem mem_two_rows_of_mem_two_tensorStrips {p q r : ℕ}
    (a a' : Fin p → F2) (b b' : NonzeroVector q) (hbb' : b ≠ b')
    (A : TensorSpace p q r) (hA : A ∈ tensorStrip a b.val)
    (hA' : A ∈ tensorStrip a' b'.val) :
    ∃ B B', A = tensorOfU a B + tensorOfU a' B' := by
  obtain ⟨B, D, h⟩ := hA
  obtain ⟨B', D', h'⟩ := hA'
  obtain ⟨y, _, hby, hb'y, _, _⟩ :=
    exists_dualVectors_of_ne b.property b'.property (fun he => hbb' (Subtype.ext he))
  have he := congrArg (tensorContractV y) (h.symm.trans h')
  rw [tensorContractV_add, tensorContractV_add,
    tensorContractV_tensorOfU_eq_outerProduct, tensorContractV_tensorOfU_eq_outerProduct,
    tensorContractV_tensorOfV, tensorContractV_tensorOfV,
    dotProduct_comm y b.val, dotProduct_comm y b'.val, hby, hb'y] at he
  have hD : D = outerProduct a' (rowReadout y B') - outerProduct a (rowReadout y B) := by
    ext i k
    have hk := congrFun (congrFun he i) k
    change a i * rowReadout y B k + 1 * D i k =
      a' i * rowReadout y B' k + 0 * D' i k at hk
    change D i k = a' i * rowReadout y B' k - a i * rowReadout y B k
    linear_combination hk
  refine ⟨B - outerProduct b.val (rowReadout y B),
    outerProduct b.val (rowReadout y B'), ?_⟩
  rw [h, hD]
  ext i j k
  change a i * B j k + b.val j *
    (a' i * rowReadout y B' k - a i * rowReadout y B k) =
    a i * (B j k - b.val j * rowReadout y B k) +
      a' i * (b.val j * rowReadout y B' k)
  ring

/-- The first factor of an interior representation is an actual linear
combination of two fixed row factors; over F2 only three nonzero choices remain. -/
theorem tensorStrip_firstFactor_mem_three {p q r : ℕ}
    (a0 a1 : Fin p → F2) (a : NonzeroVector p) (b : NonzeroVector q)
    (B0 B1 : MatrixSpace q r) (A : TensorSpace p q r)
    (hrows : A = tensorOfU a0 B0 + tensorOfU a1 B1)
    (hstrip : A ∈ tensorStrip a.val b.val) (hcol : A ∉ tensorStrip 0 b.val) :
    a.val ∈ ({a0, a1, a0 + a1} : Finset (Fin p → F2)) := by
  obtain ⟨B, D, h⟩ := hstrip
  obtain ⟨j0, hbj0⟩ := exists_apply_eq_one_of_ne_zero b.property
  have hex : ∃ j k, B j k - b.val j * B j0 k ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hcol
    apply (mem_tensorStrip_column_iff _ _).mpr
    refine ⟨D + outerProduct a.val (B j0), ?_⟩
    rw [h]
    ext i j k
    change a.val i * B j k + b.val j * D i k =
      b.val j * (D i k + a.val i * B j0 k)
    have he := hn j k
    linear_combination a.val i * he
  obtain ⟨j, k, hres0⟩ := hex
  have hres : B j k - b.val j * B j0 k = 1 := by
    rcases f2_eq_zero_or_one (B j k - b.val j * B j0 k) with hh | hh
    · exact False.elim (hres0 hh)
    · exact hh
  let x0 := B0 j k - b.val j * B0 j0 k
  let x1 := B1 j k - b.val j * B1 j0 k
  have hvec : a.val = fun i => x0 * a0 i + x1 * a1 i := by
    funext i
    have h1 := congrFun (congrFun (congrFun (h.symm.trans hrows) i) j) k
    have h0 := congrFun (congrFun (congrFun (h.symm.trans hrows) i) j0) k
    change a.val i * B j k + b.val j * D i k =
      a0 i * B0 j k + a1 i * B1 j k at h1
    change a.val i * B j0 k + b.val j0 * D i k =
      a0 i * B0 j0 k + a1 i * B1 j0 k at h0
    rw [hbj0] at h0
    dsimp [x0, x1]
    linear_combination h1 - b.val j * h0 - a.val i * hres
  rcases f2_eq_zero_or_one x0 with h0 | h0 <;>
    rcases f2_eq_zero_or_one x1 with h1 | h1
  · have hz : a.val = 0 := by rw [hvec]; funext i; simp [h0, h1]
    exact False.elim (a.property hz)
  · have he : a.val = a1 := by rw [hvec]; simp [h0, h1]
    simp [he]
  · have he : a.val = a0 := by rw [hvec]; simp [h0, h1]
    simp [he]
  · have he : a.val = a0 + a1 := by rw [hvec]; funext i; simp [h0, h1]
    simp [he]

/-- Lemma 9.1: an actual tensor away from all row and column axes belongs
to at most three mixed strips. The packing bound is proved, not supplied. -/
theorem card_tensorStrip_mem_le_three {p q r : ℕ}
    (A : TensorSpace p q r)
    (hrow : ∀ a : NonzeroVector p, A ∉ tensorStrip a.val 0)
    (hcol : ∀ b : NonzeroVector q, A ∉ tensorStrip 0 b.val) :
    Fintype.card {ab : NonzeroVector p × NonzeroVector q //
      A ∈ tensorStrip ab.1.val ab.2.val} ≤ 3 := by
  let D := {ab : NonzeroVector p × NonzeroVector q //
    A ∈ tensorStrip ab.1.val ab.2.val}
  have hinj : Function.Injective (fun d : D => d.val.1) := by
    intro d e he
    change d.val.1 = e.val.1 at he
    apply Subtype.ext
    apply Prod.ext he
    by_contra hn
    have hh : A ∈ tensorStrip d.val.1.val d.val.2.val ⊓
        tensorStrip d.val.1.val e.val.2.val := by
      refine ⟨d.property, ?_⟩
      rw [he]
      exact e.property
    rw [tensorStrip_inf_same_left d.val.1.val d.val.2 e.val.2 hn] at hh
    exact hrow d.val.1 hh
  by_cases hD : Subsingleton D
  · have hc : Fintype.card D ≤ 1 := Fintype.card_le_one_iff.mpr hD.elim
    exact hc.trans (by norm_num)
  · have hex : ∃ d e : D, d ≠ e := by
      by_contra hn
      push Not at hn
      exact hD ⟨hn⟩
    obtain ⟨d, e, hde⟩ := hex
    have ha : d.val.1 ≠ e.val.1 := fun hh => hde (hinj hh)
    have hb : d.val.2 ≠ e.val.2 := by
      intro hh
      have ht : A ∈ tensorStrip d.val.1.val d.val.2.val ⊓
          tensorStrip e.val.1.val d.val.2.val := by
        refine ⟨d.property, ?_⟩
        rw [hh]
        exact e.property
      rw [tensorStrip_inf_same_right d.val.1 e.val.1 ha] at ht
      exact hcol d.val.2 ht
    obtain ⟨B0, B1, hrows⟩ := mem_two_rows_of_mem_two_tensorStrips
      d.val.1.val e.val.1.val d.val.2 e.val.2 hb A d.property e.property
    let C : Finset (Fin p → F2) := {d.val.1.val, e.val.1.val, d.val.1.val + e.val.1.val}
    let encode : D → C := fun x => ⟨x.val.1.val,
      tensorStrip_firstFactor_mem_three d.val.1.val e.val.1.val x.val.1 x.val.2
        B0 B1 A hrows x.property (hcol x.val.2)⟩
    have hencode : Function.Injective encode := by
      intro x y hxy
      apply hinj
      change x.val.1 = y.val.1
      apply Subtype.ext
      exact congrArg (fun z : C => z.val) hxy
    have hc := Fintype.card_le_of_injective encode hencode
    change Fintype.card D ≤ 3
    apply hc.trans
    rw [Fintype.card_coe]
    dsimp [C]
    calc
      _ ≤ ({e.val.1.val, d.val.1.val + e.val.1.val} : Finset (Fin p → F2)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ 3 := by
        have h := Finset.card_insert_le e.val.1.val
          ({d.val.1.val + e.val.1.val} : Finset (Fin p → F2))
        simp only [Finset.card_singleton] at h
        omega

end Grassmann.BilinearForms
