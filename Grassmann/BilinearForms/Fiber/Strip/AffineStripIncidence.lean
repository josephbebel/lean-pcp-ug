import Grassmann.BilinearForms.PartitionRank.Spectrum
import Grassmann.BilinearForms.RankOne.Reindex
import Grassmann.BilinearForms.Fiber.BinaryOuterProduct

/-! Uniform incidence of the three partition-rank-one cuts with an affine strip. -/

noncomputable section

namespace Grassmann.BilinearForms.AffineStrips

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- The semantic strip `a tensor Q tensor R + P tensor b tensor R`. -/
def tensorStrip {p q r : ℕ} (a : Fin p → F2) (b : Fin q → F2) :
    Submodule F2 (TensorSpace p q r) where
  carrier := {A | ∃ B D, A = tensorOfU a B + tensorOfV b D}
  zero_mem' := ⟨0, 0, by ext i j k; simp [tensorOfU, tensorOfV]⟩
  add_mem' := by
    rintro A A' ⟨B, D, rfl⟩ ⟨B', D', rfl⟩
    refine ⟨B + B', D + D', ?_⟩
    ext i j k
    simp [tensorOfU, tensorOfV]
    ring
  smul_mem' := by
    rintro c A ⟨B, D, rfl⟩
    refine ⟨c • B, c • D, ?_⟩
    ext i j k
    simp [tensorOfU, tensorOfV]
    ring

/-- Projection along the chosen nonzero vector, using a pivot coordinate. -/
def vectorQuotient {n : ℕ} (a : Fin n → F2) (i : Fin n) :
    (Fin n → F2) →ₗ[F2] (Fin n → F2) where
  toFun u h := u h - a h * u i
  map_add' u v := by ext h; simp; ring
  map_smul' c u := by ext h; simp; ring

/-- Columnwise quotient of a matrix by a fixed vector. -/
def cofactorQuotient {q r : ℕ} (b : Fin q → F2) (j : Fin q) :
    MatrixSpace q r →ₗ[F2] (Fin q × Fin r → F2) where
  toFun B x := B x.1 x.2 - b x.1 * B j x.2
  map_add' B D := by ext x; simp; ring
  map_smul' c B := by ext x; simp; ring

/-- Quotient of the matrix factor by its row-and-column strip. -/
def matrixStripQuotient {p q : ℕ} (a : Fin p → F2) (b : Fin q → F2)
    (i : Fin p) (j : Fin q) :
    MatrixSpace p q →ₗ[F2] (Fin p × Fin q → F2) where
  toFun B x := B x.1 x.2 - a x.1 * B i x.2 - b x.2 * B x.1 j +
    a x.1 * b x.2 * B i j
  map_add' B D := by ext x; simp; ring
  map_smul' c B := by ext x; simp; ring

/-- The actual coordinate map to `(P/a) tensor (Q/b) tensor R`. -/
def stripQuotient {p q r : ℕ} (a : Fin p → F2) (b : Fin q → F2)
    (i : Fin p) (j : Fin q) : TensorSpace p q r →ₗ[F2] TensorSpace p q r where
  toFun A h k l := A h k l - a h * A i k l - b k * A h j l +
    a h * b k * A i j l
  map_add' A B := by ext h k l; simp; ring
  map_smul' c A := by ext h k l; simp; ring

/-- The strip is exactly the kernel of the double quotient, even at an arbitrary offset. -/
theorem stripQuotient_eq_zero_iff {p q r : ℕ}
    (a : Fin p → F2) (b : Fin q → F2) (i : Fin p) (j : Fin q)
    (hai : a i = 1) (hbj : b j = 1) (A : TensorSpace p q r) :
    stripQuotient a b i j A = 0 ↔ A ∈ tensorStrip a b := by
  constructor
  · intro hA
    refine ⟨(fun k l => A i k l), (fun h l => A h j l - a h * A i j l), ?_⟩
    ext h k l
    have he := congrFun (congrFun (congrFun hA h) k) l
    change A h k l - a h * A i k l - b k * A h j l +
      a h * b k * A i j l = 0 at he
    change A h k l = a h * A i k l + b k * (A h j l - a h * A i j l)
    linear_combination he
  · rintro ⟨B, D, rfl⟩
    ext h k l
    simp [stripQuotient, tensorOfU, tensorOfV, hai, hbj]
    ring

/-- A vector quotient fiber has at most two lifts, recorded by its pivot. -/
theorem card_ker_vectorQuotient_le {p : ℕ} (a : Fin p → F2) (i : Fin p) :
    Fintype.card (LinearMap.ker (vectorQuotient a i)) ≤ 2 := by
  have hinj : Function.Injective (fun u : LinearMap.ker (vectorQuotient a i) => u.1 i) := by
    intro u v huv
    apply Subtype.ext
    funext h
    have hu := congrFun u.2 h
    have hv := congrFun v.2 h
    change u.1 h - a h * u.1 i = 0 at hu
    change v.1 h - a h * v.1 i = 0 at hv
    change u.1 i = v.1 i at huv
    rw [huv] at hu
    linear_combination hu - hv
  have hc := Fintype.card_le_of_injective _ hinj
  norm_num [F2, ZMod.card] at hc ⊢
  exact hc

/-- A columnwise quotient fiber is determined by one row of r bits. -/
theorem card_ker_cofactorQuotient_le {q r : ℕ} (b : Fin q → F2) (j : Fin q) :
    Fintype.card (LinearMap.ker (cofactorQuotient (r := r) b j)) ≤ 2 ^ r := by
  have hinj : Function.Injective
      (fun B : LinearMap.ker (cofactorQuotient (r := r) b j) => B.1 j) := by
    intro B D hBD
    apply Subtype.ext
    ext h k
    have hB := congrFun B.2 (h, k)
    have hD := congrFun D.2 (h, k)
    change B.1 h k - b h * B.1 j k = 0 at hB
    change D.1 h k - b h * D.1 j k = 0 at hD
    have he := congrFun hBD k
    change B.1 j k = D.1 j k at he
    rw [he] at hB
    linear_combination hB - hD
  have hc := Fintype.card_le_of_injective _ hinj
  norm_num [Fintype.card_fun, F2, ZMod.card] at hc ⊢
  exact hc

/-- A matrix quotient fiber is determined by one row and its remaining column. -/
theorem card_ker_matrixStripQuotient_le {p q : ℕ}
    (a : Fin p → F2) (b : Fin q → F2) (i : Fin p) (j : Fin q) :
    Fintype.card (LinearMap.ker (matrixStripQuotient a b i j)) ≤ 2 ^ (p + q - 1) := by
  let record := fun B : LinearMap.ker (matrixStripQuotient a b i j) =>
    (B.1 i, fun h : {h : Fin p // h ≠ i} => B.1 h.1 j)
  have hinj : Function.Injective record := by
    intro B D hBD
    have hrow := congrArg Prod.fst hBD
    change B.1 i = D.1 i at hrow
    have hcol : ∀ h, B.1 h j = D.1 h j := by
      intro h
      by_cases hh : h = i
      · subst h
        exact congrFun hrow j
      · exact congrFun (congrArg Prod.snd hBD) ⟨h, hh⟩
    apply Subtype.ext
    ext h k
    have hB := congrFun B.2 (h, k)
    have hD := congrFun D.2 (h, k)
    change B.1 h k - a h * B.1 i k - b k * B.1 h j + a h * b k * B.1 i j = 0 at hB
    change D.1 h k - a h * D.1 i k - b k * D.1 h j + a h * b k * D.1 i j = 0 at hD
    rw [congrFun hrow k, hcol h, hcol i] at hB
    linear_combination hB - hD
  apply le_trans (Fintype.card_le_of_injective record hinj)
  have haway : Fintype.card {h : Fin p // h ≠ i} = p - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  have hp : 0 < p := Fin.pos i
  have hexp : q + (p - 1) = p + q - 1 := by omega
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, F2, ZMod.card, haway]
  rw [← pow_add, hexp]

/-- The first-cut count in Lemma 5.1, with arbitrary affine quotient target. -/
theorem affineStrip_firstCut_card_le {p q r : ℕ}
    (a : Fin p → F2) (b : Fin q → F2) (i : Fin p) (j : Fin q)
    (hai : a i = 1) (hbj : b j = 1) (C : TensorSpace p q r) :
    Fintype.card {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧
      ∃ u B, A = tensorOfU u B} ≤ 2 ^ (q * r) + 2 ^ (p + r) := by
  let L := vectorQuotient a i
  let M := cofactorQuotient (r := r) b j
  let C' : Matrix (Fin p) (Fin q × Fin r) F2 :=
    fun h x => stripQuotient a b i j C h x.1 x.2
  have hfactor (u : Fin p → F2) (B : MatrixSpace q r) :
      (fun h (x : Fin q × Fin r) => stripQuotient a b i j (tensorOfU u B) h x.1 x.2) =
        Matrix.vecMulVec (L u) (M B) := by
    ext h x
    change u h * B x.1 x.2 - a h * (u i * B x.1 x.2) -
      b x.1 * (u h * B j x.2) + a h * b x.1 * (u i * B j x.2) =
        (u h - a h * u i) * (B x.1 x.2 - b x.1 * B j x.2)
    ring
  let encode : {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧
      ∃ u B, A = tensorOfU u B} →
      {A : TensorSpace p q r // ∃ u B,
        A = tensorOfU u B ∧ Matrix.vecMulVec (L u) (M B) = C'} := fun A => by
    refine ⟨A.1, ?_⟩
    obtain ⟨u, B, hA⟩ := A.2.2
    refine ⟨u, B, hA, ?_⟩
    have hQ := (stripQuotient_eq_zero_iff a b i j hai hbj (A.1 - C)).mpr A.2.1
    rw [map_sub, sub_eq_zero] at hQ
    rw [← hfactor, ← hA]
    ext h x
    exact congrFun (congrFun (congrFun hQ h) x.1) x.2
  have hinj : Function.Injective encode := by
    intro A B h
    have he : (encode A).1 = (encode B).1 := congrArg Subtype.val h
    exact Subtype.ext he
  have hcard := Fintype.card_le_of_injective encode hinj
  apply hcard.trans
  by_cases hC : C' = 0
  · have hz (B : MatrixSpace q r) : tensorOfU (0 : Fin p → F2) B = tensorOfU 0 0 := by
      ext h k l
      simp [tensorOfU]
    have hbound := outerFiber_zero_card_le L M (tensorOfU (p := p) (r := q) (q := r)) hz
    rw [hC]
    simp only [← Nat.card_eq_fintype_card] at hbound ⊢
    apply hbound.trans
    have hkL := card_ker_vectorQuotient_le a i
    have hkM := card_ker_cofactorQuotient_le (r := r) b j
    simp only [← Nat.card_eq_fintype_card] at hkL hkM
    have hP : Nat.card (Fin p → F2) = 2 ^ p := by simp [F2]
    have hQ : Nat.card (MatrixSpace q r) = 2 ^ (q * r) := by
      simp [MatrixSpace, Matrix, F2, ← pow_mul, Nat.mul_comm]
    rw [hP, hQ]
    calc
      (Nat.card L.ker - 1) * 2 ^ (q * r) + 2 ^ p * Nat.card M.ker ≤
          1 * 2 ^ (q * r) + 2 ^ p * 2 ^ r :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by change Nat.card (vectorQuotient a i).ker - 1 ≤ 1; omega))
          (Nat.mul_le_mul_left _ hkM)
      _ = 2 ^ (q * r) + 2 ^ (p + r) := by rw [one_mul, pow_add]
  · have hbound := outerFiber_card_le_of_ne_zero L M
      (tensorOfU (p := p) (r := q) (q := r)) C' hC
    simp only [← Nat.card_eq_fintype_card] at hbound ⊢
    apply hbound.trans
    have hkL := card_ker_vectorQuotient_le a i
    have hkM := card_ker_cofactorQuotient_le (r := r) b j
    simp only [← Nat.card_eq_fintype_card] at hkL hkM
    have hp : 1 ≤ p := Fin.pos i
    have hpow : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ (1 : ℕ) := by norm_num
           _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    calc
      Nat.card L.ker * Nat.card M.ker ≤ 2 * 2 ^ r := Nat.mul_le_mul hkL hkM
      _ ≤ 2 ^ p * 2 ^ r := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (p + r) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (q * r) + 2 ^ (p + r) := Nat.le_add_left _ _

/-- The second-cut count follows by exchanging the first two actual tensor coordinates. -/
theorem affineStrip_secondCut_card_le {p q r : ℕ}
    (a : Fin p → F2) (b : Fin q → F2) (i : Fin p) (j : Fin q)
    (hai : a i = 1) (hbj : b j = 1) (C : TensorSpace p q r) :
    Fintype.card {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧
      ∃ v B, A = tensorOfV v B} ≤ 2 ^ (p * r) + 2 ^ (q + r) := by
  let C' : TensorSpace q p r := fun k h l => C h k l
  let encode : {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧
      ∃ v B, A = tensorOfV v B} →
      {A : TensorSpace q p r // A - C' ∈ tensorStrip b a ∧
        ∃ v B, A = tensorOfU v B} := fun A => by
    refine ⟨(fun k h l => A.1 h k l), ?_, ?_⟩
    · obtain ⟨B, D, hA⟩ := A.2.1
      refine ⟨D, B, ?_⟩
      ext k h l
      have he := congrFun (congrFun (congrFun hA h) k) l
      change A.1 h k l - C h k l = a h * B k l + b k * D h l at he
      change A.1 h k l - C h k l = b k * D h l + a h * B k l
      rw [he, add_comm]
    · obtain ⟨v, B, hA⟩ := A.2.2
      refine ⟨v, B, ?_⟩
      ext k h l
      exact congrFun (congrFun (congrFun hA h) k) l
  have hinj : Function.Injective encode := by
    intro A B hAB
    apply Subtype.ext
    ext h k l
    exact congrFun (congrFun (congrFun (congrArg Subtype.val hAB) k) h) l
  have hc := Fintype.card_le_of_injective encode hinj
  have hf := affineStrip_firstCut_card_le b a j i hbj hai C'
  simp only [← Nat.card_eq_fintype_card] at hc hf ⊢
  exact hc.trans hf

/-- The third-cut count uses the matrix-strip lift count and an unchanged last factor. -/
theorem affineStrip_thirdCut_card_le {p q r : ℕ}
    (a : Fin p → F2) (b : Fin q → F2) (i : Fin p) (j : Fin q)
    (hai : a i = 1) (hbj : b j = 1) (C : TensorSpace p q r) :
    Fintype.card {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧
      ∃ w B, A = tensorOfW w B} ≤ 2 ^ (p + q + r - 1) := by
  let L := matrixStripQuotient a b i j
  let M := LinearMap.id (R := F2) (M := Fin r → F2)
  let C' : Matrix (Fin p × Fin q) (Fin r) F2 :=
    fun x l => stripQuotient a b i j C x.1 x.2 l
  have hfactor (B : MatrixSpace p q) (w : Fin r → F2) :
      (fun (x : Fin p × Fin q) l => stripQuotient a b i j (tensorOfW w B) x.1 x.2 l) =
        Matrix.vecMulVec (L B) (M w) := by
    ext x l
    change w l * B x.1 x.2 - a x.1 * (w l * B i x.2) -
      b x.2 * (w l * B x.1 j) + a x.1 * b x.2 * (w l * B i j) =
        (B x.1 x.2 - a x.1 * B i x.2 - b x.2 * B x.1 j +
          a x.1 * b x.2 * B i j) * w l
    ring
  let encode : {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧
      ∃ w B, A = tensorOfW w B} →
      {A : TensorSpace p q r // ∃ B w,
        A = tensorOfW w B ∧ Matrix.vecMulVec (L B) (M w) = C'} := fun A => by
    refine ⟨A.1, ?_⟩
    obtain ⟨w, B, hA⟩ := A.2.2
    refine ⟨B, w, hA, ?_⟩
    have hQ := (stripQuotient_eq_zero_iff a b i j hai hbj (A.1 - C)).mpr A.2.1
    rw [map_sub, sub_eq_zero] at hQ
    rw [← hfactor, ← hA]
    ext x l
    exact congrFun (congrFun (congrFun hQ x.1) x.2) l
  have hinj : Function.Injective encode := by
    intro A B hAB
    have he : (encode A).1 = (encode B).1 := congrArg Subtype.val hAB
    exact Subtype.ext he
  have hc := Fintype.card_le_of_injective encode hinj
  apply hc.trans
  have hkL := card_ker_matrixStripQuotient_le a b i j
  simp only [← Nat.card_eq_fintype_card] at hkL
  have hp : 0 < p := Fin.pos i
  by_cases hC : C' = 0
  · have hz (B : MatrixSpace p q) : tensorOfW (0 : Fin r → F2) B = tensorOfW 0 0 := by
      ext h k l
      simp [tensorOfW]
    have hbound := outerFiber_zero_card_le_of_injective L M (fun _ _ h => h)
      (fun B w => tensorOfW w B) hz
    rw [hC]
    simp only [← Nat.card_eq_fintype_card] at hbound ⊢
    apply hbound.trans
    have hR : Nat.card (Fin r → F2) = 2 ^ r := by simp [F2]
    rw [hR]
    calc
      Nat.card L.ker * 2 ^ r ≤ 2 ^ (p + q - 1) * 2 ^ r := Nat.mul_le_mul_right _ hkL
      _ = 2 ^ (p + q + r - 1) := by rw [← pow_add]; congr 1; omega
  · have hbound := outerFiber_card_le_of_ne_zero L M (fun B w => tensorOfW w B) C' hC
    simp only [← Nat.card_eq_fintype_card] at hbound ⊢
    apply hbound.trans
    have hM : Nat.card M.ker = 1 := by simp [M]
    rw [hM, mul_one]
    exact hkL.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- Lemma 5.1, retaining the arbitrary affine offset and all three cuts. -/
theorem affineStrip_rankOne_card_le {p q r : ℕ}
    (a : Fin p → F2) (ha : a ≠ 0) (b : Fin q → F2) (hb : b ≠ 0)
    (C : TensorSpace p q r) :
    Fintype.card {A : TensorSpace p q r //
      A - C ∈ tensorStrip a b ∧ IsPartitionRankAtMostOne A} ≤
      2 ^ (q * r) + 2 ^ (p + r) + 2 ^ (p * r) + 2 ^ (q + r) +
        2 ^ (p + q + r - 1) := by
  obtain ⟨i, hai⟩ := exists_apply_eq_one_of_ne_zero ha
  obtain ⟨j, hbj⟩ := exists_apply_eq_one_of_ne_zero hb
  have hcoset (A : TensorSpace p q r) :
      A - C ∈ tensorStrip a b ↔ stripQuotient a b i j A = stripQuotient a b i j C := by
    rw [← stripQuotient_eq_zero_iff a b i j hai hbj, map_sub, sub_eq_zero]
  let U := {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧ ∃ u B, A = tensorOfU u B}
  let V := {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧ ∃ v B, A = tensorOfV v B}
  let W := {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧ ∃ w B, A = tensorOfW w B}
  let Z := {A : TensorSpace p q r // A - C ∈ tensorStrip a b ∧ IsPartitionRankAtMostOne A}
  let : Fintype U := Fintype.ofFinite U
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofFinite W
  let : Fintype Z := Fintype.ofFinite Z
  let cover : U ⊕ (V ⊕ W) → Z := fun x => match x with
    | Sum.inl A => ⟨A.1, A.2.1, Or.inl A.2.2⟩
    | Sum.inr (Sum.inl A) => ⟨A.1, A.2.1, Or.inr (Or.inl A.2.2)⟩
    | Sum.inr (Sum.inr A) => ⟨A.1, A.2.1, Or.inr (Or.inr A.2.2)⟩
  have hsurj : Function.Surjective cover := by
    rintro ⟨A, hA, hpart⟩
    rcases hpart with hU | hV | hW
    · exact ⟨Sum.inl ⟨A, hA, hU⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨A, hA, hV⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨A, hA, hW⟩), rfl⟩
  have hc := Fintype.card_le_of_surjective cover hsurj
  rw [Fintype.card_sum, Fintype.card_sum] at hc
  have hU := affineStrip_firstCut_card_le a b i j hai hbj C
  have hV := affineStrip_secondCut_card_le a b i j hai hbj C
  have hW := affineStrip_thirdCut_card_le a b i j hai hbj C
  simp only [← Nat.card_eq_fintype_card] at hc hU hV hW ⊢
  dsimp only [U, V, W, Z] at hc
  omega

/-- Exact strip size, from its unique row plus residual-column coordinates. -/
theorem card_tensorStrip {p q r : ℕ}
    (a : Fin p → F2) (ha : a ≠ 0) (b : Fin q → F2) (hb : b ≠ 0) :
    Fintype.card (tensorStrip (r := r) a b) = 2 ^ ((p + q - 1) * r) := by
  obtain ⟨i, hai⟩ := exists_apply_eq_one_of_ne_zero ha
  obtain ⟨j, hbj⟩ := exists_apply_eq_one_of_ne_zero hb
  let Data := MatrixSpace q r × ({h : Fin p // h ≠ i} → Fin r → F2)
  let encode : tensorStrip (r := r) a b → Data := fun A =>
    (A.1 i, fun h l => A.1 h.1 j l - a h.1 * A.1 i j l)
  let decode : Data → tensorStrip (r := r) a b := fun d =>
    ⟨tensorOfU a d.1 + tensorOfV b (fun h l => if hh : h = i then 0 else d.2 ⟨h, hh⟩ l),
      ⟨d.1, (fun h l => if hh : h = i then 0 else d.2 ⟨h, hh⟩ l), rfl⟩⟩
  have hleft : Function.LeftInverse decode encode := by
    intro A
    apply Subtype.ext
    ext h k l
    have hQ := (stripQuotient_eq_zero_iff a b i j hai hbj A.1).mpr A.2
    have he := congrFun (congrFun (congrFun hQ h) k) l
    change A.1 h k l - a h * A.1 i k l - b k * A.1 h j l +
      a h * b k * A.1 i j l = 0 at he
    by_cases hh : h = i
    · subst h
      simp [decode, encode, tensorOfU, tensorOfV, hai]
    · change a h * A.1 i k l + b k * (if hh' : h = i then 0 else
        (A.1 h j l - a h * A.1 i j l)) = A.1 h k l
      rw [dite_eq_right hh]
      linear_combination -he
  have hright : Function.RightInverse decode encode := by
    rintro ⟨B, D⟩
    apply Prod.ext
    · ext k l
      simp [encode, decode, tensorOfU, tensorOfV, hai]
    · ext h l
      simp [encode, decode, tensorOfU, tensorOfV, hai, hbj, h.2]
  let e : tensorStrip (r := r) a b ≃ Data :=
    ⟨encode, decode, hleft, hright⟩
  have haway : Fintype.card {h : Fin p // h ≠ i} = p - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  have hp : 0 < p := Fin.pos i
  have hexp : q * r + (p - 1) * r = (p + q - 1) * r := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [Fintype.card_congr e]
  simp only [← Nat.card_eq_fintype_card] at haway ⊢
  change Nat.card ((Fin q → Fin r → F2) × ({h : Fin p // h ≠ i} → Fin r → F2)) = _
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, haway]
  norm_num [F2]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  nlinarith [hexp]

end Grassmann.BilinearForms.AffineStrips
