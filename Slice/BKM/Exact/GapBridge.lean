import Slice.BKM.Exact.Triangle
import Slice.BKM.Gap.MainTheorem

/-!
# The disjoint-derivative comparison in the vocabulary of `Slice.BKM.Exact`

The appendix of `Slice.BKM.Exact.SpectralGap` needs a comparison between the disjoint-derivative
energy and the triangle energy of a function on the BKM (Braverman–Khot–Minzer) multislice, with
constant `16`. After unfolding `Slice.BKM.Gap.triangleIdentity` and
`Slice.BKM.Gap.innerProd_disjointTranspositionOp_eq_quarter_avg_sq`, this is the theorem
`Slice.BKM.Gap.innerProd_walkOp_add_half_ge_disjointTranspositionOp`. The two developments use
different types:

* `Slice.BKM.Exact` works with `LongCodePoint 3 (wordLen n) = Fin (6n) → ZMod 3` and the `Finset`s
  `multislice n` and `triangleSet n`;
* `Slice.BKM.Gap` works with the subtype `Slice.BKM.Gap.MultiSlice n` and
  `Slice.BKM.Gap.Triangle n`.

`ZMod 3` reduces to `Fin 3` and `wordLen n` to `6 * n`, so the vertex types agree definitionally.
This file proves the `Finset`-versus-subtype identities for averages, vertices, triangles and the
two energies, and states the comparison over `Slice.BKM.Exact`'s objects as
`gap_disjointDeriv_le_triangle_energy`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace Slice.BKM.Exact

open UniqueGames
open scoped BigOperators

/-! ## Generic `avgOn`-to-`avg` transport -/

/-- A uniform average over a `Finset` is the uniform average over its coercion to a subtype. -/
lemma avgOn_eq_avg_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    Probability.avgOn s f = Probability.avg (fun x : {x : α // x ∈ s} => f x.1) := by
  classical
  have hcard : Fintype.card {x : α // x ∈ s} = s.card := Fintype.card_coe _
  have hsum : (∑ x ∈ s, f x) = ∑ x : {x : α // x ∈ s}, f x.1 := by
    apply Finset.sum_subtype
    intro x
    rfl
  unfold Probability.avgOn Probability.avg
  rw [hcard, hsum]
  by_cases h : s.card = 0
  · simp [h]
  · simp [h]

/-! ## Vertices -/

/-- A `Slice.BKM.Gap` vertex is a `Slice.BKM.Exact` word lying in `multislice n`. -/
lemma gapVertex_mem_multislice {n : ℕ} (y : Slice.BKM.Gap.MultiSlice n) :
    (y.1 : LongCodePoint 3 (wordLen n)) ∈ multislice n :=
  mem_multislice.mpr y.2

/-- The vertex types of the two developments are the same subtype. -/
def gapVertexEquiv (n : ℕ) :
    Slice.BKM.Gap.MultiSlice n ≃ {x : LongCodePoint 3 (wordLen n) // x ∈ multislice n} where
  toFun y := ⟨y.1, gapVertex_mem_multislice y⟩
  invFun x := ⟨x.1, mem_multislice.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restriction of a function of `Slice.BKM.Exact` words to the vertices of `Slice.BKM.Gap`. -/
def toGapFun {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ) : Slice.BKM.Gap.MultiSlice n → ℝ :=
  fun y => h y.1

/-- The `Slice.BKM.Exact` vertex average is the `Slice.BKM.Gap` vertex average. -/
lemma avgOn_multislice_eq_avg_gap {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (multislice n) h = Probability.avg (toGapFun h) := by
  classical
  rw [avgOn_eq_avg_subtype]
  exact (Probability.avg_equiv (gapVertexEquiv n)
    (fun x : {x : LongCodePoint 3 (wordLen n) // x ∈ multislice n} => h x.1)).symm

/-! ## The disjoint double-transposition second derivative -/

/-- `Slice.BKM.Gap`'s coordinate action by a transposition is `Slice.BKM.Exact`'s `swapCoords`. -/
lemma coordAct_swap_val {n : ℕ} (i j : Fin (6 * n)) (y : Slice.BKM.Gap.MultiSlice n) :
    ((Slice.BKM.Gap.coordAct n (Equiv.swap i j) y).1 : LongCodePoint 3 (wordLen n)) =
      swapCoords i j (y.1 : LongCodePoint 3 (wordLen n)) := by
  funext m
  change y.1 ((Equiv.swap i j).symm m) = y.1 (Equiv.swap i j m)
  rw [Equiv.symm_swap]

/-- `Slice.BKM.Gap`'s mixed second difference at a disjoint transposition pair is
`Slice.BKM.Exact`'s `disjointSecondDeriv`. -/
lemma mixedDifference_eq_disjointSecondDeriv {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ) (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (y : Slice.BKM.Gap.MultiSlice n) :
    Slice.BKM.Gap.mixedDifference n (Equiv.swap i j) (Equiv.swap k l) (toGapFun h) y =
      disjointSecondDeriv h i j k l (y.1 : LongCodePoint 3 (wordLen n)) := by
  have hcomm := Slice.BKM.Gap.coordAct_disjoint_swap_comm_spectral n y i j k l hij hik hil hjk hjl hkl
  have hlast :
      toGapFun h (Slice.BKM.Gap.coordAct n (Equiv.swap k l)
          (Slice.BKM.Gap.coordAct n (Equiv.swap i j) y)) =
        h (swapCoords i j (swapCoords k l (y.1 : LongCodePoint 3 (wordLen n)))) := by
    rw [← hcomm]
    show h ((Slice.BKM.Gap.coordAct n (Equiv.swap i j)
      (Slice.BKM.Gap.coordAct n (Equiv.swap k l) y)).1) = _
    rw [coordAct_swap_val, coordAct_swap_val]
  show toGapFun h y - toGapFun h (Slice.BKM.Gap.coordAct n (Equiv.swap i j) y)
      - toGapFun h (Slice.BKM.Gap.coordAct n (Equiv.swap k l) y)
      + toGapFun h (Slice.BKM.Gap.coordAct n (Equiv.swap k l)
          (Slice.BKM.Gap.coordAct n (Equiv.swap i j) y)) = _
  rw [hlast]
  unfold disjointSecondDeriv toGapFun
  rw [coordAct_swap_val, coordAct_swap_val]

/-! ## Triangles -/

/-- The edge relations of the two developments are the same predicate. -/
lemma isBkmAdj_iff_isBKMEdge {n : ℕ} (x y : Slice.BKM.Gap.MultiSlice n) :
    IsBkmAdj (x.1 : LongCodePoint 3 (wordLen n)) (y.1 : LongCodePoint 3 (wordLen n)) ↔
      Slice.BKM.Gap.IsBKMEdge n x.1 y.1 := Iff.rfl

/-- Across a `Slice.BKM.Gap` triangle every coordinate takes all three colours. -/
lemma gapTriangle_image_coord_eq_univ {n : ℕ} (C : Slice.BKM.Gap.Triangle n)
    (i : Fin (wordLen n)) :
    (C.1.image (fun y : Slice.BKM.Gap.MultiSlice n => (y.1 : LongCodePoint 3 (wordLen n)))).image
        (fun x => x i) = (Finset.univ : Finset (ZMod 3)) := by
  classical
  have hinj : Set.InjOn (fun y : Slice.BKM.Gap.MultiSlice n => y.1 i) (↑C.1) := by
    intro x hx y hy hxy
    by_contra hne
    exact (Slice.BKM.Gap.isBKMEdge_ne_coord (C.2.2 x hx y hy hne) i) hxy
  refine Finset.eq_univ_of_card _ ?_
  have himg : (C.1.image (fun y : Slice.BKM.Gap.MultiSlice n =>
      (y.1 : LongCodePoint 3 (wordLen n)))).image (fun x => x i) =
      C.1.image (fun y : Slice.BKM.Gap.MultiSlice n => y.1 i) := by
    rw [Finset.image_image]
    rfl
  rw [himg, Finset.card_image_iff.mpr hinj, C.2.1]
  simp

/-- A `Slice.BKM.Gap` triangle, transported to a `Finset` of `Slice.BKM.Exact` words. -/
def gapTriangleToExact {n : ℕ} (C : Slice.BKM.Gap.Triangle n) :
    Finset (LongCodePoint 3 (wordLen n)) :=
  C.1.image (fun y : Slice.BKM.Gap.MultiSlice n => (y.1 : LongCodePoint 3 (wordLen n)))

lemma gapTriangleToExact_mem {n : ℕ} (C : Slice.BKM.Gap.Triangle n) :
    gapTriangleToExact C ∈ triangleSet n := by
  classical
  rw [mem_triangleSet]
  have hinjval : Function.Injective
      (fun y : Slice.BKM.Gap.MultiSlice n => (y.1 : LongCodePoint 3 (wordLen n))) :=
    fun a b hab => Subtype.ext hab
  refine ⟨?_, ?_, ?_⟩
  · have hc : (gapTriangleToExact C).card = C.1.card :=
      Finset.card_image_of_injective _ hinjval
    rw [hc, C.2.1]
  · intro i
    exact gapTriangle_image_coord_eq_univ C i
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    have hne : x' ≠ y' := fun hEq => hxy (by rw [hEq])
    exact C.2.2 x' hx' y' hy' hne


/-- Every word in a `Slice.BKM.Exact` triangle lies in the multislice. -/
lemma mem_multislice_of_mem_triangleSet {n : ℕ}
    {D : Finset (LongCodePoint 3 (wordLen n))} (hD : D ∈ triangleSet n)
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ D) : x ∈ multislice n := by
  classical
  rw [mem_triangleSet] at hD
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ D, y ≠ x := by
    by_contra hcon
    push Not at hcon
    have hsub : D ⊆ {x} := fun z hz => Finset.mem_singleton.mpr (hcon z hz)
    have hle := Finset.card_le_card hsub
    rw [hD.1] at hle
    simp at hle
  exact isBkmAdj_mem_multislice_left (hD.2.2 x hx y hy (Ne.symm hyx))

/-- The `Slice.BKM.Gap` vertices of a `Slice.BKM.Exact` triangle. -/
def exactTriangleToGap {n : ℕ} (D : Finset (LongCodePoint 3 (wordLen n))) :
    Finset (Slice.BKM.Gap.MultiSlice n) := by
  classical
  exact Finset.univ.filter (fun y : Slice.BKM.Gap.MultiSlice n =>
    (y.1 : LongCodePoint 3 (wordLen n)) ∈ D)

lemma mem_exactTriangleToGap {n : ℕ} {D : Finset (LongCodePoint 3 (wordLen n))}
    {y : Slice.BKM.Gap.MultiSlice n} :
    y ∈ exactTriangleToGap D ↔ (y.1 : LongCodePoint 3 (wordLen n)) ∈ D := by
  classical
  simp [exactTriangleToGap]

/-- Transporting a `Slice.BKM.Exact` triangle to `Slice.BKM.Gap` and back recovers it. -/
lemma image_exactTriangleToGap {n : ℕ} {D : Finset (LongCodePoint 3 (wordLen n))}
    (hD : D ∈ triangleSet n) :
    (exactTriangleToGap D).image
      (fun y : Slice.BKM.Gap.MultiSlice n => (y.1 : LongCodePoint 3 (wordLen n))) = D := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact mem_exactTriangleToGap.mp hy
  · intro hx
    refine Finset.mem_image.mpr ⟨⟨x, mem_multislice.mp (mem_multislice_of_mem_triangleSet hD hx)⟩,
      ?_, rfl⟩
    exact mem_exactTriangleToGap.mpr hx

lemma card_exactTriangleToGap {n : ℕ} {D : Finset (LongCodePoint 3 (wordLen n))}
    (hD : D ∈ triangleSet n) : (exactTriangleToGap D).card = 3 := by
  classical
  have hinjval : Function.Injective
      (fun y : Slice.BKM.Gap.MultiSlice n => (y.1 : LongCodePoint 3 (wordLen n))) :=
    fun a b hab => Subtype.ext hab
  have hc := Finset.card_image_of_injective (exactTriangleToGap D) hinjval
  rw [image_exactTriangleToGap hD] at hc
  rw [← hc]
  exact (mem_triangleSet.mp hD).1

lemma isBKMEdge_of_mem_exactTriangleToGap {n : ℕ}
    {D : Finset (LongCodePoint 3 (wordLen n))} (hD : D ∈ triangleSet n)
    {x y : Slice.BKM.Gap.MultiSlice n} (hx : x ∈ exactTriangleToGap D)
    (hy : y ∈ exactTriangleToGap D) (hxy : x ≠ y) :
    Slice.BKM.Gap.IsBKMEdge n x.1 y.1 := by
  have hne : (x.1 : LongCodePoint 3 (wordLen n)) ≠ y.1 := fun hEq => hxy (Subtype.ext hEq)
  exact (mem_triangleSet.mp hD).2.2 x.1 (mem_exactTriangleToGap.mp hx)
    y.1 (mem_exactTriangleToGap.mp hy) hne

/-- The triangles of the two developments are in bijection. -/
def gapTriangleEquiv (n : ℕ) :
    Slice.BKM.Gap.Triangle n ≃ {D : Finset (LongCodePoint 3 (wordLen n)) // D ∈ triangleSet n} where
  toFun C := ⟨gapTriangleToExact C, gapTriangleToExact_mem C⟩
  invFun D := ⟨exactTriangleToGap D.1, card_exactTriangleToGap D.2,
    fun x hx y hy hxy => isBKMEdge_of_mem_exactTriangleToGap D.2 hx hy hxy⟩
  left_inv C := by
    classical
    apply Subtype.ext
    ext y
    rw [mem_exactTriangleToGap]
    constructor
    · intro hy
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
      exact (Subtype.ext hzy : z = y) ▸ hz
    · intro hy
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  right_inv D := by
    apply Subtype.ext
    exact image_exactTriangleToGap D.2

/-! ## Transporting the two energies -/

/-- The triangle-incidence operators of the two developments agree. -/
lemma B_gapTriangleToExact {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ)
    (C : Slice.BKM.Gap.Triangle n) :
    B n h (gapTriangleToExact C) = Slice.BKM.Gap.triangleIncidence n (toGapFun h) C := by
  classical
  have hinjval : ∀ a ∈ C.1, ∀ b ∈ C.1,
      (a.1 : LongCodePoint 3 (wordLen n)) = b.1 → a = b :=
    fun a _ b _ hab => Subtype.ext hab
  exact Finset.sum_image hinjval

/-- The `Slice.BKM.Exact` triangle average is the `Slice.BKM.Gap` triangle average. -/
lemma avgOn_triangleSet_eq_avg_gap {n : ℕ}
    (F : Finset (LongCodePoint 3 (wordLen n)) → ℝ) :
    Probability.avgOn (triangleSet n) F =
      Probability.avg (fun C : Slice.BKM.Gap.Triangle n => F (gapTriangleToExact C)) := by
  classical
  rw [avgOn_eq_avg_subtype]
  exact (Probability.avg_equiv (gapTriangleEquiv n)
    (fun D : {D : Finset (LongCodePoint 3 (wordLen n)) // D ∈ triangleSet n} => F D.1)).symm

/-- The disjoint-derivative energy at a fixed transposition pair, transported. -/
lemma avgOn_disjointSecondDeriv_sq_eq_avg_gap {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ) (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Probability.avgOn (multislice n) (fun x => (disjointSecondDeriv h i j k l x) ^ 2) =
      Probability.avg (fun y : Slice.BKM.Gap.MultiSlice n =>
        (Slice.BKM.Gap.mixedDifference n (Equiv.swap i j) (Equiv.swap k l) (toGapFun h) y) ^ 2) := by
  rw [avgOn_multislice_eq_avg_gap]
  apply congrArg Probability.avg
  funext y
  rw [mixedDifference_eq_disjointSecondDeriv h i j k l hij hik hil hjk hjl hkl y]
  rfl

/-- **The appendix comparison.**

For `n ≥ 2` and `h` a function of words, the average over ordered disjoint transposition pairs
`p` (`Slice.BKM.Gap.DisjointTransPair`) of the disjoint-derivative energy
`E_{x ∈ multislice n}[(disjointSecondDeriv h p x)²]` is at most
`16 · E_{D ∈ triangleSet n}[(B n h D)²]`. It follows from
`Slice.BKM.Gap.innerProd_walkOp_add_half_ge_disjointTranspositionOp_of_forall`, the triangle
identity `Slice.BKM.Gap.triangleIdentity` (`⟨h, Th⟩ + ⟨h, h⟩/2 = E_C[(Bh)(C)²]/6`) and
`Slice.BKM.Gap.innerProd_disjointTranspositionOp_eq_quarter_avg_sq`. -/
theorem gap_disjointDeriv_le_triangle_energy (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avg (fun p : Slice.BKM.Gap.DisjointTransPair (6 * n) =>
        Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 x) ^ 2))
      ≤ 16 * Probability.avgOn (triangleSet n) (fun D => (B n h D) ^ 2) := by
  classical
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  set g : Slice.BKM.Gap.MultiSlice n → ℝ := toGapFun h with hg
  have hcmp := Slice.BKM.Gap.innerProd_walkOp_add_half_ge_disjointTranspositionOp_of_forall n hn g
  rw [Slice.BKM.Gap.triangleIdentity n hn1 g,
    Slice.BKM.Gap.innerProd_disjointTranspositionOp_eq_quarter_avg_sq] at hcmp
  have hleft :
      Probability.avg (fun p : Slice.BKM.Gap.DisjointTransPair (6 * n) =>
          Probability.avgOn (multislice n) (fun x =>
            (disjointSecondDeriv h p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 x) ^ 2)) =
        Probability.avg (fun p : Slice.BKM.Gap.DisjointTransPair (6 * n) =>
          Probability.avg (fun y : Slice.BKM.Gap.MultiSlice n =>
            (Slice.BKM.Gap.mixedDifference n (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) g y) ^ 2)) := by
    apply congrArg Probability.avg
    funext p
    obtain ⟨hij, hkl, hik, hil, hjk, hjl⟩ := p.property
    exact avgOn_disjointSecondDeriv_sq_eq_avg_gap h _ _ _ _ hij hik hil hjk hjl hkl
  have hright :
      Probability.avgOn (triangleSet n) (fun D => (B n h D) ^ 2) =
        Probability.avg (fun C : Slice.BKM.Gap.Triangle n =>
          (Slice.BKM.Gap.triangleIncidence n g C) ^ 2) := by
    rw [avgOn_triangleSet_eq_avg_gap (fun D => (B n h D) ^ 2)]
    apply congrArg Probability.avg
    funext C
    rw [B_gapTriangleToExact h C]
  rw [hleft, hright]
  linarith [hcmp]

end Slice.BKM.Exact
