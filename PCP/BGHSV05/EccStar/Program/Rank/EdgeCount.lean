import PCP.BGHSV05.EccStar.Program.Rank.EdgeRegion

/-! An exact compact count of the strong-expander edge prefix. -/

namespace PCP.BGHSV05

open Codes.Spielman PCP.DinurReingold
open scoped Classical BigOperators

noncomputable section

attribute [local instance] affineInequalityDecidable

def affineRowQuotients (row : AffineForm) : Finset ℤ :=
  let bound := |row.1| + |row.2.1| + |row.2.2|
  Finset.Icc (-bound) bound

theorem affineQuotient_eq_iff (a q m : ℤ) (hm : 0 < m) :
    q = a / m ↔ 0 ≤ a - q * m ∧ a - q * m < m := by
  constructor
  · rintro rfl
    have h := Int.ediv_mul_add_emod a m
    have h₀ := Int.emod_nonneg a hm.ne'
    have h₁ := Int.emod_lt_of_pos a hm
    omega
  · rintro ⟨h₀, h₁⟩
    have hl : q ≤ a / m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
    have hu : a / m < q + 1 := (Int.ediv_lt_iff_lt_mul hm).mpr (by
      rw [add_mul, one_mul]
      omega)
    omega

theorem affineRowQuotient_mem (row : AffineForm) (x y m : ℤ) (hm : 0 < m)
    (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) :
    affineFormEval row x y / m ∈ affineRowQuotients row := by
  obtain ⟨q, ⟨hl, hu, h₀, h₁⟩, _⟩ :=
    strongAffineRow_quotient row.1 row.2.1 row.2.2 x y m hm hx hy
  unfold affineFormEval
  rw [← (affineQuotient_eq_iff _ _ _ hm).mpr ⟨h₀, h₁⟩]
  exact Finset.mem_Icc.mpr ⟨hl, hu⟩

theorem strongRankCaseDoubleCount_eq_zmod {m : ℕ} [NeZero m] (a b : AffineForm) (qx qy : ℤ)
    (z shift : ZMod 5) (sourceFiber targetFiber : StrongFiber)
    (low high : MGGLift.LVtx m × StrongFiber) :
    strongRankCaseDoubleCount a b m qx qy z.val (strongFiberKey sourceFiber)
      (z + shift).val (strongFiberKey targetFiber) (strongRankVertexDigits low)
      (strongRankVertexDigits high) =
      2 * (((Finset.univ : Finset (ZMod m × ZMod m)).filter (fun xy =>
        strongRankQuotientAccept a b qx qy z shift sourceFiber targetFiber low high xy.1 xy.2)).card : ℤ) := by
  rw [strongRankCaseDoubleCount_eq]
  congr 2
  symm
  apply Finset.card_bij (fun p _ => ((p.1.val : ℤ), (p.2.val : ℤ)))
  · intro p hp
    have hx := ZMod.val_lt p.1
    have hy := ZMod.val_lt p.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    apply Prod.ext
    · apply (zmodFinEquivVal m).injective
      apply Fin.ext
      exact Int.ofNat.inj (congrArg Prod.fst h)
    · apply (zmodFinEquivVal m).injective
      apply Fin.ext
      exact Int.ofNat.inj (congrArg Prod.snd h)
  · intro p hp
    obtain ⟨hbox, htest⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ := (Finset.mem_product.mp hbox).imp
      Finset.mem_Icc.mp Finset.mem_Icc.mp
    let x : ZMod m := (p.1.toNat : ℕ)
    let y : ZMod m := (p.2.toNat : ℕ)
    have hx : (x.val : ℤ) = p.1 := by
      dsimp only [x]
      rw [ZMod.val_cast_of_lt (by omega), Int.toNat_of_nonneg hx₀]
    have hy : (y.val : ℤ) = p.2 := by
      dsimp only [y]
      rw [ZMod.val_cast_of_lt (by omega), Int.toNat_of_nonneg hy₀]
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hx hy⟩
    unfold strongRankQuotientAccept
    rw [hx, hy]
    exact htest

def strongPlanarPrefix {m : ℕ} [NeZero m] (a b : AffineForm)
    (z shift : ZMod 5) (sourceFiber targetFiber : StrongFiber)
    (low high : MGGLift.LVtx m × StrongFiber) (xy : ZMod m × ZMod m) : Prop :=
  let v := strongVertexKey m ((xy.1, xy.2, z), sourceFiber)
  let w := strongVertexKey m (strongAffineAction a b shift (xy.1, xy.2, z), targetFiber)
  v < w ∧ strongEdgeKeyRadix m * v + w < strongEdgeKeyRadix m * strongVertexKey m low +
    strongVertexKey m high

/-- Sum the compact counts for all possible two-coordinate reductions of one fixed
source fiber, third coordinate and increment. -/
def strongRankFixedFibersDoubleCount {m : ℕ} (a b : AffineForm)
    (z shift : ZMod 5) (sourceFiber targetFiber : StrongFiber)
    (low high : MGGLift.LVtx m × StrongFiber) : ℤ :=
  ∑ q ∈ (affineRowQuotients a).product (affineRowQuotients b),
    strongRankCaseDoubleCount a b m q.1 q.2 z.val (strongFiberKey sourceFiber)
      (z + shift).val (strongFiberKey targetFiber) (strongRankVertexDigits low)
      (strongRankVertexDigits high)

theorem strongRankFixedFibersDoubleCount_eq {m : ℕ} [NeZero m] (a b : AffineForm)
    (z shift : ZMod 5) (sourceFiber targetFiber : StrongFiber)
    (low high : MGGLift.LVtx m × StrongFiber) :
    strongRankFixedFibersDoubleCount a b z shift sourceFiber targetFiber low high =
      2 * (((Finset.univ : Finset (ZMod m × ZMod m)).filter
        (strongPlanarPrefix a b z shift sourceFiber targetFiber low high)).card : ℤ) := by
  let src := Finset.univ.filter (strongPlanarPrefix a b z shift sourceFiber targetFiber low high)
  let qs := (affineRowQuotients a).product (affineRowQuotients b)
  let quot := fun xy : ZMod m × ZMod m =>
    (affineFormEval a xy.1.val xy.2.val / (m : ℤ), affineFormEval b xy.1.val xy.2.val / (m : ℤ))
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hf : (src : Set (ZMod m × ZMod m)).MapsTo quot qs := by
    intro xy _
    have hx := ZMod.val_lt xy.1
    have hy := ZMod.val_lt xy.2
    exact Finset.mem_product.mpr ⟨affineRowQuotient_mem a _ _ _ hm
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩, affineRowQuotient_mem b _ _ _ hm
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
  change _ = 2 * (src.card : ℤ)
  rw [Finset.card_eq_sum_card_fiberwise hf, Nat.cast_sum, Finset.mul_sum]
  unfold strongRankFixedFibersDoubleCount
  apply Finset.sum_congr rfl
  intro q _
  rw [strongRankCaseDoubleCount_eq_zmod]
  congr 2
  apply congrArg Finset.card
  ext xy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, src, strongRankQuotientAccept_spec]
  have hx := (affineQuotient_eq_iff (affineFormEval a xy.1.val xy.2.val) q.1 _ hm).symm
  have hy := (affineQuotient_eq_iff (affineFormEval b xy.1.val xy.2.val) q.2 _ hm).symm
  change (_ ∧ strongPlanarPrefix a b z shift sourceFiber targetFiber low high xy) ↔
    (_ ∧ quot xy = q)
  have hh : quot xy = q ↔
      q.1 = affineFormEval a xy.1.val xy.2.val / (m : ℤ) ∧
      q.2 = affineFormEval b xy.1.val xy.2.val / (m : ℤ) := by
    rw [eq_comm, Prod.ext_iff]
  rw [hh, ← hx, ← hy]
  tauto

abbrev StrongRankFixedData := {h : StrongFiber // h ≠ 0} × ZMod 5 × StrongFiber

theorem exists_strongIncrementAffineData (h : {h : StrongFiber // h ≠ 0}) :
    ∃ p : AffineForm × AffineForm × ZMod 5,
      ∀ (m : ℕ) (x : MGGLift.LVtx m × StrongFiber),
        strongIncrementEndpoint m x h = (strongAffineAction p.1 p.2.1 p.2.2 x.1, x.2 + h.val) := by
  obtain ⟨a, b, z, hp⟩ := exists_strongAffineAction_increment h
  exact ⟨(a, b, z), hp⟩

def strongIncrementAffineData (h : {h : StrongFiber // h ≠ 0}) :
    AffineForm × AffineForm × ZMod 5 :=
  Classical.choose (exists_strongIncrementAffineData h)

theorem strongIncrementAffineData_spec (h : {h : StrongFiber // h ≠ 0})
    (m : ℕ) (x : MGGLift.LVtx m × StrongFiber) :
    let p := strongIncrementAffineData h
    strongIncrementEndpoint m x h = (strongAffineAction p.1 p.2.1 p.2.2 x.1, x.2 + h.val) :=
  Classical.choose_spec (exists_strongIncrementAffineData h) m x

/-- The edge prefix is a fixed finite sum of two-coordinate affine region counts.
Only the modulus and the digits of the threshold endpoints vary. -/
def strongRankPrefixDoubleCount {m : ℕ} (low high : MGGLift.LVtx m × StrongFiber) : ℤ :=
  ∑ p : StrongRankFixedData,
    let h := p.1
    let z := p.2.1
    let f := p.2.2
    let a := strongIncrementAffineData h
    strongRankFixedFibersDoubleCount a.1 a.2.1 z a.2.2 f (f + h.val) low high

theorem strongRankPrefixDoubleCount_eq {m : ℕ} [NeZero m]
    (low high : MGGLift.LVtx m × StrongFiber) :
    strongRankPrefixDoubleCount low high =
      2 * (strongIncrementEdgePrefix m
        (strongEdgeKeyRadix m * strongVertexKey m low + strongVertexKey m high) : ℤ) := by
  let allowed (p : StrongRankFixedData) (xy : ZMod m × ZMod m) : Prop :=
    let a := strongIncrementAffineData p.1
    strongPlanarPrefix a.1 a.2.1 p.2.1 a.2.2 p.2.2 (p.2.2 + p.1.val) low high xy
  let points := (Finset.univ : Finset (StrongRankFixedData × (ZMod m × ZMod m))).filter
    (fun p => allowed p.1 p.2)
  let limit := strongEdgeKeyRadix m * strongVertexKey m low + strongVertexKey m high
  have he : points.card = strongIncrementEdgePrefix m limit := by
    unfold points strongIncrementEdgePrefix
    apply Finset.card_bij (fun p _ => (((p.2.1, p.2.2, p.1.2.1), p.1.2.2), p.1.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [strongIncrementAffineData_spec]
      exact hp
    · rintro ⟨⟨h, z, f⟩, x, y⟩ _ ⟨⟨h', z', f'⟩, x', y'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      tauto
    · rintro ⟨⟨⟨x, y, z⟩, f⟩, h⟩ hp
      refine ⟨((h, z, f), (x, y)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [strongIncrementAffineData_spec] at hp
      exact hp
  have hmap : (points : Set (StrongRankFixedData × (ZMod m × ZMod m))).MapsTo Prod.fst
      (Finset.univ : Finset StrongRankFixedData) := fun _ _ => Finset.mem_univ _
  change _ = 2 * (strongIncrementEdgePrefix m limit : ℤ)
  rw [← he, Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum, Finset.mul_sum]
  unfold strongRankPrefixDoubleCount
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [strongRankFixedFibersDoubleCount_eq]
  congr 2
  symm
  refine Finset.card_bij' (fun q _ => q.2) (fun xy _ => (p, xy)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [points, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [← hq.2]
    exact hq.1
  · intro q hq
    simp only [points, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq, trivial⟩
  · intro q hq
    simp only [Finset.mem_filter] at hq
    rw [← hq.2]
  · intros
    rfl

theorem strongTannerNeighborhood_eq_affineCount (m : ℕ) (hm : 2 ≤ m) [NeZero m] {M : ℕ}
    (hE : Fintype.card (strongExpanderGraphAtMul m hm).E = M)
    (v : Fin (5 * strongFiberQ * m ^ 2)) (i : Fin strongFiberDegree)
    (h : {h : StrongFiber // h ≠ 0})
    (hi : natRank (strongIncrementIncidentKey m ((strongKeyEnumerationMul m hm).vertexOfFin v))
      h = i.val) :
    let x := (strongKeyEnumerationMul m hm).vertexOfFin v
    let y := strongIncrementEndpoint m x h
    let p := if strongVertexKey m x ≤ strongVertexKey m y then (x, y) else (y, x)
    strongRankPrefixDoubleCount p.1 p.2 =
      2 * ((((strongKeyEnumerationMul m hm).orderedTannerGraph hE).neighborhood v i).val : ℤ) := by
  dsimp only
  rw [strongTannerNeighborhood_eq_prefix m hm hE v i h hi]
  let x := (strongKeyEnumerationMul m hm).vertexOfFin v
  let y := strongIncrementEndpoint m x h
  change strongRankPrefixDoubleCount
    (if strongVertexKey m x ≤ strongVertexKey m y then (x, y) else (y, x)).1
    (if strongVertexKey m x ≤ strongVertexKey m y then (x, y) else (y, x)).2 =
    2 * (strongIncrementEdgePrefix m (strongIncrementIncidentKey m x h) : ℤ)
  by_cases hxy : strongVertexKey m x ≤ strongVertexKey m y
  · simp only [hxy, ↓reduceIte]
    change _ = 2 * (strongIncrementEdgePrefix m (strongEdgeKeyRadix m *
      min (strongVertexKey m x) (strongVertexKey m y) +
        max (strongVertexKey m x) (strongVertexKey m y)) : ℤ)
    rw [min_eq_left hxy, max_eq_right hxy]
    exact strongRankPrefixDoubleCount_eq x y
  · simp only [hxy, ↓reduceIte]
    change _ = 2 * (strongIncrementEdgePrefix m (strongEdgeKeyRadix m *
      min (strongVertexKey m x) (strongVertexKey m y) +
        max (strongVertexKey m x) (strongVertexKey m y)) : ℤ)
    have hyx := le_of_lt (not_le.mp hxy)
    rw [min_eq_right hyx, max_eq_left hyx]
    exact strongRankPrefixDoubleCount_eq y x

end

end PCP.BGHSV05
