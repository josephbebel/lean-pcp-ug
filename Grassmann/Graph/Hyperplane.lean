import Grassmann.Graph.Adjacency

/-!
# Hyperplanes of a Grassmann vertex

The neighbour sampler of Khot–Minzer–Safra (ECCC TR18-006) picks a uniformly random hyperplane
`T ⊆ L`.  Over `F₂` a hyperplane of `L` is the same thing as a nonzero functional `b : L →ₗ F₂`:
the map `b ↦ ker b` is a bijection from nonzero functionals to hyperplanes, because two nonzero
`F₂`-functionals with the same kernel are equal (`eq_of_ker_eq_ker`,
`exists_ker_eq_of_finrank_add_one`).  The dimension count `finrank_ker_add_one` is proved in
`Grassmann.Graph.Adjacency`.

This file also proves the two counts the sampler needs (`2 ^ ell - 1` nonzero functionals,
`card_nonzero_dual`, and `2 ^ t - 1` of them annihilating a fixed `a`-dimensional `A ≤ L` when
`ell = a + t`, `card_nonzero_dual_annihilating`), and rewrites the chart `L'(b, y)` in the
paper's form `T ⊕ Span x` (`grNeighborSubmodule_eq_ker_sup_span`).
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## Nonzero functionals versus hyperplanes -/

/-- Over `F₂` a nonzero functional is determined by its kernel. -/
theorem eq_of_ker_eq_ker {L : Submodule F2 V} {b b' : L →ₗ[F2] F2} (hb : b ≠ 0)
    (h : LinearMap.ker b = LinearMap.ker b') : b = b' := by
  obtain ⟨v0, hv0⟩ := exists_apply_eq_one_of_ne_zero hb
  have hv0' : b' v0 = 1 := by
    rcases f2_eq_zero_or_one (b' v0) with h0 | h0
    · exact absurd (by
        have hmem : v0 ∈ LinearMap.ker b' := LinearMap.mem_ker.2 h0
        rw [← h, LinearMap.mem_ker, hv0] at hmem
        exact hmem) one_ne_zero
    · exact h0
  ext v
  rcases f2_eq_zero_or_one (b v) with hv | hv
  · have hmem : v ∈ LinearMap.ker b := LinearMap.mem_ker.2 hv
    rw [h, LinearMap.mem_ker] at hmem
    rw [hv, hmem]
  · have hker : v - v0 ∈ LinearMap.ker b := by
      rw [LinearMap.mem_ker, map_sub, hv, hv0, sub_self]
    rw [h, LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    rw [hv, hker, hv0']

/-- Every hyperplane of `L` is the kernel of a (unique) nonzero functional. -/
theorem exists_ker_eq_of_finrank_add_one [Finite V] {L : Submodule F2 V}
    {T : Submodule F2 L} (hT : Module.finrank F2 T + 1 = Module.finrank F2 L) :
    ∃ b : L →ₗ[F2] F2, b ≠ 0 ∧ LinearMap.ker b = T := by
  have hq : Module.finrank F2 (L ⧸ T) = Module.finrank F2 F2 := by
    have hsum := Submodule.finrank_quotient_add_finrank T
    rw [Module.finrank_self]
    omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hq
  refine ⟨(e : (L ⧸ T) →ₗ[F2] F2).comp T.mkQ, ?_, ?_⟩
  · intro hzero
    have hker : LinearMap.ker ((e : (L ⧸ T) →ₗ[F2] F2).comp T.mkQ) = T := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
    rw [hzero, LinearMap.ker_zero] at hker
    have : Module.finrank F2 T = Module.finrank F2 L := by
      rw [← hker, finrank_top]
    omega
  · rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]

/-! ## Counting functionals -/

/-- Removing the zero element from a finite type with a zero. -/
theorem card_ne_zero_add_one {α : Type*} [Zero α] [Finite α] :
    Nat.card { x : α // x ≠ 0 } + 1 = Nat.card α := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have hcompl : Fintype.card { x : α // ¬ (x = 0) } =
      Fintype.card α - Fintype.card { x : α // x = 0 } :=
    Fintype.card_subtype_compl _
  rw [Fintype.card_subtype_eq (0 : α)] at hcompl
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨0⟩
  rw [← Nat.card_eq_fintype_card (α := { x : α // x ≠ 0 }),
    ← Nat.card_eq_fintype_card (α := α)] at hcompl
  rw [hcompl]
  rw [Nat.card_eq_fintype_card (α := α)]
  omega

/-- A finite `F₂`-vector space has `2 ^ finrank` elements. -/
theorem card_eq_two_pow_finrank {W : Type*} [AddCommGroup W] [Module F2 W] [Finite W] :
    Nat.card W = 2 ^ Module.finrank F2 W := by
  have h := Module.natCard_eq_pow_finrank (K := F2) (V := W)
  rw [h]
  congr 1
  simp [Nat.card_eq_fintype_card]

/-- The dual of an `ell`-dimensional `F₂`-space has `2 ^ ell` elements. -/
theorem card_dual [Finite V] {L : Submodule F2 V} {ell : ℕ} (hL : Module.finrank F2 L = ell) :
    Nat.card (L →ₗ[F2] F2) = 2 ^ ell := by
  rw [card_eq_two_pow_finrank (W := (L →ₗ[F2] F2)),
    show Module.finrank F2 (L →ₗ[F2] F2) = Module.finrank F2 L from
      Subspace.dual_finrank_eq, hL]

/-- An `ell`-dimensional `F₂`-space has `2 ^ ell - 1` nonzero functionals, one for each
hyperplane. -/
theorem card_nonzero_dual [Finite V] {L : Submodule F2 V} {ell : ℕ}
    (hL : Module.finrank F2 L = ell) :
    Nat.card { b : L →ₗ[F2] F2 // b ≠ 0 } = 2 ^ ell - 1 := by
  have h := card_ne_zero_add_one (α := (L →ₗ[F2] F2))
  rw [card_dual hL] at h
  omega

/-! ## Functionals annihilating a fixed subspace -/

/-- For `A ≤ L`, containment of `A` in the image of a subspace of `L` is the same as
containment of the restriction of `A`. -/
theorem le_map_subtype_iff {L A : Submodule F2 V} (hA : A ≤ L) (K : Submodule F2 L) :
    A ≤ Submodule.map L.subtype K ↔ A.comap L.subtype ≤ K := by
  constructor
  · intro h x hx
    obtain ⟨k, hk, hkx⟩ := h hx
    exact (Subtype.ext hkx : k = x) ▸ hk
  · intro h y hy
    exact ⟨⟨y, hA hy⟩, h hy, rfl⟩

/-- Membership in the dual annihilator is exactly annihilation. -/
theorem mem_dualAnnihilator_iff_le_ker {L : Submodule F2 V} (A' : Submodule F2 L)
    (b : L →ₗ[F2] F2) : b ∈ A'.dualAnnihilator ↔ A' ≤ LinearMap.ker b := by
  rw [Submodule.mem_dualAnnihilator]
  exact ⟨fun h x hx => LinearMap.mem_ker.2 (h x hx),
    fun h x hx => LinearMap.mem_ker.1 (h hx)⟩

/-- The nonzero functionals annihilating `A` are the nonzero elements of the dual
annihilator of the restriction of `A` to `L`. -/
def annihilatingNonzeroEquiv {L A : Submodule F2 V} (hA : A ≤ L) :
    { b : L →ₗ[F2] F2 // b ≠ 0 ∧ A ≤ Submodule.map L.subtype (LinearMap.ker b) } ≃
      { c : (A.comap L.subtype).dualAnnihilator // c ≠ 0 } where
  toFun b :=
    ⟨⟨b.1, (mem_dualAnnihilator_iff_le_ker _ _).2
        ((le_map_subtype_iff hA _).1 b.2.2)⟩,
      fun h => b.2.1 (congrArg Subtype.val h)⟩
  invFun c :=
    ⟨c.1.1, fun h => c.2 (Subtype.ext h),
      (le_map_subtype_iff hA _).2 ((mem_dualAnnihilator_iff_le_ker _ _).1 c.1.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of hyperplanes of `L` containing a fixed `a`-dimensional `A ≤ L`, written
with `ell = a + t` so that no truncated subtraction appears in the exponent. -/
theorem card_nonzero_dual_annihilating [Finite V] {L A : Submodule F2 V} (hA : A ≤ L)
    {a t : ℕ} (ha : Module.finrank F2 A = a) (hL : Module.finrank F2 L = a + t) :
    Nat.card { b : L →ₗ[F2] F2 //
        b ≠ 0 ∧ A ≤ Submodule.map L.subtype (LinearMap.ker b) } = 2 ^ t - 1 := by
  rw [Nat.card_congr (annihilatingNonzeroEquiv hA)]
  have hrankA' : Module.finrank F2 (A.comap L.subtype) = a := by
    rw [← ha]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hA)
  have hann : Module.finrank F2 (A.comap L.subtype).dualAnnihilator = t := by
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (A.comap L.subtype)
    rw [hrankA', hL] at hsum
    omega
  have hcard : Nat.card (A.comap L.subtype).dualAnnihilator = 2 ^ t := by
    rw [card_eq_two_pow_finrank (W := (A.comap L.subtype).dualAnnihilator), hann]
  have h := card_ne_zero_add_one (α := (A.comap L.subtype).dualAnnihilator)
  rw [hcard] at h
  omega

/-! ## The paper's `T ⊕ Span x` presentation of a neighbour -/

/-- **The chart in the paper's words.**  If `b v₀ = 1` then the neighbour `L'(b, y)` is
the hyperplane `T = ker b` together with the single extra point `v₀ + y`. -/
theorem grNeighborSubmodule_eq_ker_sup_span {L : Submodule F2 V} (b : L →ₗ[F2] F2) {v0 : L}
    (hv0 : b v0 = 1) (y : V) :
    grNeighborSubmodule L b y =
      Submodule.map L.subtype (LinearMap.ker b) ⊔ Submodule.span F2 {(v0 : V) + y} := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    rw [grNeighborMap_apply]
    rcases f2_eq_zero_or_one (b v) with h | h
    · exact Submodule.mem_sup_left ⟨v, LinearMap.mem_ker.2 h, by simp [h]⟩
    · have hker : v - v0 ∈ LinearMap.ker b := by
        rw [LinearMap.mem_ker, map_sub, h, hv0, sub_self]
      have hmem1 : ((v : V) - (v0 : V)) ∈ Submodule.map L.subtype (LinearMap.ker b) :=
        ⟨v - v0, hker, by simp⟩
      have hmem2 : ((v0 : V) + y) ∈ Submodule.span F2 ({(v0 : V) + y} : Set V) :=
        Submodule.mem_span_singleton_self _
      have hsum := Submodule.add_mem_sup hmem1 hmem2
      rw [h, one_smul]
      convert hsum using 1
      abel
  · refine sup_le ?_ ?_
    · rintro w ⟨k, hk, rfl⟩
      exact ⟨k, by simp [LinearMap.mem_ker.1 hk]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨v0, by rw [grNeighborMap_apply, hv0, one_smul]⟩

end Grassmann
