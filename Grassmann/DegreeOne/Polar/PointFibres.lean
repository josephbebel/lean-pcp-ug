import Grassmann.DegreeOne.Polar.Complement

/-!
# Point fibres in split binary polar spaces

These lemmas describe how the set of isotropic flats through a point meets
ambient hyperplane sections.
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

/-- A point is spanned by any one of its nonzero vectors. -/
lemma exists_point_generator (p : LinFlat (ZMod 2) V 1) :
    ∃ v : V, v ∈ p.carrier ∧ v ≠ 0 ∧ Submodule.span (ZMod 2) {v} = p.carrier := by
  have hne : p.carrier ≠ ⊥ := by
    intro h
    have hd := p.finrank_eq
    rw [h, finrank_bot] at hd
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hv, hv0, Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem v p.carrier).mpr hv) ?_⟩
  rw [finrank_span_singleton hv0, p.finrank_eq]

/-- The perpendicular subspace of a point is an ambient hyperplane. -/
def pointPerpendicularFlat {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1) :
    LinFlat (ZMod 2) V (2 * n - 1) :=
  ⟨LinearMap.BilinForm.orthogonal Q.polarBilin p.carrier, by
    obtain ⟨A, hA⟩ := hQ.2
    rw [LinearMap.BilinForm.finrank_orthogonal (B := Q.polarBilin)
      (polarBilin_nondegenerate_of_maximal hV Q hQ.1 A hA), hV, p.finrank_eq]⟩

/-- Membership in the perpendicular flat uses the same order of arguments
as the degenerate hyperplane form of Filmus–Ihringer Theorem 5.2. -/
lemma le_pointPerpendicularFlat_iff {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (U : Submodule (ZMod 2) V) :
    U ≤ (pointPerpendicularFlat hV Q hQ p).carrier ↔
      ∀ x ∈ U, ∀ y ∈ p.carrier, Q.polarBilin x y = 0 := by
  have hsymm (x y : V) : Q.polarBilin x y = Q.polarBilin y x := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y]
  change U ≤ LinearMap.BilinForm.orthogonal Q.polarBilin p.carrier ↔ _
  constructor
  · intro h x hx y hy
    rw [hsymm]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (h hx)) y hy
  · intro h x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    rw [hsymm]
    exact h x hx y hy

/-- Perpendicular hyperplanes determine their points. -/
lemma pointPerpendicularFlat_injective {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) : Function.Injective (pointPerpendicularFlat hV Q hQ) := by
  obtain ⟨A, hA⟩ := hQ.2
  let B : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin
  have hB : B.Nondegenerate := polarBilin_nondegenerate_of_maximal hV Q hQ.1 A hA
  have hsymm : B.IsSymm := ⟨fun x y => by
    change B x y = B y x
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y]⟩
  intro p q hpq
  apply LinFlat.ext
  have heq : B.orthogonal p.carrier = B.orthogonal q.carrier :=
    congrArg LinFlat.carrier hpq
  have h := congrArg B.orthogonal heq
  simpa only [B.orthogonal_orthogonal hB hsymm.isRefl] using h

/-- Every singular vector perpendicular to an isotropic point shares a
maximal isotropic flat with the point. -/
lemma exists_maximal_isotropic_through_point_and_vector {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) {x : V}
    (hx : x ∈ (pointPerpendicularFlat hV Q hQ p).carrier) (hxQ : Q x = 0) :
    ∃ A : MaximalIsotropicThroughPoint Q p n, x ∈ A.1.carrier := by
  obtain ⟨v, hv, _, hspan⟩ := exists_point_generator p
  have hxv : Q.polarBilin v x = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) v hv
  have hsum : Q (v + x) = 0 := by
    rw [QuadraticMap.map_add Q, hp v hv, hxQ, ← QuadraticMap.polarBilin_apply_apply, hxv]
    simp
  obtain ⟨A, hA, hvA, hxA⟩ :=
    exists_maximal_isotropic_containing_singular_pair hV Q hQ (hp v hv) hxQ hsum
  exact ⟨⟨A, hA, hspan ▸ (Submodule.span_singleton_le_iff_mem v A.carrier).mpr hvA⟩, hxA⟩

omit [FiniteDimensional (ZMod 2) V] in
/-- Any maximal flat through `p` is contained in a submodule containing
every isotropic `k`-flat through `p`, provided `2 ≤ k ≤ n`. -/
lemma maximal_flat_le_of_point_fibre [Fintype V] {n k : ℕ}
    {Q : QuadraticForm (ZMod 2) V} {p : LinFlat (ZMod 2) V 1}
    (A : MaximalIsotropicThroughPoint Q p n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (U : Submodule (ZMod 2) V)
    (hU : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → S.1.carrier ≤ U) :
    A.1.carrier ≤ U := by
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0 ▸ U.zero_mem
  let q : LinFlat (ZMod 2) V 1 := ⟨Submodule.span (ZMod 2) {x}, finrank_span_singleton hx0⟩
  have hxq : x ∈ q.carrier := Submodule.mem_span_singleton_self x
  have hqA : q.carrier ≤ A.1.carrier := (Submodule.span_singleton_le_iff_mem x _).mpr hx
  by_cases hqp : q = p
  · obtain ⟨S, hSA, hpS⟩ := exists_subflat_below_contains_point A.1 p A.2.2 (by omega) hkn
    exact hU ⟨S, isIsotropicSubmodule_mono A.2.1 hSA⟩ hpS (hpS (hqp ▸ hxq))
  · obtain ⟨S, hSA, hpS, hqS⟩ :=
      exists_subflat_below_contains_two_points A.1 p q A.2.2 hqA (Ne.symm hqp) hk hkn
    exact hU ⟨S, isIsotropicSubmodule_mono A.2.1 hSA⟩ hpS (hqS hxq)

/-- For `2 ≤ k ≤ n`, the perpendicular hyperplane of an isotropic point
is spanned by the isotropic `k`-flats through the point. -/
theorem pointPerpendicularFlat_le_of_point_fibre [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hk : 2 ≤ k) (hkn : k ≤ n)
    (U : Submodule (ZMod 2) V)
    (hU : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → S.1.carrier ≤ U) :
    (pointPerpendicularFlat hV Q hQ p).carrier ≤ U := by
  let H := pointPerpendicularFlat hV Q hQ p
  have hsingular {x : V} (hx : x ∈ H.carrier) (hxQ : Q x = 0) : x ∈ U := by
    obtain ⟨A, hxA⟩ := exists_maximal_isotropic_through_point_and_vector hV Q hQ p hp hx hxQ
    exact maximal_flat_le_of_point_fibre A hk hkn U hU hxA
  obtain ⟨A, hA, hpA⟩ := exists_maximal_isotropic_containing hV Q hQ p hp
  obtain ⟨C, hC, hcomp⟩ := exists_complementary_maximal_isotropic hV Q hQ.1 A hA
  have hAH : A.carrier ≤ H.carrier :=
    (le_pointPerpendicularFlat_iff hV Q hQ p A.carrier).mpr
      (fun x hx y hy => polarBilin_eq_zero_of_isotropic hA hx (hpA hy))
  have hsup : A.carrier ⊔ C.carrier = ⊤ := hcomp.sup_eq_top
  intro x hx
  have hxsup : x ∈ A.carrier ⊔ C.carrier := by rw [hsup]; trivial
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hxsup
  have haH : a ∈ H.carrier := hAH ha
  have hcH : c ∈ H.carrier := (H.carrier.add_mem_iff_right haH).mp hx
  exact U.add_mem (hsingular haH (hA a ha)) (hsingular hcH (hC c hc))

/-- The only ambient hyperplane containing the whole point fibre is the
point's perpendicular hyperplane. -/
theorem hyperplane_contains_point_fibre_iff [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hk : 2 ≤ k) (hkn : k ≤ n)
    (H : LinFlat (ZMod 2) V (2 * n - 1)) :
    (∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier → S.1.carrier ≤ H.carrier) ↔
      H = pointPerpendicularFlat hV Q hQ p := by
  constructor
  · intro h
    have hle := pointPerpendicularFlat_le_of_point_fibre hV Q hQ p hp hk hkn H.carrier h
    exact (LinFlat.ext (Submodule.eq_of_le_of_finrank_eq hle
      ((pointPerpendicularFlat hV Q hQ p).finrank_eq.trans H.finrank_eq.symm))).symm
  · rintro rfl S hpS
    exact (le_pointPerpendicularFlat_iff hV Q hQ p S.1.carrier).mpr
      (fun x hx y hy => polarBilin_eq_zero_of_isotropic S.2 hx (hpS hy))

/-- Every isotropic point lies on an isotropic `k`-flat for `1 ≤ k ≤ n`. -/
lemma exists_isotropic_flat_through_point [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier := by
  obtain ⟨A, hA, hpA⟩ := exists_maximal_isotropic_containing hV Q hQ p hp
  obtain ⟨S, hSA, hpS⟩ := exists_subflat_below_contains_point A p hpA hk hkn
  exact ⟨⟨S, isIsotropicSubmodule_mono hA hSA⟩, hpS⟩

/-- Orthogonality of two isotropic points is equivalent to a common
isotropic `k`-flat, for `2 ≤ k ≤ n`. -/
theorem polarPerp_iff_exists_isotropic_flat [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p q : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hq : IsIsotropicSubmodule Q q.carrier)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    PolarPerp Q p q ↔ ∃ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier ∧ q.carrier ≤ S.1.carrier := by
  constructor
  · intro hperp
    by_cases heq : p = q
    · subst q
      obtain ⟨S, hpS⟩ := exists_isotropic_flat_through_point hV Q hQ p hp (by omega) hkn
      exact ⟨S, hpS, hpS⟩
    obtain ⟨y, hy, _, hspan⟩ := exists_point_generator q
    have hyperp : y ∈ (pointPerpendicularFlat hV Q hQ p).carrier :=
      LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun x hx => hperp x hx y hy)
    obtain ⟨A, hyA⟩ := exists_maximal_isotropic_through_point_and_vector hV Q hQ p hp hyperp (hq y hy)
    have hqA : q.carrier ≤ A.1.carrier :=
      hspan ▸ (Submodule.span_singleton_le_iff_mem y A.1.carrier).mpr hyA
    obtain ⟨S, hSA, hpS, hqS⟩ :=
      exists_subflat_below_contains_two_points A.1 p q A.2.2 hqA heq hk hkn
    exact ⟨⟨S, isIsotropicSubmodule_mono A.2.1 hSA⟩, hpS, hqS⟩
  · rintro ⟨S, hpS, hqS⟩ x hx y hy
    exact polarBilin_eq_zero_of_isotropic S.2 (hpS hx) (hqS hy)

/-- Every ambient hyperplane containing an isotropic point contains an
isotropic `k`-flat through that point when `k < n`. -/
lemma exists_isotropic_flat_through_point_in_hyperplane [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hk : 1 ≤ k) (hkn : k < n)
    (H : LinFlat (ZMod 2) V (2 * n - 1)) (hpH : p.carrier ≤ H.carrier) :
    ∃ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier ∧ S.1.carrier ≤ H.carrier := by
  obtain ⟨A, hA, hpA⟩ := exists_maximal_isotropic_containing hV Q hQ p hp
  let I := A.carrier ⊓ H.carrier
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A.carrier H.carrier
  have hs := Submodule.finrank_mono (show A.carrier ⊔ H.carrier ≤ ⊤ from le_top)
  rw [finrank_top, hV] at hs
  rw [A.finrank_eq, H.finrank_eq] at hd
  have hkI : k ≤ Module.finrank (ZMod 2) I := by
    dsimp [I]
    omega
  let J : LinFlat (ZMod 2) V (Module.finrank (ZMod 2) I) := ⟨I, rfl⟩
  obtain ⟨S, hSJ, hpS⟩ := exists_subflat_below_contains_point J p (le_inf hpA hpH) hk hkI
  exact ⟨⟨S, isIsotropicSubmodule_mono hA (hSJ.trans inf_le_left)⟩, hpS, hSJ.trans inf_le_right⟩

omit [FiniteDimensional (ZMod 2) V] in
/-- A point on a flat that meets the complement of a submodule extends
to a `k`-flat that also meets the complement. -/
lemma exists_subflat_below_contains_point_outside_submodule [Fintype V] {d k : ℕ}
    (A : LinFlat (ZMod 2) V d) (p : LinFlat (ZMod 2) V 1) (hpA : p.carrier ≤ A.carrier)
    (hk : 2 ≤ k) (hkd : k ≤ d)
    (U : Submodule (ZMod 2) V) (hAU : ¬A.carrier ≤ U) :
    ∃ S : LinFlat (ZMod 2) V k, S.carrier ≤ A.carrier ∧
      p.carrier ≤ S.carrier ∧ ¬S.carrier ≤ U := by
  obtain ⟨x, hxA, hxU⟩ : ∃ x ∈ A.carrier, x ∉ U := by
    by_contra! h
    exact hAU h
  have hx0 : x ≠ 0 := fun h => hxU (h ▸ U.zero_mem)
  let q : LinFlat (ZMod 2) V 1 := ⟨Submodule.span (ZMod 2) {x}, finrank_span_singleton hx0⟩
  have hxq : x ∈ q.carrier := Submodule.mem_span_singleton_self x
  have hqA : q.carrier ≤ A.carrier := (Submodule.span_singleton_le_iff_mem x A.carrier).mpr hxA
  by_cases hqp : q = p
  · obtain ⟨S, hSA, hpS⟩ := exists_subflat_below_contains_point A p hpA (by omega) hkd
    exact ⟨S, hSA, hpS, fun h => hxU (h (hpS (hqp ▸ hxq)))⟩
  · obtain ⟨S, hSA, hpS, hqS⟩ :=
      exists_subflat_below_contains_two_points A p q hpA hqA (Ne.symm hqp) hk hkd
    exact ⟨S, hSA, hpS, fun h => hxU (h (hqS hxq))⟩

/-- In a flat of dimension at least three, a hyperplane can contain a
given point, avoid another point, and meet the complement of any proper
submodule of the flat. -/
lemma exists_hyperplane_below_contains_point_avoids_point_outside [Fintype V] {d : ℕ}
    (A : LinFlat (ZMod 2) V d) (hd : 3 ≤ d)
    (p q : LinFlat (ZMod 2) V 1) (hpA : p.carrier ≤ A.carrier) (hqA : q.carrier ≤ A.carrier)
    (hpq : p ≠ q) (U : Submodule (ZMod 2) V) (hAU : ¬A.carrier ≤ U) :
    ∃ H : LinFlat (ZMod 2) V (d - 1), H.carrier ≤ A.carrier ∧
      p.carrier ≤ H.carrier ∧ ¬q.carrier ≤ H.carrier ∧ ¬H.carrier ≤ U := by
  let T := p.carrier ⊔ q.carrier
  have hTdim : Module.finrank (ZMod 2) T = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq p.carrier q.carrier
    rw [GrassmannGraph.pointCarrier_inf_eq_bot_of_ne hpq, finrank_bot, p.finrank_eq,
      q.finrank_eq, add_zero] at h
    exact h
  have hAT : ¬A.carrier ≤ T := by
    intro h
    have hm := Submodule.finrank_mono h
    rw [A.finrank_eq, hTdim] at hm
    omega
  obtain ⟨x, hxA, hxU, hxT⟩ := exists_vector_below_outside_two A U T hAU hAT
  let L := Submodule.span (ZMod 2) {x}
  let W := p.carrier ⊔ L
  have hxL : x ∈ L := Submodule.mem_span_singleton_self x
  have hxW : x ∈ W := Submodule.mem_sup_right hxL
  have hx0 : x ≠ 0 := fun h => hxU (h ▸ U.zero_mem)
  have hqW : ¬q.carrier ≤ W := by
    intro h
    have hle : T ≤ W := sup_le le_sup_left h
    have hw := Submodule.finrank_sup_add_finrank_inf_eq p.carrier L
    rw [p.finrank_eq, finrank_span_singleton hx0] at hw
    have hwd : Module.finrank (ZMod 2) W ≤ 2 := by
      dsimp [W]
      omega
    have hWTdim : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) T := by
      rw [hTdim]
      exact hwd
    have heq : T = W := Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) hWTdim)
    exact hxT (heq.symm ▸ hxW)
  obtain ⟨y, hyq, _, hyspan⟩ := exists_point_generator q
  have hyW : y ∉ W := by
    intro hy
    exact hqW (hyspan ▸ (Submodule.span_singleton_le_iff_mem y W).mpr hy)
  obtain ⟨φ, hyφ, hWφ⟩ := Submodule.exists_le_ker_of_notMem hyW
  let φA := φ.comp A.carrier.subtype
  have hφA : φA ≠ 0 := by
    intro h
    exact hyφ (congrArg (fun F : A.carrier →ₗ[ZMod 2] ZMod 2 => F ⟨y, hqA hyq⟩) h)
  let J := A.carrier ⊓ LinearMap.ker φ
  have hJA : J ≤ A.carrier := inf_le_left
  have hJ : φA.ker = J.comap A.carrier.subtype := by
    ext z
    simp [φA, J, LinearMap.mem_ker]
  have hjd := Module.Dual.finrank_ker_add_one_of_ne_zero hφA
  rw [hJ, (Submodule.comapSubtypeEquivOfLe hJA).finrank_eq, A.finrank_eq] at hjd
  refine ⟨⟨J, by omega⟩, hJA, le_inf hpA (le_sup_left.trans hWφ), ?_, ?_⟩
  · intro h
    exact hyφ (LinearMap.mem_ker.mp (h hyq).2)
  · intro h
    exact hxU (h ⟨hxA, hWφ hxW⟩)

/-- A point outside a pairwise noncollinear family admits a test flat
in any maximal flat through it. When the maximal flat is not contained
in `U`, the test flat can both miss the family and meet the complement of `U`. -/
theorem exists_subflat_through_point_misses_family_outside [Fintype V] {n k : ℕ}
    {Q : QuadraticForm (ZMod 2) V} (A : LinFlat (ZMod 2) V n)
    (hA : IsIsotropicSubmodule Q A.carrier)
    (p : LinFlat (ZMod 2) V 1) (hpA : p.carrier ≤ A.carrier)
    (P : Finset (LinFlat (ZMod 2) V 1))
    (hP : IsPairwiseNoncollinearPoints Q P) (hpP : p ∉ P)
    (hk : 2 ≤ k) (hkn : k < n)
    (U : Submodule (ZMod 2) V) (hAU : ¬A.carrier ≤ U) :
    ∃ S : IsotropicSpace Q k, S.1.carrier ≤ A.carrier ∧ p.carrier ≤ S.1.carrier ∧
      (∀ q ∈ P, ¬q.carrier ≤ S.1.carrier) ∧ ¬S.1.carrier ≤ U := by
  classical
  by_cases h : ∃ q ∈ P, q.carrier ≤ A.carrier
  · obtain ⟨q, hqP, hqA⟩ := h
    have hpq : p ≠ q := fun he => hpP (he.symm ▸ hqP)
    obtain ⟨H, hHA, hpH, hqH, hHU⟩ := exists_hyperplane_below_contains_point_avoids_point_outside
      A (by omega) p q hpA hqA hpq U hAU
    obtain ⟨S, hSH, hpS, hSU⟩ := exists_subflat_below_contains_point_outside_submodule
      H p hpH hk (by omega) U hHU
    have hSA := hSH.trans hHA
    refine ⟨⟨S, isIsotropicSubmodule_mono hA hSA⟩, hSA, hpS, ?_, hSU⟩
    intro r hrP hrS
    have hrq : r = q := by
      by_contra hne
      exact hP.2 r hrP q hqP hne
        (fun x hx y hy => polarBilin_eq_zero_of_isotropic hA (hSA (hrS hx)) (hqA hy))
    exact hqH (hrq ▸ hrS.trans hSH)
  · obtain ⟨S, hSA, hpS, hSU⟩ := exists_subflat_below_contains_point_outside_submodule
      A p hpA hk (by omega) U hAU
    exact ⟨⟨S, isIsotropicSubmodule_mono hA hSA⟩, hSA, hpS,
      fun q hqP hqS => h ⟨q, hqP, hqS.trans hSA⟩, hSU⟩

/-- If a point fibre is covered by a hyperplane section and a pairwise
noncollinear point family, then the point is in the family or the
hyperplane is its perpendicular hyperplane. -/
theorem point_mem_family_or_eq_perpendicular_of_cover [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hk : 2 ≤ k) (hkn : k < n)
    (H : LinFlat (ZMod 2) V (2 * n - 1)) (P : Finset (LinFlat (ZMod 2) V 1))
    (hP : IsPairwiseNoncollinearPoints Q P)
    (hcover : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier →
      S.1.carrier ≤ H.carrier ∨ ∃ q ∈ P, q.carrier ≤ S.1.carrier) :
    p ∈ P ∨ H = pointPerpendicularFlat hV Q hQ p := by
  classical
  by_cases hpP : p ∈ P
  · exact Or.inl hpP
  right
  apply (hyperplane_contains_point_fibre_iff hV Q hQ p hp hk hkn.le H).mp
  intro S hpS
  obtain ⟨A, hA, hSA⟩ := exists_maximal_isotropic_containing hV Q hQ S.1 S.2
  have hAH : A.carrier ≤ H.carrier := by
    by_contra hnot
    obtain ⟨T, _, hpT, hmiss, hTH⟩ := exists_subflat_through_point_misses_family_outside
      A hA p (hpS.trans hSA) P hP hpP hk hkn H.carrier hnot
    rcases hcover T hpT with h | ⟨q, hqP, hqT⟩
    · exact hTH h
    · exact hmiss q hqP hqT
  exact hSA.trans hAH

/-- A pairwise noncollinear point family covers the entire fibre of a
point only when the point belongs to the family. -/
theorem point_mem_family_of_fibre_cover [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hk : 2 ≤ k) (hkn : k < n)
    (P : Finset (LinFlat (ZMod 2) V 1)) (hP : IsPairwiseNoncollinearPoints Q P)
    (hcover : ∀ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier →
      ∃ q ∈ P, q.carrier ≤ S.1.carrier) : p ∈ P := by
  classical
  by_contra hpP
  obtain ⟨A, hA, hpA⟩ := exists_maximal_isotropic_containing hV Q hQ p hp
  have hAne : ¬A.carrier ≤ ⊥ := by
    intro h
    have hbot : A.carrier = ⊥ := le_bot_iff.mp h
    have hd := A.finrank_eq
    rw [hbot, finrank_bot] at hd
    omega
  obtain ⟨S, _, hpS, hmiss, _⟩ := exists_subflat_through_point_misses_family_outside
    A hA p hpA P hP hpP hk hkn ⊥ hAne
  obtain ⟨q, hqP, hqS⟩ := hcover S hpS
  exact hmiss q hqP hqS

/-- Through a point in the perpendicular hyperplane of a distinct
isotropic point, there is an isotropic flat in that hyperplane which
avoids its defining point. -/
lemma exists_isotropic_flat_in_perpendicular_avoiding_anchor [Fintype V] {n k : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (p q : LinFlat (ZMod 2) V 1)
    (hp : IsIsotropicSubmodule Q p.carrier) (hq : IsIsotropicSubmodule Q q.carrier)
    (hpq : p ≠ q) (hk : 1 ≤ k) (hkn : k < n)
    (hperp : p.carrier ≤ (pointPerpendicularFlat hV Q hQ q).carrier) :
    ∃ S : IsotropicSpace Q k, p.carrier ≤ S.1.carrier ∧
      S.1.carrier ≤ (pointPerpendicularFlat hV Q hQ q).carrier ∧ ¬q.carrier ≤ S.1.carrier := by
  obtain ⟨x, hx, _, hspan⟩ := exists_point_generator p
  obtain ⟨A, hxA⟩ := exists_maximal_isotropic_through_point_and_vector hV Q hQ q hq
    (hperp hx) (hp x hx)
  have hpA : p.carrier ≤ A.1.carrier :=
    hspan ▸ (Submodule.span_singleton_le_iff_mem x A.1.carrier).mpr hxA
  obtain ⟨S, hSA, hpS, hqS⟩ :=
    exists_subflat_below_contains_avoiding_point A.1 p q hpA A.2.2 hpq hk hkn
  refine ⟨⟨S, isIsotropicSubmodule_mono A.2.1 hSA⟩, hpS, ?_, hqS⟩
  exact (le_pointPerpendicularFlat_iff hV Q hQ q S.carrier).mpr
    (fun x hx y hy => polarBilin_eq_zero_of_isotropic A.2.1 (hSA hx) (A.2.2 hy))

end Grassmann.DegreeOne.Polar
