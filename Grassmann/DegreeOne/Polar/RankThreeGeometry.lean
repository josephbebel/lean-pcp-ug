import Grassmann.DegreeOne.Polar.PointFibres
import Grassmann.DegreeOne.Polar.SplitCoordinates

/-!
# Finite coordinates for the split binary rank-three quadric

Each totally singular two-space is represented by its first two nonzero
vectors in binary order. The third vector is their sum.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine
open scoped BigOperators

abbrev Word := ZMod 2 × (ZMod 2 × ZMod 2)
abbrev Coordinates := Word × Word

def wordCode (a : Word) : ℕ := a.1.val + 2 * a.2.1.val + 4 * a.2.2.val

def code (x : Coordinates) : ℕ := 8 * wordCode x.1 + wordCode x.2

def dot (a b : Word) : ZMod 2 := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def quadratic (x : Coordinates) : ZMod 2 := dot x.1 x.2

lemma code_zero : code 0 = 0 := rfl

lemma wordCode_lt (a : Word) : wordCode a < 8 := by
  exact (show ∀ a : Word, wordCode a < 8 by decide) a

lemma wordCode_inj : ∀ a b : Word, wordCode a = wordCode b → a = b := by decide

lemma code_inj : Function.Injective code := by
  intro x y h
  have hx := wordCode_lt x.2
  have hy := wordCode_lt y.2
  unfold code at h
  exact Prod.ext (wordCode_inj _ _ (by omega)) (wordCode_inj _ _ (by omega))

lemma scalar_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma binary_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul]
  exact (zero_smul (ZMod 2) x)

/-- The ordered pair `x < y < x+y` representing a singular two-space. -/
abbrev PlaneKey :=
  {p : Coordinates × Coordinates //
    0 < code p.1 ∧ code p.1 < code p.2 ∧ code p.2 < code (p.1 + p.2) ∧
    quadratic p.1 = 0 ∧ quadratic p.2 = 0 ∧ quadratic (p.1 + p.2) = 0}

def PlaneKey.contains (s : PlaneKey) (x : Coordinates) : Prop :=
  x = s.1.1 ∨ x = s.1.2 ∨ x = s.1.1 + s.1.2

instance (s : PlaneKey) (x : Coordinates) : Decidable (s.contains x) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _ ∨ _ = _))

set_option maxRecDepth 8192 in
lemma card_planeKey : Fintype.card PlaneKey = 105 := by decide +kernel

def wordEquiv : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] Word where
  toFun f := (f 0, f 1, f 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  {Q : QuadraticForm (ZMod 2) V}

/-- Transport a split rank-three quadratic space to the finite model. -/
theorem exists_coordinates [FiniteDimensional (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3) :
    ∃ e : V ≃ₗ[ZMod 2] Coordinates, ∀ x, Q x = quadratic (e x) := by
  obtain ⟨e, he⟩ := exists_split_coordinates (n := 3) hV Q hQ
  refine ⟨e.trans (wordEquiv.prodCongr wordEquiv), fun x => ?_⟩
  change Q x = (e x).1 0 * (e x).2 0 + (e x).1 1 * (e x).2 1 + (e x).1 2 * (e x).2 2
  simpa only [Fin.sum_univ_three, add_assoc] using he x

lemma mem_span_pair_binary {x y z : V} :
    z ∈ Submodule.span (ZMod 2) {x, y} ↔ z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    rcases scalar_zero_or_one a with rfl | rfl <;>
      rcases scalar_zero_or_one b with rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

lemma finrank_span_pair_binary {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {x, y}) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![x, y] := by
    apply linearIndependent_fin2.mpr
    refine ⟨hy, fun a => ?_⟩
    rcases scalar_zero_or_one a with rfl | rfl
    · simpa using hx.symm
    · simpa using hxy.symm
  have hrange : Set.range (![x, y] : Fin 2 → V) = {x, y} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  calc
    _ = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range ![x, y])) :=
      congrArg (fun s : Set V => Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) s)) hrange.symm
    _ = 2 := (finrank_span_eq_card hli).trans (Fintype.card_fin 2)

/-- Pull the span of the ordered generators back to the polar space. -/
def planeOfKey (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (s : PlaneKey) : IsotropicSpace Q 2 := by
  let x := e.symm s.1.1
  let y := e.symm s.1.2
  have hx : x ≠ 0 := by
    intro h
    have h0 := congrArg e h
    simp [x] at h0
    have hc := s.2.1
    rw [h0, code_zero] at hc
    exact (Nat.lt_irrefl 0 hc)
  have hxy : x ≠ y := by
    intro h
    have h0 := congrArg e h
    simp [x, y] at h0
    exact (ne_of_lt s.2.2.1) (congrArg code h0)
  have hy : y ≠ 0 := by
    intro h
    have h0 := congrArg e h
    simp [y] at h0
    have hc := s.2.2.1
    rw [h0, code_zero] at hc
    omega
  refine ⟨⟨Submodule.span (ZMod 2) {x, y}, finrank_span_pair_binary hx hy hxy⟩, ?_⟩
  intro z hz
  rcases mem_span_pair_binary.mp hz with rfl | rfl | rfl | rfl
  · exact map_zero Q
  · simpa [he, x] using s.2.2.2.2.1
  · simpa [he, y] using s.2.2.2.2.2.1
  · simpa [he, x, y] using s.2.2.2.2.2.2

lemma mem_planeOfKey (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (s : PlaneKey) (z : V) :
    z ∈ (planeOfKey e he s).1.carrier ↔ e z = 0 ∨ s.contains (e z) := by
  change z ∈ Submodule.span (ZMod 2) {e.symm s.1.1, e.symm s.1.2} ↔ _
  rw [mem_span_pair_binary, ← e.symm.map_add]
  simp [PlaneKey.contains, ← e.eq_symm_apply]

lemma code_pos_of_ne_zero {x : Coordinates} (hx : x ≠ 0) : 0 < code x :=
  Nat.pos_of_ne_zero (fun h => hx (code_inj (h.trans code_zero.symm)))

/-- Every pair of independent binary vectors can be put in canonical
order by choosing the two smallest nonzero vectors of its span. -/
lemma exists_ordered_pair (x y : Coordinates) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃ a b : Coordinates, 0 < code a ∧ code a < code b ∧ code b < code (a + b) ∧
      ∀ z, (z = x ∨ z = y ∨ z = x + y) ↔ (z = a ∨ z = b ∨ z = a + b) := by
  have sorted (x y : Coordinates) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
      (h : code x < code y) :
      ∃ a b : Coordinates, 0 < code a ∧ code a < code b ∧ code b < code (a + b) ∧
        ∀ z, (z = x ∨ z = y ∨ z = x + y) ↔ (z = a ∨ z = b ∨ z = a + b) := by
    have hxxy : x + (x + y) = y := by rw [← add_assoc, binary_add_self, zero_add]
    have hyxy : y + (x + y) = x := by rw [add_left_comm, binary_add_self, add_zero]
    have hz : x + y ≠ 0 := by
      intro hz
      exact hxy (by simpa [hz] using hxxy)
    have hyz : y ≠ x + y := by
      intro he
      rw [← he, binary_add_self] at hyxy
      exact hx hyxy.symm
    have hxz : x ≠ x + y := by
      intro he
      rw [← he, binary_add_self] at hxxy
      exact hy hxxy.symm
    rcases lt_or_gt_of_ne (fun h => hyz (code_inj h)) with hb | hb
    · exact ⟨x, y, code_pos_of_ne_zero hx, h, hb, fun _ => Iff.rfl⟩
    · rcases lt_or_gt_of_ne (fun h => hxz (code_inj h)) with ha | ha
      · refine ⟨x, x + y, code_pos_of_ne_zero hx, ha, by rwa [hxxy], fun z => ?_⟩
        rw [hxxy]
        tauto
      · refine ⟨x + y, x, code_pos_of_ne_zero hz, ha, ?_, fun z => ?_⟩
        · rwa [add_comm (x + y) x, hxxy]
        · rw [add_comm (x + y) x, hxxy]
          tauto
  rcases lt_or_gt_of_ne (fun h => hxy (code_inj h)) with h | h
  · exact sorted x y hx hy hxy h
  · obtain ⟨a, b, ha, hab, hb, he⟩ := sorted y x hy hx (Ne.symm hxy) h
    refine ⟨a, b, ha, hab, hb, fun z => ?_⟩
    rw [← he, add_comm y x]
    tauto

lemma PlaneKey.first_ne_zero (s : PlaneKey) : s.1.1 ≠ 0 := by
  intro h
  have hpos := s.2.1
  rw [h, code_zero] at hpos
  omega

lemma PlaneKey.second_ne_zero (s : PlaneKey) : s.1.2 ≠ 0 := by
  intro h
  have hl := s.2.2.1
  rw [h, code_zero] at hl
  omega

lemma PlaneKey.eq_of_contains_iff {s t : PlaneKey}
    (he : ∀ x, s.contains x ↔ t.contains x) : s = t := by
  have hmin (s : PlaneKey) (x : Coordinates) (hx : s.contains x) : code s.1.1 ≤ code x := by
    have hxy := s.2.2.1
    have hyz := s.2.2.2.1
    rcases hx with rfl | rfl | rfl <;> omega
  have s₁ : s.contains s.1.1 := Or.inl rfl
  have s₂ : s.contains s.1.2 := Or.inr (Or.inl rfl)
  have t₁ : t.contains t.1.1 := Or.inl rfl
  have t₂ : t.contains t.1.2 := Or.inr (Or.inl rfl)
  have h₁ : s.1.1 = t.1.1 := code_inj (le_antisymm
    (hmin s _ ((he _).mpr t₁)) (hmin t _ ((he _).mp s₁)))
  have hsecond (r : PlaneKey) {x : Coordinates} (hx : r.contains x) (hne : x ≠ r.1.1) :
      code r.1.2 ≤ code x := by
    have hl := r.2.2.2.1
    rcases hx with h | rfl | rfl
    · exact (hne h).elim
    · rfl
    · omega
  have h₂ : s.1.2 = t.1.2 := by
    apply code_inj
    apply le_antisymm
    · refine hsecond s ((he _).mpr t₂) (fun h => ?_)
      exact (ne_of_gt t.2.2.1) (congrArg code (h.trans h₁))
    · refine hsecond t ((he _).mp s₂) (fun h => ?_)
      exact (ne_of_gt s.2.2.1) (congrArg code (h.trans h₁.symm))
  exact Subtype.ext (Prod.ext h₁ h₂)

lemma planeOfKey_injective (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x)) :
    Function.Injective (planeOfKey e he) := by
  intro s t h
  apply PlaneKey.eq_of_contains_iff
  intro z
  by_cases hz : z = 0
  · subst z
    have hnot (s : PlaneKey) : ¬s.contains 0 := by
      intro h0
      have h1 := s.2.1
      have h2 := s.2.2.1
      have h3 := s.2.2.2.1
      rcases h0 with h | h | h
      · rw [← h, code_zero] at h1
        omega
      · rw [← h, code_zero] at h2
        omega
      · rw [← h, code_zero] at h3
        omega
    simp [hnot]
  · have hs := mem_planeOfKey e he s (e.symm z)
    have ht := mem_planeOfKey e he t (e.symm z)
    rw [h] at hs
    simpa only [e.apply_symm_apply, hz, false_or] using hs.symm.trans ht

lemma planeOfKey_surjective (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x)) :
    Function.Surjective (planeOfKey e he) := by
  intro S
  have : FiniteDimensional (ZMod 2) V := Module.Finite.equiv e.symm
  let b := Module.finBasisOfFinrankEq (ZMod 2) S.1.carrier S.1.finrank_eq
  let x := e (b 0 : V)
  let y := e (b 1 : V)
  have hn (i : Fin 2) : e (b i : V) ≠ 0 := by
    intro h
    exact b.ne_zero i (Subtype.ext (e.injective (h.trans e.map_zero.symm)))
  have hxy : x ≠ y := by
    intro h
    have heq := b.injective (Subtype.ext (e.injective h))
    simp at heq
  obtain ⟨u, v, hu, huv, hv, hOrder⟩ := exists_ordered_pair x y (hn 0) (hn 1) hxy
  have hmem (z : V) : z ∈ S.1.carrier ↔ e z = 0 ∨ e z = x ∨ e z = y ∨ e z = x + y := by
    have hspan : S.1.carrier = Submodule.span (ZMod 2) {(b 0 : V), (b 1 : V)} := by
      apply le_antisymm
      · intro z hz
        have hrepr := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
        rw [Fin.sum_univ_two] at hrepr
        exact Submodule.mem_span_pair.mpr ⟨_, _, hrepr⟩
      · apply Submodule.span_le.mpr
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
        exact ⟨(b 0).2, (b 1).2⟩
    rw [hspan, mem_span_pair_binary]
    simp only [x, y, ← e.map_add, ← e.map_zero, e.injective.eq_iff]
  have hsing (z : Coordinates) (hz : z = u ∨ z = v ∨ z = u + v) : quadratic z = 0 := by
    have hz' : e.symm z ∈ S.1.carrier :=
      (hmem _).mpr (Or.inr (by simpa using (hOrder z).mpr hz))
    simpa only [he, e.apply_symm_apply] using S.2 _ hz'
  let key : PlaneKey :=
    ⟨(u, v), hu, huv, hv, hsing u (Or.inl rfl), hsing v (Or.inr (Or.inl rfl)),
      hsing (u + v) (Or.inr (Or.inr rfl))⟩
  refine ⟨key, Subtype.ext (LinFlat.ext (Submodule.ext fun z => ?_))⟩
  rw [mem_planeOfKey, hmem]
  exact or_congr Iff.rfl (hOrder (e z)).symm

/-- Canonical enumeration of the two-spaces of the rank-three quadric. -/
noncomputable def planeEquiv (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x)) :
    PlaneKey ≃ IsotropicSpace Q 2 :=
  Equiv.ofBijective (planeOfKey e he) ⟨planeOfKey_injective e he, planeOfKey_surjective e he⟩

end Grassmann.DegreeOne.Polar.RankThree
