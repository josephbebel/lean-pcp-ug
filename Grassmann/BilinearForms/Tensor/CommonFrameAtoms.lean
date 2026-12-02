import Grassmann.BilinearForms.Tensor.Contractions

/-!
# Segre contraction atoms and their intersections

A contraction atom on `F₂^{p×r×q}` is a fiber of one of the three two-factor contractions
`T ↦ T(a, b, ·)`, `T ↦ T(a, ·, c)`, `T ↦ T(·, b, c)` with `a, b, c` nonzero. This file defines
atoms (`TensorIncidenceAtom`) and Segre frames (`TensorCrossFrame`), and proves that two atoms are
disjoint exactly when their shared factors agree and their fully contracted scalars disagree
(the six lemmas `uv_disjoint_iff`, ..., `uw_vw_disjoint_iff`). From these it proves the rigidity
theorem `exists_frame_of_pairwise_disjoint`: for `p, r, q ≥ 1`, every nonempty pairwise-disjoint
family of atoms belongs to a single Segre frame.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The three two-factor contractions of a three-tensor. -/
inductive SegreMode where
  | uv
  | uw
  | vw
  deriving DecidableEq

/-- A Segre frame: nonzero vectors `a ∈ F₂^p`, `b ∈ F₂^r`, `c ∈ F₂^q`, and for each value of the
shared scalar `T(a, b, c)` one of the three contraction modes. -/
structure TensorCrossFrame (p r q : ℕ) where
  a : NonzeroVector p
  b : NonzeroVector r
  c : NonzeroVector q
  mode : F2 → SegreMode

/-- A contraction atom: the fiber of one of the three two-factor contractions, given by its two
nonzero factors and the value of the contraction. -/
inductive TensorIncidenceAtom (p r q : ℕ) where
  | uv (a : NonzeroVector p) (b : NonzeroVector r) (z : Fin q → F2)
  | uw (a : NonzeroVector p) (c : NonzeroVector q) (y : Fin r → F2)
  | vw (b : NonzeroVector r) (c : NonzeroVector q) (x : Fin p → F2)

namespace TensorIncidenceAtom

/-- The tensor set carried by a contraction atom. -/
def carrier {p r q : ℕ} : TensorIncidenceAtom p r q → Set (TensorSpace p r q)
  | .uv a b z => {T | tensorUVReadout a.1 b.1 T = z}
  | .uw a c y => {T | tensorUWReadout a.1 c.1 T = y}
  | .vw b c x => {T | tensorVWReadout b.1 c.1 T = x}

/-- The mode of a contraction atom. -/
def mode {p r q : ℕ} : TensorIncidenceAtom p r q → SegreMode
  | .uv _ _ _ => .uv
  | .uw _ _ _ => .uw
  | .vw _ _ _ => .vw

/-- An atom belongs to a Segre frame when its two factors are those of the frame and its mode is the
mode the frame selects for the value of the shared scalar on the atom (the contraction of the
atom's value with the frame's third vector). -/
def BelongsToFrame {p r q : ℕ} :
    TensorCrossFrame p r q → TensorIncidenceAtom p r q → Prop
  | frame, .uv a b z =>
      a = frame.a ∧ b = frame.b ∧ frame.mode (dotProduct frame.c.1 z) = .uv
  | frame, .uw a c y =>
      a = frame.a ∧ c = frame.c ∧ frame.mode (dotProduct frame.b.1 y) = .uw
  | frame, .vw b c x =>
      b = frame.b ∧ c = frame.c ∧ frame.mode (dotProduct frame.a.1 x) = .vw

/-- Every `UV` contraction value is realized. -/
theorem tensorUVReadout_surjective {p r q : ℕ} (a : NonzeroVector p)
    (b : NonzeroVector r) :
    Function.Surjective (tensorUVReadout a.1 b.1 : TensorSpace p r q → Fin q → F2) := by
  intro z
  obtain ⟨S, hS⟩ := rowReadoutLinear_surjective (q := q) b.2 z
  obtain ⟨T, hT⟩ := tensorContractU_surjective (q := q) a S
  refine ⟨T, ?_⟩
  rw [tensorUVReadout, hT]
  exact hS

/-- Every `UW` contraction value is realized. -/
theorem tensorUWReadout_surjective {p r q : ℕ} (a : NonzeroVector p)
    (c : NonzeroVector q) :
    Function.Surjective (tensorUWReadout a.1 c.1 : TensorSpace p r q → Fin r → F2) := by
  intro y
  obtain ⟨S, hS⟩ := columnReadout_surjective (p := r) c y
  obtain ⟨T, hT⟩ := tensorContractU_surjective (r := r) a S
  refine ⟨T, ?_⟩
  rw [tensorUWReadout, hT]
  exact hS

/-- Every `VW` contraction value is realized. -/
theorem tensorVWReadout_surjective {p r q : ℕ} (b : NonzeroVector r)
    (c : NonzeroVector q) :
    Function.Surjective (tensorVWReadout b.1 c.1 : TensorSpace p r q → Fin p → F2) := by
  intro x
  obtain ⟨S, hS⟩ := columnReadout_surjective (p := p) c x
  obtain ⟨T, hT⟩ := tensorContractV_surjective (p := p) b S
  refine ⟨T, ?_⟩
  rw [tensorVWReadout, hT]
  exact hS

/-- Distinct `UV` factor pairs give jointly surjective readouts. -/
theorem jointTensorUVReadout_surjective {p r q : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector r)
    (hpairs : (a, b) ≠ (a', b')) :
    Function.Surjective (fun T : TensorSpace p r q =>
      (tensorUVReadout a.1 b.1 T, tensorUVReadout a'.1 b'.1 T)) := by
  by_cases haa' : a = a'
  · subst a'
    have hbb' : b ≠ b' := by
      intro h
      exact hpairs (by simp [h])
    rintro ⟨z, z'⟩
    obtain ⟨S, hS⟩ := jointRowReadout_surjective b.2 b'.2 (by
      intro h
      exact hbb' (Subtype.ext h)) (z, z')
    obtain ⟨T, hT⟩ := tensorContractU_surjective (q := q) a S
    refine ⟨T, ?_⟩
    change (rowReadout b.1 (tensorContractU a.1 T),
      rowReadout b'.1 (tensorContractU a.1 T)) = (z, z')
    rw [hT]
    exact hS
  · rintro ⟨z, z'⟩
    obtain ⟨S, hS⟩ := rowReadoutLinear_surjective (q := q) b.2 z
    obtain ⟨S', hS'⟩ := rowReadoutLinear_surjective (q := q) b'.2 z'
    obtain ⟨T, hT⟩ := jointTensorContractU_surjective a a' haa' (S, S')
    have hfirst := congrArg Prod.fst hT
    have hsecond := congrArg Prod.snd hT
    change tensorContractU a.1 T = S at hfirst
    change tensorContractU a'.1 T = S' at hsecond
    refine ⟨T, ?_⟩
    apply Prod.ext
    · change rowReadout b.1 (tensorContractU a.1 T) = z
      rw [hfirst]
      exact hS
    · change rowReadout b'.1 (tensorContractU a'.1 T) = z'
      rw [hsecond]
      exact hS'

/-- Distinct `UW` factor pairs give jointly surjective readouts. -/
theorem jointTensorUWReadout_surjective {p r q : ℕ}
    (a a' : NonzeroVector p) (c c' : NonzeroVector q)
    (hpairs : (a, c) ≠ (a', c')) :
    Function.Surjective (fun T : TensorSpace p r q =>
      (tensorUWReadout a.1 c.1 T, tensorUWReadout a'.1 c'.1 T)) := by
  by_cases haa' : a = a'
  · subst a'
    have hcc' : c ≠ c' := by
      intro h
      exact hpairs (by simp [h])
    rintro ⟨y, y'⟩
    obtain ⟨S, hS⟩ := jointColumnReadout_surjective (p := r) c c' hcc' (y, y')
    obtain ⟨T, hT⟩ := tensorContractU_surjective (r := r) a S
    refine ⟨T, ?_⟩
    change (columnReadout (tensorContractU a.1 T) c.1,
      columnReadout (tensorContractU a.1 T) c'.1) = (y, y')
    rw [hT]
    exact hS
  · rintro ⟨y, y'⟩
    obtain ⟨S, hS⟩ := columnReadout_surjective (p := r) c y
    obtain ⟨S', hS'⟩ := columnReadout_surjective (p := r) c' y'
    obtain ⟨T, hT⟩ := jointTensorContractU_surjective a a' haa' (S, S')
    have hfirst := congrArg Prod.fst hT
    have hsecond := congrArg Prod.snd hT
    change tensorContractU a.1 T = S at hfirst
    change tensorContractU a'.1 T = S' at hsecond
    refine ⟨T, ?_⟩
    apply Prod.ext
    · change columnReadout (tensorContractU a.1 T) c.1 = y
      rw [hfirst]
      exact hS
    · change columnReadout (tensorContractU a'.1 T) c'.1 = y'
      rw [hsecond]
      exact hS'

/-- Distinct `VW` factor pairs give jointly surjective readouts. -/
theorem jointTensorVWReadout_surjective {p r q : ℕ}
    (b b' : NonzeroVector r) (c c' : NonzeroVector q)
    (hpairs : (b, c) ≠ (b', c')) :
    Function.Surjective (fun T : TensorSpace p r q =>
      (tensorVWReadout b.1 c.1 T, tensorVWReadout b'.1 c'.1 T)) := by
  by_cases hbb' : b = b'
  · subst b'
    have hcc' : c ≠ c' := by
      intro h
      exact hpairs (by simp [h])
    rintro ⟨x, x'⟩
    obtain ⟨S, hS⟩ := jointColumnReadout_surjective (p := p) c c' hcc' (x, x')
    obtain ⟨T, hT⟩ := tensorContractV_surjective (p := p) b S
    refine ⟨T, ?_⟩
    change (columnReadout (tensorContractV b.1 T) c.1,
      columnReadout (tensorContractV b.1 T) c'.1) = (x, x')
    rw [hT]
    exact hS
  · rintro ⟨x, x'⟩
    obtain ⟨S, hS⟩ := columnReadout_surjective (p := p) c x
    obtain ⟨S', hS'⟩ := columnReadout_surjective (p := p) c' x'
    obtain ⟨T, hT⟩ := jointTensorContractV_surjective b b' hbb' (S, S')
    have hfirst := congrArg Prod.fst hT
    have hsecond := congrArg Prod.snd hT
    change tensorContractV b.1 T = S at hfirst
    change tensorContractV b'.1 T = S' at hsecond
    refine ⟨T, ?_⟩
    apply Prod.ext
    · change columnReadout (tensorContractV b.1 T) c.1 = x
      rw [hfirst]
      exact hS
    · change columnReadout (tensorContractV b'.1 T) c'.1 = x'
      rw [hsecond]
      exact hS'

/-- Same-mode `UV` atoms are disjoint exactly when their factor pair agrees and
their output labels differ. -/
theorem uv_disjoint_iff {p r q : ℕ} (a a' : NonzeroVector p)
    (b b' : NonzeroVector r) (z z' : Fin q → F2) :
    Disjoint (carrier (.uv a b z)) (carrier (.uv a' b' z')) ↔
      a = a' ∧ b = b' ∧ z ≠ z' := by
  constructor
  · intro hdisjoint
    have hpairs : (a, b) = (a', b') := by
      by_contra hne
      obtain ⟨T, hT⟩ := jointTensorUVReadout_surjective a a' b b' hne (z, z')
      exact (Set.disjoint_left.1 hdisjoint (congrArg Prod.fst hT)
        (congrArg Prod.snd hT)).elim
    rcases Prod.ext_iff.mp hpairs with ⟨haa', hbb'⟩
    change a = a' at haa'
    change b = b' at hbb'
    subst a'
    subst b'
    refine ⟨rfl, rfl, ?_⟩
    intro hzz'
    subst z'
    obtain ⟨T, hT⟩ := tensorUVReadout_surjective a b z
    exact Set.disjoint_left.1 hdisjoint hT hT
  · rintro ⟨rfl, rfl, hzz'⟩
    refine Set.disjoint_left.2 ?_
    intro T hT hT'
    exact hzz' (hT.symm.trans hT')

/-- Two `UW` atoms are disjoint exactly when their factor pairs agree and their values differ. -/
theorem uw_disjoint_iff {p r q : ℕ} (a a' : NonzeroVector p)
    (c c' : NonzeroVector q) (y y' : Fin r → F2) :
    Disjoint (carrier (.uw a c y)) (carrier (.uw a' c' y')) ↔
      a = a' ∧ c = c' ∧ y ≠ y' := by
  constructor
  · intro hdisjoint
    have hpairs : (a, c) = (a', c') := by
      by_contra hne
      obtain ⟨T, hT⟩ := jointTensorUWReadout_surjective a a' c c' hne (y, y')
      exact (Set.disjoint_left.1 hdisjoint (congrArg Prod.fst hT)
        (congrArg Prod.snd hT)).elim
    rcases Prod.ext_iff.mp hpairs with ⟨haa', hcc'⟩
    change a = a' at haa'
    change c = c' at hcc'
    subst a'
    subst c'
    refine ⟨rfl, rfl, ?_⟩
    intro hyy'
    subst y'
    obtain ⟨T, hT⟩ := tensorUWReadout_surjective a c y
    exact Set.disjoint_left.1 hdisjoint hT hT
  · rintro ⟨rfl, rfl, hyy'⟩
    refine Set.disjoint_left.2 ?_
    intro T hT hT'
    exact hyy' (hT.symm.trans hT')

/-- Two `VW` atoms are disjoint exactly when their factor pairs agree and their values differ. -/
theorem vw_disjoint_iff {p r q : ℕ} (b b' : NonzeroVector r)
    (c c' : NonzeroVector q) (x x' : Fin p → F2) :
    Disjoint (carrier (.vw b c x)) (carrier (.vw b' c' x')) ↔
      b = b' ∧ c = c' ∧ x ≠ x' := by
  constructor
  · intro hdisjoint
    have hpairs : (b, c) = (b', c') := by
      by_contra hne
      obtain ⟨T, hT⟩ := jointTensorVWReadout_surjective b b' c c' hne (x, x')
      exact (Set.disjoint_left.1 hdisjoint (congrArg Prod.fst hT)
        (congrArg Prod.snd hT)).elim
    rcases Prod.ext_iff.mp hpairs with ⟨hbb', hcc'⟩
    change b = b' at hbb'
    change c = c' at hcc'
    subst b'
    subst c'
    refine ⟨rfl, rfl, ?_⟩
    intro hxx'
    subst x'
    obtain ⟨T, hT⟩ := tensorVWReadout_surjective b c x
    exact Set.disjoint_left.1 hdisjoint hT hT
  · rintro ⟨rfl, rfl, hxx'⟩
    refine Set.disjoint_left.2 ?_
    intro T hT hT'
    exact hxx' (hT.symm.trans hT')

/-- A `UV` atom and a `UW` atom are disjoint exactly when their `U` factors
agree and their shared scalar constraints disagree. -/
theorem uv_uw_disjoint_iff {p r q : ℕ} (a a' : NonzeroVector p)
    (b : NonzeroVector r) (c : NonzeroVector q)
    (z : Fin q → F2) (y : Fin r → F2) :
    Disjoint (carrier (.uv a b z)) (carrier (.uw a' c y)) ↔
      a = a' ∧ dotProduct c.1 z ≠ dotProduct b.1 y := by
  constructor
  · intro hdisjoint
    have haa' : a = a' := by
      by_contra hne
      obtain ⟨S, hS⟩ := rowReadoutLinear_surjective (q := q) b.2 z
      obtain ⟨S', hS'⟩ := columnReadout_surjective (p := r) c y
      obtain ⟨T, hT⟩ := jointTensorContractU_surjective a a' hne (S, S')
      have hfirst := congrArg Prod.fst hT
      have hsecond := congrArg Prod.snd hT
      change tensorContractU a.1 T = S at hfirst
      change tensorContractU a'.1 T = S' at hsecond
      have huv : T ∈ carrier (.uv a b z) := by
        change rowReadout b.1 (tensorContractU a.1 T) = z
        rw [hfirst]
        exact hS
      have huw : T ∈ carrier (.uw a' c y) := by
        change columnReadout (tensorContractU a'.1 T) c.1 = y
        rw [hsecond]
        exact hS'
      exact (Set.disjoint_left.1 hdisjoint huv huw).elim
    subst a'
    refine ⟨rfl, ?_⟩
    intro hcompatible
    let pair : CompatibleRowColumn b.1 c.1 := ⟨(z, y), by
      change dotProduct c.1 z + dotProduct b.1 y = 0
      rw [hcompatible]
      exact f2_add_self _⟩
    obtain ⟨S, hS⟩ := rowColumnReadoutLinear_surjective b c pair
    obtain ⟨T, hT⟩ := tensorContractU_surjective (q := q) a S
    have hpair := congrArg Subtype.val hS
    have huv : T ∈ carrier (.uv a b z) := by
      change rowReadout b.1 (tensorContractU a.1 T) = z
      rw [hT]
      exact congrArg Prod.fst hpair
    have huw : T ∈ carrier (.uw a c y) := by
      change columnReadout (tensorContractU a.1 T) c.1 = y
      rw [hT]
      exact congrArg Prod.snd hpair
    exact Set.disjoint_left.1 hdisjoint huv huw
  · rintro ⟨rfl, hincompatible⟩
    refine Set.disjoint_left.2 ?_
    intro T huv huw
    apply hincompatible
    rw [← huv, ← huw]
    exact dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout a.1 b.1 c.1 T

/-- A `UV` atom and a `VW` atom are disjoint exactly when their `V` factors
agree and their shared scalar constraints disagree. -/
theorem uv_vw_disjoint_iff {p r q : ℕ} (a : NonzeroVector p)
    (b b' : NonzeroVector r) (c : NonzeroVector q)
    (z : Fin q → F2) (x : Fin p → F2) :
    Disjoint (carrier (.uv a b z)) (carrier (.vw b' c x)) ↔
      b = b' ∧ dotProduct c.1 z ≠ dotProduct a.1 x := by
  constructor
  · intro hdisjoint
    have hbb' : b = b' := by
      by_contra hne
      obtain ⟨S, hS⟩ := rowReadoutLinear_surjective (q := q) a.2 z
      obtain ⟨S', hS'⟩ := columnReadout_surjective (p := p) c x
      obtain ⟨T, hT⟩ := jointTensorContractV_surjective b b' hne (S, S')
      have hfirst := congrArg Prod.fst hT
      have hsecond := congrArg Prod.snd hT
      change tensorContractV b.1 T = S at hfirst
      change tensorContractV b'.1 T = S' at hsecond
      have huv : T ∈ carrier (.uv a b z) := by
        change tensorUVReadout a.1 b.1 T = z
        rw [tensorUVReadout_eq_rowReadout_contractV]
        rw [hfirst]
        exact hS
      have hvw : T ∈ carrier (.vw b' c x) := by
        change columnReadout (tensorContractV b'.1 T) c.1 = x
        rw [hsecond]
        exact hS'
      exact (Set.disjoint_left.1 hdisjoint huv hvw).elim
    subst b'
    refine ⟨rfl, ?_⟩
    intro hcompatible
    let pair : CompatibleRowColumn a.1 c.1 := ⟨(z, x), by
      change dotProduct c.1 z + dotProduct a.1 x = 0
      rw [hcompatible]
      exact f2_add_self _⟩
    obtain ⟨S, hS⟩ := rowColumnReadoutLinear_surjective a c pair
    obtain ⟨T, hT⟩ := tensorContractV_surjective (p := p) b S
    have hpair := congrArg Subtype.val hS
    have huv : T ∈ carrier (.uv a b z) := by
      change tensorUVReadout a.1 b.1 T = z
      rw [tensorUVReadout_eq_rowReadout_contractV, hT]
      exact congrArg Prod.fst hpair
    have hvw : T ∈ carrier (.vw b c x) := by
      change columnReadout (tensorContractV b.1 T) c.1 = x
      rw [hT]
      exact congrArg Prod.snd hpair
    exact Set.disjoint_left.1 hdisjoint huv hvw
  · rintro ⟨rfl, hincompatible⟩
    refine Set.disjoint_left.2 ?_
    intro T huv hvw
    apply hincompatible
    rw [← huv, ← hvw]
    exact dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout a.1 b.1 c.1 T

/-- A `UW` atom and a `VW` atom are disjoint exactly when their `W` factors
agree and their shared scalar constraints disagree. -/
theorem uw_vw_disjoint_iff {p r q : ℕ} (a : NonzeroVector p)
    (b : NonzeroVector r) (c c' : NonzeroVector q)
    (y : Fin r → F2) (x : Fin p → F2) :
    Disjoint (carrier (.uw a c y)) (carrier (.vw b c' x)) ↔
      c = c' ∧ dotProduct b.1 y ≠ dotProduct a.1 x := by
  constructor
  · intro hdisjoint
    have hcc' : c = c' := by
      by_contra hne
      obtain ⟨S, hS⟩ := rowReadoutLinear_surjective (q := r) a.2 y
      obtain ⟨S', hS'⟩ := columnReadout_surjective (p := p) b x
      obtain ⟨T, hT⟩ := jointTensorContractW_surjective c c' hne (S, S')
      have hfirst := congrArg Prod.fst hT
      have hsecond := congrArg Prod.snd hT
      change tensorContractW c.1 T = S at hfirst
      change tensorContractW c'.1 T = S' at hsecond
      have huw : T ∈ carrier (.uw a c y) := by
        change tensorUWReadout a.1 c.1 T = y
        rw [tensorUWReadout_eq_rowReadout_contractW, hfirst]
        exact hS
      have hvw : T ∈ carrier (.vw b c' x) := by
        change tensorVWReadout b.1 c'.1 T = x
        rw [tensorVWReadout_eq_columnReadout_contractW, hsecond]
        exact hS'
      exact (Set.disjoint_left.1 hdisjoint huw hvw).elim
    subst c'
    refine ⟨rfl, ?_⟩
    intro hcompatible
    let pair : CompatibleRowColumn a.1 b.1 := ⟨(y, x), by
      change dotProduct b.1 y + dotProduct a.1 x = 0
      rw [hcompatible]
      exact f2_add_self _⟩
    obtain ⟨S, hS⟩ := rowColumnReadoutLinear_surjective a b pair
    obtain ⟨T, hT⟩ := tensorContractW_surjective (r := r) c S
    have hpair := congrArg Subtype.val hS
    have huw : T ∈ carrier (.uw a c y) := by
      change tensorUWReadout a.1 c.1 T = y
      rw [tensorUWReadout_eq_rowReadout_contractW, hT]
      exact congrArg Prod.fst hpair
    have hvw : T ∈ carrier (.vw b c x) := by
      change tensorVWReadout b.1 c.1 T = x
      rw [tensorVWReadout_eq_columnReadout_contractW, hT]
      exact congrArg Prod.snd hpair
    exact Set.disjoint_left.1 hdisjoint huw hvw
  · rintro ⟨rfl, hincompatible⟩
    refine Set.disjoint_left.2 ?_
    intro T huw hvw
    apply hincompatible
    rw [← huw, ← hvw]
    exact dotProduct_tensorUWReadout_eq_dotProduct_tensorVWReadout a.1 b.1 c.1 T

/-- The first coordinate vector `e₀`, a nonzero vector of `F₂^n` for `n ≥ 1`. -/
def tensorFirstCoordinateNonzeroVector (n : ℕ) (hn : 1 ≤ n) : NonzeroVector n :=
  ⟨Pi.single ⟨0, hn⟩ 1, by
    intro hzero
    have hcoordinate := congrFun hzero ⟨0, hn⟩
    simp at hcoordinate⟩

/-- Rigidity of disjoint atoms: for `p, r, q ≥ 1`, every nonempty pairwise-disjoint family of
contraction atoms belongs to one Segre frame. -/
theorem exists_frame_of_pairwise_disjoint {p r q : ℕ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (atoms : Set (TensorIncidenceAtom p r q)) (hnonempty : atoms.Nonempty)
    (hdisjoint : atoms.Pairwise fun atom atom' => Disjoint atom.carrier atom'.carrier) :
    ∃ frame : TensorCrossFrame p r q,
      ∀ atom ∈ atoms, atom.BelongsToFrame frame := by
  by_cases huv : ∃ a b z, TensorIncidenceAtom.uv a b z ∈ atoms
  · obtain ⟨a, b, z, hz⟩ := huv
    have allUV : ∀ a' b' z', TensorIncidenceAtom.uv a' b' z' ∈ atoms →
        a' = a ∧ b' = b := by
      intro a' b' z' hz'
      by_cases heq : TensorIncidenceAtom.uv a' b' z' = .uv a b z
      · cases heq
        exact ⟨rfl, rfl⟩
      · have h := (uv_disjoint_iff a' a b' b z' z).1 (hdisjoint hz' hz heq)
        exact ⟨h.1, h.2.1⟩
    by_cases huw : ∃ a' c y, TensorIncidenceAtom.uw a' c y ∈ atoms
    · obtain ⟨a', c, y, hy⟩ := huw
      have haa' : a = a' :=
        ((uv_uw_disjoint_iff a a' b c z y).1 (hdisjoint hz hy (by simp))).1
      subst a'
      have allUW : ∀ a' c' y', TensorIncidenceAtom.uw a' c' y' ∈ atoms →
          a' = a ∧ c' = c := by
        intro a' c' y' hy'
        by_cases heq : TensorIncidenceAtom.uw a' c' y' = .uw a c y
        · cases heq
          exact ⟨rfl, rfl⟩
        · have h := (uw_disjoint_iff a' a c' c y' y).1 (hdisjoint hy' hy heq)
          exact ⟨h.1, h.2.1⟩
      have hbits : dotProduct c.1 z ≠ dotProduct b.1 y :=
        ((uv_uw_disjoint_iff a a b c z y).1 (hdisjoint hz hy (by simp))).2
      have noVW : ¬∃ b' c' x, TensorIncidenceAtom.vw b' c' x ∈ atoms := by
        rintro ⟨b', c', x, hx⟩
        have huv_vw := (uv_vw_disjoint_iff a b b' c' z x).1
          (hdisjoint hz hx (by simp))
        have huw_vw := (uw_vw_disjoint_iff a b' c c' y x).1
          (hdisjoint hy hx (by simp))
        rcases huv_vw with ⟨hbb', hzx⟩
        rcases huw_vw with ⟨hcc', hyx⟩
        subst b'
        subst c'
        have hyEq : dotProduct b.1 y = dotProduct c.1 z + 1 :=
          (f2_eq_add_one_iff_ne _ _).2 hbits.symm
        have hxEq : dotProduct a.1 x = dotProduct c.1 z + 1 :=
          (f2_eq_add_one_iff_ne _ _).2 hzx.symm
        exact hyx (hyEq.trans hxEq.symm)
      let frame : TensorCrossFrame p r q :=
        ⟨a, b, c, fun s => if s = dotProduct c.1 z then .uv else .uw⟩
      refine ⟨frame, ?_⟩
      intro atom hatom
      cases atom with
      | uv a' b' z' =>
          rcases allUV a' b' z' hatom with ⟨ha', hb'⟩
          have hz'y : dotProduct c.1 z' ≠ dotProduct b.1 y :=
            by
              have hraw := ((uv_uw_disjoint_iff a' a b' c z' y).1
                (hdisjoint hatom hy (by simp))).2
              simpa only [ha', hb'] using hraw
          have hz'Eq : dotProduct c.1 z' = dotProduct c.1 z := by
            have hz'Opp : dotProduct c.1 z' = dotProduct b.1 y + 1 :=
              (f2_eq_add_one_iff_ne _ _).2 hz'y
            have hzOpp : dotProduct c.1 z = dotProduct b.1 y + 1 :=
              (f2_eq_add_one_iff_ne _ _).2 hbits
            exact hz'Opp.trans hzOpp.symm
          exact ⟨ha', hb', by simp [frame, hz'Eq]⟩
      | uw a' c' y' =>
          rcases allUW a' c' y' hatom with ⟨ha', hc'⟩
          have hzy' : dotProduct c.1 z ≠ dotProduct b.1 y' :=
            by
              have hraw := ((uv_uw_disjoint_iff a a' b c' z y').1
                (hdisjoint hz hatom (by simp))).2
              simpa only [ha', hc'] using hraw
          exact ⟨ha', hc', by simp [frame, hzy'.symm]⟩
      | vw b' c' x => exact (noVW ⟨b', c', x, hatom⟩).elim
    · by_cases hvw : ∃ b' c x, TensorIncidenceAtom.vw b' c x ∈ atoms
      · obtain ⟨b', c, x, hx⟩ := hvw
        have hbb' : b = b' :=
          ((uv_vw_disjoint_iff a b b' c z x).1 (hdisjoint hz hx (by simp))).1
        subst b'
        have allVW : ∀ b' c' x', TensorIncidenceAtom.vw b' c' x' ∈ atoms →
            b' = b ∧ c' = c := by
          intro b' c' x' hx'
          by_cases heq : TensorIncidenceAtom.vw b' c' x' = .vw b c x
          · cases heq
            exact ⟨rfl, rfl⟩
          · have h := (vw_disjoint_iff b' b c' c x' x).1 (hdisjoint hx' hx heq)
            exact ⟨h.1, h.2.1⟩
        have hbits : dotProduct c.1 z ≠ dotProduct a.1 x :=
          ((uv_vw_disjoint_iff a b b c z x).1 (hdisjoint hz hx (by simp))).2
        let frame : TensorCrossFrame p r q :=
          ⟨a, b, c, fun s => if s = dotProduct c.1 z then .uv else .vw⟩
        refine ⟨frame, ?_⟩
        intro atom hatom
        cases atom with
        | uv a' b' z' =>
            rcases allUV a' b' z' hatom with ⟨ha', hb'⟩
            have hz'x : dotProduct c.1 z' ≠ dotProduct a.1 x :=
              by
                have hraw := ((uv_vw_disjoint_iff a' b' b c z' x).1
                  (hdisjoint hatom hx (by simp))).2
                simpa only [ha', hb'] using hraw
            have hz'Eq : dotProduct c.1 z' = dotProduct c.1 z := by
              have hz'Opp := (f2_eq_add_one_iff_ne _ _).2 hz'x
              have hzOpp := (f2_eq_add_one_iff_ne _ _).2 hbits
              exact hz'Opp.trans hzOpp.symm
            exact ⟨ha', hb', by simp [frame, hz'Eq]⟩
        | uw a' c' y => exact (huw ⟨a', c', y, hatom⟩).elim
        | vw b' c' x' =>
            rcases allVW b' c' x' hatom with ⟨hb', hc'⟩
            have hzx' : dotProduct c.1 z ≠ dotProduct a.1 x' :=
              by
                have hraw := ((uv_vw_disjoint_iff a b b' c' z x').1
                  (hdisjoint hz hatom (by simp))).2
                simpa only [hb', hc'] using hraw
            exact ⟨hb', hc', by simp [frame, hzx'.symm]⟩
      · let c := tensorFirstCoordinateNonzeroVector q hq
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uv⟩
        refine ⟨frame, ?_⟩
        intro atom hatom
        cases atom with
        | uv a' b' z' =>
            rcases allUV a' b' z' hatom with ⟨ha', hb'⟩
            exact ⟨ha', hb', by simp [frame]⟩
        | uw a' c' y => exact (huw ⟨a', c', y, hatom⟩).elim
        | vw b' c' x => exact (hvw ⟨b', c', x, hatom⟩).elim
  · by_cases huw : ∃ a c y, TensorIncidenceAtom.uw a c y ∈ atoms
    · obtain ⟨a, c, y, hy⟩ := huw
      have allUW : ∀ a' c' y', TensorIncidenceAtom.uw a' c' y' ∈ atoms →
          a' = a ∧ c' = c := by
        intro a' c' y' hy'
        by_cases heq : TensorIncidenceAtom.uw a' c' y' = .uw a c y
        · cases heq
          exact ⟨rfl, rfl⟩
        · have h := (uw_disjoint_iff a' a c' c y' y).1 (hdisjoint hy' hy heq)
          exact ⟨h.1, h.2.1⟩
      by_cases hvw : ∃ b c' x, TensorIncidenceAtom.vw b c' x ∈ atoms
      · obtain ⟨b, c', x, hx⟩ := hvw
        have hcc' : c = c' :=
          ((uw_vw_disjoint_iff a b c c' y x).1 (hdisjoint hy hx (by simp))).1
        subst c'
        have allVW : ∀ b' c' x', TensorIncidenceAtom.vw b' c' x' ∈ atoms →
            b' = b ∧ c' = c := by
          intro b' c' x' hx'
          by_cases heq : TensorIncidenceAtom.vw b' c' x' = .vw b c x
          · cases heq
            exact ⟨rfl, rfl⟩
          · have h := (vw_disjoint_iff b' b c' c x' x).1 (hdisjoint hx' hx heq)
            exact ⟨h.1, h.2.1⟩
        have hbits : dotProduct b.1 y ≠ dotProduct a.1 x :=
          ((uw_vw_disjoint_iff a b c c y x).1 (hdisjoint hy hx (by simp))).2
        let frame : TensorCrossFrame p r q :=
          ⟨a, b, c, fun s => if s = dotProduct b.1 y then .uw else .vw⟩
        refine ⟨frame, ?_⟩
        intro atom hatom
        cases atom with
        | uv a' b' z => exact (huv ⟨a', b', z, hatom⟩).elim
        | uw a' c' y' =>
            rcases allUW a' c' y' hatom with ⟨ha', hc'⟩
            have hy'x : dotProduct b.1 y' ≠ dotProduct a.1 x :=
              by
                have hraw := ((uw_vw_disjoint_iff a' b c' c y' x).1
                  (hdisjoint hatom hx (by simp))).2
                simpa only [ha', hc'] using hraw
            have hy'Eq : dotProduct b.1 y' = dotProduct b.1 y := by
              have hy'Opp := (f2_eq_add_one_iff_ne _ _).2 hy'x
              have hyOpp := (f2_eq_add_one_iff_ne _ _).2 hbits
              exact hy'Opp.trans hyOpp.symm
            exact ⟨ha', hc', by simp [frame, hy'Eq]⟩
        | vw b' c' x' =>
            rcases allVW b' c' x' hatom with ⟨hb', hc'⟩
            have hyx' : dotProduct b.1 y ≠ dotProduct a.1 x' :=
              by
                have hraw := ((uw_vw_disjoint_iff a b' c c' y x').1
                  (hdisjoint hy hatom (by simp))).2
                simpa only [hb', hc'] using hraw
            exact ⟨hb', hc', by simp [frame, hyx'.symm]⟩
      · let b := tensorFirstCoordinateNonzeroVector r hr
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uw⟩
        refine ⟨frame, ?_⟩
        intro atom hatom
        cases atom with
        | uv a' b' z => exact (huv ⟨a', b', z, hatom⟩).elim
        | uw a' c' y' =>
            rcases allUW a' c' y' hatom with ⟨ha', hc'⟩
            exact ⟨ha', hc', by simp [frame]⟩
        | vw b' c' x => exact (hvw ⟨b', c', x, hatom⟩).elim
    · obtain ⟨atom, hatom⟩ := hnonempty
      cases atom with
      | uv a b z => exact (huv ⟨a, b, z, hatom⟩).elim
      | uw a c y => exact (huw ⟨a, c, y, hatom⟩).elim
      | vw b c x =>
          have allVW : ∀ b' c' x', TensorIncidenceAtom.vw b' c' x' ∈ atoms →
              b' = b ∧ c' = c := by
            intro b' c' x' hx'
            by_cases heq : TensorIncidenceAtom.vw b' c' x' = .vw b c x
            · cases heq
              exact ⟨rfl, rfl⟩
            · have h := (vw_disjoint_iff b' b c' c x' x).1
                (hdisjoint hx' hatom heq)
              exact ⟨h.1, h.2.1⟩
          let a := tensorFirstCoordinateNonzeroVector p hp
          let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .vw⟩
          refine ⟨frame, ?_⟩
          intro atom' hatom'
          cases atom' with
          | uv a' b' z => exact (huv ⟨a', b', z, hatom'⟩).elim
          | uw a' c' y => exact (huw ⟨a', c', y, hatom'⟩).elim
          | vw b' c' x' =>
              rcases allVW b' c' x' hatom' with ⟨hb', hc'⟩
              exact ⟨hb', hc', by simp [frame]⟩

end TensorIncidenceAtom

end
end Grassmann.BilinearForms
