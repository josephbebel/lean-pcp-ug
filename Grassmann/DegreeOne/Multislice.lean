import Grassmann.DegreeOne.Basic
import Grassmann.DegreeOne.SmallSymmetricGroups
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Multislice permutation coordinates

Fixed-multiplicity colourings, their parametrization by permutations, and the transport of Boolean degree-one representations.
-/

namespace Grassmann.DegreeOne

noncomputable section

open scoped BigOperators
open SymmGroup

variable {m : ℕ}

/-- **The multislice `M(k_1,...,k_m)`** (paper §8): colorings of `[n]` (with `n = ∑ k_c`) using
`m` colors, with exactly `k c` coordinates of color `c`. -/
def Multislice (k : Fin m → ℕ) : Type _ :=
  {x : Fin (∑ c, k c) → Fin m // ∀ c, (Finset.univ.filter (fun i => x i = c)).card = k c}

namespace MultisliceTheory

instance instFintypeMultislice {k : Fin m → ℕ} : Fintype (Multislice k) := by
  unfold Multislice; infer_instance

/-- **The coordinate indicator `x_{ic}^+`**: `1` if position `i` has color `c`, else `0`. -/
def colorIndicator {k : Fin m → ℕ} (p : Fin (∑ c, k c) × Fin m) : Multislice k → ℝ :=
  fun x => if x.val p.1 = p.2 then 1 else 0

variable {k : Fin m → ℕ}

/-- A fixed identification of `Σ c, Fin (k c)` with `Fin (∑ c, k c)`, splitting the coordinates
into blocks of sizes `k c`; the bijection is arbitrary, not order-preserving. -/
def baseIndexEquiv : (Σ c : Fin m, Fin (k c)) ≃ Fin (∑ c, k c) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The base coloring of `Fin (∑ c, k c)`: coordinate `i` gets the color `c` of the block of
`baseIndexEquiv` containing it. -/
def baseColor (k : Fin m → ℕ) : Fin (∑ c, k c) → Fin m :=
  fun i => (baseIndexEquiv (k := k)).symm i |>.1

/-- The coordinates of base color `c` are in bijection with `Fin (k c)`. -/
def baseFiberEquiv (c : Fin m) :
    {i : Fin (∑ c, k c) // baseColor k i = c} ≃ Fin (k c) :=
  (Equiv.subtypeEquiv (baseIndexEquiv (k := k)).symm
      (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype c)

/-- The base coloring `baseColor k`, as a point of the multislice `M(k)`. -/
def baseMultislice : Multislice k := {
  val := baseColor k
  property := fun c => by
    simpa [Fintype.card_subtype] using Fintype.card_congr (baseFiberEquiv (k := k) c)
}

lemma baseMultislice_apply (i : Fin (∑ c, k c)) :
    (baseMultislice (k := k)).val i = baseColor k i := rfl

/-- The multislice point `i ↦ baseColor k (π i)` obtained by permuting the base coloring. -/
def permColor (π : Equiv.Perm (Fin (∑ c, k c))) : Multislice k := {
  val := fun i => baseColor k (π i)
  property := fun c => by
    let e : {i : Fin (∑ c, k c) // baseColor k (π i) = c} ≃
        {j : Fin (∑ c, k c) // baseColor k j = c} := {
      toFun := fun i => ⟨π i.1, i.2⟩
      invFun := fun j => ⟨π.symm j.1, by simpa using j.2⟩
      left_inv := by intro i; apply Subtype.ext; simp
      right_inv := by intro j; apply Subtype.ext; simp
    }
    have hb : Fintype.card {j : Fin (∑ c, k c) // baseColor k j = c} = k c := by
      simpa [Fintype.card_subtype] using Fintype.card_congr (baseFiberEquiv (k := k) c)
    simpa [Fintype.card_subtype] using (Fintype.card_congr e).trans hb
}

lemma permColor_apply (π : Equiv.Perm (Fin (∑ c, k c)))
    (i : Fin (∑ c, k c)) : (permColor (k := k) π).val i = baseColor k (π i) := rfl

/-- A permutation `π` with `permColor π = x`, built from bijections between the color classes
of `x` and those of the base coloring. -/
def permToBase (x : Multislice k) : Equiv.Perm (Fin (∑ c, k c)) :=
  Equiv.ofFiberEquiv (fun c =>
    Fintype.equivOfCardEq (by
      have hx : Fintype.card {i : Fin (∑ c, k c) // x.val i = c} = k c := by
        simpa [Fintype.card_subtype] using x.property c
      have hb : Fintype.card {i : Fin (∑ c, k c) // baseColor k i = c} = k c := by
        simpa [Fintype.card_subtype] using Fintype.card_congr (baseFiberEquiv (k := k) c)
      exact hx.trans hb.symm))

lemma baseColor_permToBase (x : Multislice k) (i : Fin (∑ c, k c)) :
    baseColor k (permToBase x i) = x.val i := by
  exact Equiv.ofFiberEquiv_map _ i

lemma permColor_permToBase (x : Multislice k) :
    permColor (k := k) (permToBase x) = x := by
  apply Subtype.ext
  funext i
  exact baseColor_permToBase x i

lemma baseColor_swap (a b : Fin (∑ c, k c))
    (hab : baseColor k a = baseColor k b) (j : Fin (∑ c, k c)) :
    baseColor k ((Equiv.swap a b) j) = baseColor k j := by
  by_cases hja : j = a
  · subst j
    simp [Equiv.swap_apply_left, hab]
  · by_cases hjb : j = b
    · subst j
      simp [Equiv.swap_apply_right, hab]
    · rw [Equiv.swap_apply_def, ite_eq_right hja, ite_eq_right hjb]

lemma permColor_trans_swap (π : Equiv.Perm (Fin (∑ c, k c)))
    (a b : Fin (∑ c, k c))
    (hab : baseColor k a = baseColor k b) :
    permColor (k := k) (π.trans (Equiv.swap a b)) = permColor (k := k) π := by
  apply Subtype.ext
  funext i
  change baseColor k ((Equiv.swap a b) (π i)) = baseColor k (π i)
  exact baseColor_swap a b hab (π i)

/-- The lift of a function on the multislice to the symmetric group: `π ↦ f (permColor π)`. -/
def liftF (f : Multislice k → ℝ) : Equiv.Perm (Fin (∑ c, k c)) → ℝ :=
  fun π => f (permColor (k := k) π)

lemma liftF_permToBase (f : Multislice k → ℝ) (x : Multislice k) :
    liftF (k := k) f (permToBase x) = f x := by
  rw [liftF, permColor_permToBase]

lemma liftF_isBooleanDegreeOne (f : Multislice k → ℝ)
    (hf : IsBooleanDegreeOne (colorIndicator (k := k)) f) :
    IsBooleanDegreeOne (entryIndicator (∑ c, k c)) (liftF (k := k) f) := by
  obtain ⟨hbool, c0, coeff, heq⟩ := hf
  let coeff' : (Fin (∑ c, k c) × Fin (∑ c, k c)) → ℝ := fun p =>
    coeff (p.1, baseColor k p.2)
  refine ⟨fun π => hbool (permColor (k := k) π), c0, coeff', ?_⟩
  intro π
  have hcolor : ∀ i : Fin (∑ c, k c),
      (∑ c : Fin m, coeff (i, c) *
        (if baseColor k (π i) = c then (1 : ℝ) else 0)) =
        coeff (i, baseColor k (π i)) := by
    intro i
    rw [Finset.sum_eq_single (baseColor k (π i))]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  have hentry :
      (∑ p : Fin (∑ c, k c) × Fin (∑ c, k c),
        coeff (p.1, baseColor k p.2) *
          (if π p.1 = p.2 then (1 : ℝ) else 0)) =
        ∑ i : Fin (∑ c, k c), coeff (i, baseColor k (π i)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single (π i)]
    · simp
    · intro j hj hne
      rw [ite_eq_right (Ne.symm hne)]
      simp
    · simp
  change f (permColor (k := k) π) = _
  rw [heq (permColor (k := k) π)]
  change c0 + ∑ p : Fin (∑ c, k c) × Fin m,
      coeff p * (if (permColor (k := k) π).val p.1 = p.2 then 1 else 0) = _
  simp only [permColor_apply]
  rw [Fintype.sum_prod_type]
  change c0 + ∑ i : Fin (∑ c, k c), ∑ b : Fin m,
      coeff (i, b) * (if baseColor k (π i) = b then (1 : ℝ) else 0) = _
  rw [Finset.sum_congr rfl (fun i _ => hcolor i)]
  dsimp [coeff']
  change c0 + ∑ i : Fin (∑ c, k c), coeff (i, baseColor k (π i)) =
    c0 + ∑ p : Fin (∑ c, k c) × Fin (∑ c, k c),
      coeff (p.1, baseColor k p.2) * (if π p.1 = p.2 then (1 : ℝ) else 0)
  rw [← hentry]

lemma row_descends (f : Multislice k → ℝ)
    {i : Fin (∑ c, k c)} {J : Finset (Fin (∑ c, k c))}
    (hrow : liftF (k := k) f = fun π => if π i ∈ J then (1 : ℝ) else 0) :
    ∀ x y : Multislice k, x.val i = y.val i → f x = f y := by
  intro x y hxy
  let πx := permToBase x
  let πy := permToBase y
  let a := πx i
  let b := πy i
  have hab : baseColor k a = baseColor k b := by
    dsimp [a, b]
    rw [baseColor_permToBase, baseColor_permToBase, hxy]
  let ρ : Equiv.Perm (Fin (∑ c, k c)) := Equiv.swap a b
  have hsame : permColor (k := k) (πx.trans ρ) = permColor (k := k) πx := by
    exact permColor_trans_swap πx a b hab
  have hxlift : liftF (k := k) f πx = f x := liftF_permToBase f x
  have hylift : liftF (k := k) f πy = f y := liftF_permToBase f y
  have hrowx := congrFun hrow πx
  have hrowz := congrFun hrow (πx.trans ρ)
  have hrowy := congrFun hrow πy
  calc
    f x = liftF (k := k) f πx := hxlift.symm
    _ = liftF (k := k) f (πx.trans ρ) := by
      unfold liftF
      rw [hsame]
    _ = if (πx.trans ρ) i ∈ J then (1 : ℝ) else 0 := hrowz
    _ = if πy i ∈ J then (1 : ℝ) else 0 := by
      simp [ρ, a, b, Equiv.trans_apply]
    _ = liftF (k := k) f πy := hrowy.symm
    _ = f y := hylift

lemma multislice_color_unique (x : Multislice k) (c : Fin m) (hc : k c = 1)
    {p q : Fin (∑ c, k c)} (hp : x.val p = c) (hq : x.val q = c) : p = q := by
  have hcard : Fintype.card {r : Fin (∑ c, k c) // x.val r = c} = 1 := by
    simpa [Fintype.card_subtype, hc] using x.property c
  obtain ⟨u, hu⟩ := (Fintype.card_eq_one_iff.mp hcard)
  exact congrArg Subtype.val ((hu ⟨p, hp⟩).trans (hu ⟨q, hq⟩).symm)

lemma permToBase_preimage_color (x : Multislice k) (j : Fin (∑ c, k c)) :
    x.val ((permToBase x).symm j) = baseColor k j := by
  have h := baseColor_permToBase x ((permToBase x).symm j)
  simpa using h.symm

lemma column_descends_singleton (f : Multislice k → ℝ)
    {j : Fin (∑ c, k c)} {I : Finset (Fin (∑ c, k c))}
    (hcol : liftF (k := k) f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0)
    (hc : k (baseColor k j) = 1) :
    ∀ x y : Multislice k,
      (∀ i, x.val i = baseColor k j ↔ y.val i = baseColor k j) → f x = f y := by
  intro x y hxy
  let πx := permToBase x
  let πy := permToBase y
  have hxcolor : x.val (πx.symm j) = baseColor k j := by
    exact permToBase_preimage_color x j
  have hycolor : y.val (πy.symm j) = baseColor k j := by
    exact permToBase_preimage_color y j
  have hy_at_x : y.val (πx.symm j) = baseColor k j := (hxy (πx.symm j)).mp hxcolor
  have hpre : πx.symm j = πy.symm j := by
    exact multislice_color_unique y (baseColor k j) hc hy_at_x hycolor
  have hrowx := congrFun hcol πx
  have hrowy := congrFun hcol πy
  calc
    f x = liftF (k := k) f πx := (liftF_permToBase f x).symm
    _ = if πx⁻¹ j ∈ I then (1 : ℝ) else 0 := hrowx
    _ = if πy⁻¹ j ∈ I then (1 : ℝ) else 0 := by
      change (if πx.symm j ∈ I then (1 : ℝ) else 0) =
        if πy.symm j ∈ I then (1 : ℝ) else 0
      rw [hpre]
    _ = liftF (k := k) f πy := hrowy.symm
    _ = f y := liftF_permToBase f y

/-- The map `Fin 2 → α` sending `0 ↦ p` and `1 ↦ q`. -/
def pairMap {α : Type*} (p q : α) : Fin 2 → α :=
  Fin.cases p (fun _ => q)

lemma pairMap_injective {α : Type*} {p q : α} (hpq : p ≠ q) :
    Function.Injective (pairMap p q) := by
  intro u v huv
  fin_cases u
  · fin_cases v
    · rfl
    · exfalso
      change p = q at huv
      exact hpq huv
  · fin_cases v
    · exfalso
      change q = p at huv
      exact hpq huv.symm
    · rfl

lemma exists_perm_map_pair {α : Type*} [Fintype α] {p q r s : α}
    (hpq : p ≠ q) (hrs : r ≠ s) :
    ∃ σ : Equiv.Perm α, σ p = r ∧ σ q = s := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (pairMap p q) (pairMap r s) (pairMap_injective hpq) (pairMap_injective hrs)
  refine ⟨σ, ?_, ?_⟩
  · have h := hσ (0 : Fin 2)
    change σ p = r at h
    exact h
  · have h := hσ (1 : Fin 2)
    change σ q = s at h
    exact h

lemma exists_ne_baseFiber (j : Fin (∑ c, k c))
    (hc : 2 ≤ k (baseColor k j)) :
    ∃ j' : Fin (∑ c, k c), baseColor k j' = baseColor k j ∧ j' ≠ j := by
  let c := baseColor k j
  have hc' : 2 ≤ k c := by simpa [c] using hc
  let u : Fin (k c) := baseFiberEquiv (k := k) c ⟨j, rfl⟩
  let z : Fin (k c) := ⟨0, by omega⟩
  let o : Fin (k c) := ⟨1, by omega⟩
  let v : Fin (k c) := if u = z then o else z
  have huv : v ≠ u := by
    by_cases hu : u = z
    · simp [v, hu, z, o]
    · intro hvu
      have hval : u.val = v.val := congrArg Fin.val hvu.symm
      simp [v, hu, z] at hval
      apply hu
      apply Fin.ext
      simpa [z] using hval
  let j' : Fin (∑ c, k c) := ((baseFiberEquiv (k := k) c).symm v).val
  have hj' : baseColor k j' = c := by
    have h := ((baseFiberEquiv (k := k) c).symm v).property
    exact h
  have hjne : j' ≠ j := by
    intro h
    apply huv
    have hs : (baseFiberEquiv (k := k) c).symm v = ⟨j, rfl⟩ := by
      apply Subtype.ext
      simp [j', h]
    have he := congrArg (baseFiberEquiv (k := k) c) hs
    simpa using he
  exact ⟨j', by simpa [c] using hj', hjne⟩

lemma column_membership_constant (f : Multislice k → ℝ)
    {j : Fin (∑ c, k c)} {I : Finset (Fin (∑ c, k c))}
    (hcol : liftF (k := k) f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0)
    (hc : 2 ≤ k (baseColor k j)) :
    ∀ p q : Fin (∑ c, k c), p ∈ I ↔ q ∈ I := by
  intro p q
  by_cases hpq : p = q
  · simp [hpq]
  · obtain ⟨j', hjcolor, hjne⟩ := exists_ne_baseFiber (k := k) j hc
    obtain ⟨σ, hσp, hσq⟩ :=
      exists_perm_map_pair (r := j) (s := j') hpq hjne.symm
    let ρ : Equiv.Perm (Fin (∑ c, k c)) := Equiv.swap j j'
    have hsame : permColor (k := k) (σ.trans ρ) = permColor (k := k) σ := by
      exact permColor_trans_swap σ j j' hjcolor.symm
    have hσ := congrFun hcol σ
    have hσ' := congrFun hcol (σ.trans ρ)
    have hval : (if p ∈ I then (1 : ℝ) else 0) =
        if q ∈ I then (1 : ℝ) else 0 := by
      calc
        (if p ∈ I then (1 : ℝ) else 0) = liftF (k := k) f σ := by
          rw [hσ]
          have hinv : σ⁻¹ j = p := (Equiv.symm_apply_eq σ).2 hσp.symm
          rw [hinv]
        _ = liftF (k := k) f (σ.trans ρ) := by
          unfold liftF
          rw [hsame]
        _ = if q ∈ I then (1 : ℝ) else 0 := by
          rw [hσ']
          have hinv : (σ.trans ρ)⁻¹ j = q := by
            apply (Equiv.symm_apply_eq (σ.trans ρ)).2
            rw [Equiv.trans_apply, hσq]
            simp [ρ]
          rw [hinv]
    by_cases hp : p ∈ I <;> by_cases hq : q ∈ I <;> simp [hp, hq] at hval ⊢

lemma column_descends_constant (f : Multislice k → ℝ)
    {j : Fin (∑ c, k c)} {I : Finset (Fin (∑ c, k c))}
    (hcol : liftF (k := k) f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0)
    (hI : ∀ p q : Fin (∑ c, k c), p ∈ I ↔ q ∈ I) :
    ∀ x y : Multislice k, f x = f y := by
  intro x y
  let πx := permToBase x
  let πy := permToBase y
  have hval : (if πx⁻¹ j ∈ I then (1 : ℝ) else 0) =
      if πy⁻¹ j ∈ I then (1 : ℝ) else 0 := by
    change (if πx.symm j ∈ I then (1 : ℝ) else 0) =
      if πy.symm j ∈ I then (1 : ℝ) else 0
    by_cases hp : πx.symm j ∈ I
    · have hq : πy⁻¹ j ∈ I := (hI _ _).mp hp
      have hq' : πy.symm j ∈ I := hq
      simp [hp, hq']
    · have hq : πy⁻¹ j ∉ I := by
        intro hq
        exact hp ((hI _ _).mpr hq)
      have hq' : πy.symm j ∉ I := hq
      simp [hp, hq']
  have hrowx := congrFun hcol πx
  have hrowy := congrFun hcol πy
  calc
    f x = liftF (k := k) f πx := (liftF_permToBase f x).symm
    _ = if πx⁻¹ j ∈ I then (1 : ℝ) else 0 := hrowx
    _ = if πy⁻¹ j ∈ I then (1 : ℝ) else 0 := hval
    _ = liftF (k := k) f πy := hrowy.symm
    _ = f y := liftF_permToBase f y

end MultisliceTheory

end

end Grassmann.DegreeOne
