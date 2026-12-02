import Slice.FKN.Basic
import Slice.FKN.RandomSubcube
import Slice.SymmetricGroup.Hypercontractivity
import Slice.SymmetricGroup.DegreeOne.Endpoint

/-!
# The degree-one fourth-moment estimate on the multislice

This file proves `fow18_degreeOne_fourth_moment`: on a `ρ`-balanced multislice, every degree-one
function `h` satisfies `E[h⁴] ≤ K · E[h²]²` with `K = 2^40 · ρ⁻²`. This is the hypercontractive
estimate that Filmus, *FKN theorem for the multislice, with applications*, cites from Filmus,
O'Donnell and Wu [FOW18a], and uses in the proof of its main theorem.

The proof fixes a base point `u₀` and lifts `h` to the function `π ↦ h(π · u₀)` on the symmetric
group `S_n`. The action of `S_n` on the multislice is transitive with fibres of equal size, so the
lift has the same moments as `h`. The lift lies in the degree-one subspace spanned by
`Slice.SymmetricGroup.permMonomial`s, and its conditional second moments on singleton
restrictions are at most `ρ⁻¹ · E[h²]`, so it is `ρ⁻¹ · E[h²]`-pseudorandom. The degree-one
hypercontractivity theorem on `S_n` of Filmus–Kindler–Lifshitz–Minzer then gives the bound for
`n ≥ 3`; the full-degree and prefix forms of that theorem cover `n = 1` and `n = 2`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

/-- The lift of a function `h` on the multislice to the symmetric group along the orbit map of
the base point `u₀`: `π ↦ h(π · u₀)`. -/
def actLift {n c : ℕ} {κ : Fin c → ℕ} (u₀ : Multislice n c κ)
    (h : Multislice n c κ → ℝ) : Equiv.Perm (Fin n) → ℝ :=
  fun π => h (permAction π u₀)

theorem actLift_eval {n c : ℕ} {κ : Fin c → ℕ} (u₀ : Multislice n c κ)
    (h : Multislice n c κ → ℝ) (π : Equiv.Perm (Fin n)) :
    actLift u₀ h π = h (permAction π u₀) := rfl

/-- The block of colour `i` in the multislice element `u₀`: the positions `x` with `u₀ x = i`. -/
def colorBlock {n c : ℕ} {κ : Fin c → ℕ} (u₀ : Multislice n c κ) (i : Fin c) :
    Finset (Fin n) := Finset.univ.filter (fun x => u₀.val x = i)

theorem colorBlock_card {n c : ℕ} {κ : Fin c → ℕ} (u₀ : Multislice n c κ)
    (i : Fin c) : (colorBlock u₀ i).card = κ i := by
  exact u₀.property i

/-- The bijection between `Fin n` and ordered `1`-tuples of distinct elements of `Fin n`. -/
def singletonEquiv (n : ℕ) : Fin n ≃ Slice.SymmetricGroup.OrderedTuple 1 n where
  toFun := Slice.SymmetricGroup.orderedTupleSingleton
  invFun := fun S => S.1 0
  left_inv := by intro j; rfl
  right_inv := by
    intro S
    apply Subtype.ext
    funext x
    have hx : x = 0 := Fin.eq_zero x
    subst x
    rfl

@[simp] theorem singletonEquiv_apply (n : ℕ) (j : Fin n) :
    singletonEquiv n j = Slice.SymmetricGroup.orderedTupleSingleton j := rfl

@[simp] theorem singletonEquiv_symm_apply (n : ℕ)
    (S : Slice.SymmetricGroup.OrderedTuple 1 n) : (singletonEquiv n).symm S = S.1 0 := rfl

/-- The degree-one coefficient array of `actLift u₀ h`, built from the linear part `p.2` of a
normal form of `h`: the coefficient of the monomial `j ↦ t` is `p.2 j (u₀ t)`. -/
def liftCoeff {n c : ℕ} {κ : Fin c → ℕ} (u₀ : Multislice n c κ)
    (p : ℝ × (Fin n → Fin c → ℝ)) :
    Slice.SymmetricGroup.OrderedTuple 1 n → Slice.SymmetricGroup.OrderedTuple 1 n → ℝ := fun S T =>
  p.2 (S.1 0) (u₀.val (T.1 0))

theorem liftCoeff_representation {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (p : ℝ × (Fin n → Fin c → ℝ))
    (π : Equiv.Perm (Fin n)) :
    Slice.SymmetricGroup.coefficientRepresentation (liftCoeff u₀ p) π =
      ∑ j : Fin n, p.2 j (u₀.val (π j)) := by
  classical
  rw [Slice.SymmetricGroup.coefficientRepresentation]
  rw [← Fintype.sum_equiv (singletonEquiv n) (fun j =>
    ∑ T : Slice.SymmetricGroup.OrderedTuple 1 n,
      liftCoeff u₀ p (Slice.SymmetricGroup.orderedTupleSingleton j) T *
        Slice.SymmetricGroup.permMonomial (Slice.SymmetricGroup.orderedTupleSingleton j) T π)
      (fun S => ∑ T : Slice.SymmetricGroup.OrderedTuple 1 n,
        liftCoeff u₀ p S T * Slice.SymmetricGroup.permMonomial S T π) (by
          intro j
          rfl)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Fintype.sum_equiv (singletonEquiv n) (fun t =>
    liftCoeff u₀ p (Slice.SymmetricGroup.orderedTupleSingleton j)
      (Slice.SymmetricGroup.orderedTupleSingleton t) *
      Slice.SymmetricGroup.permMonomial (Slice.SymmetricGroup.orderedTupleSingleton j)
        (Slice.SymmetricGroup.orderedTupleSingleton t) π)
    (fun T => liftCoeff u₀ p (Slice.SymmetricGroup.orderedTupleSingleton j) T *
      Slice.SymmetricGroup.permMonomial (Slice.SymmetricGroup.orderedTupleSingleton j) T π) (by
        intro t
        rfl)]
  rw [Finset.sum_eq_single (π j)]
  · simp [liftCoeff, Slice.SymmetricGroup.permMonomial, Slice.SymmetricGroup.orderedTupleSingleton]
  · intro t _ ht
    simp only [Slice.SymmetricGroup.permMonomial, Slice.SymmetricGroup.orderedTupleSingleton]
    by_cases hπ : π j = t
    · exact (ht hπ.symm).elim
    · simp [hπ]
  · simp

/-- The degree-zero coefficient array, constantly equal to the constant term `p.1` of a normal
form. -/
def constCoeff {n c : ℕ} (p : ℝ × (Fin n → Fin c → ℝ)) :
    Slice.SymmetricGroup.OrderedTuple 0 n → Slice.SymmetricGroup.OrderedTuple 0 n → ℝ := fun _ _ => p.1

theorem constCoeff_representation {n c : ℕ}
    (p : ℝ × (Fin n → Fin c → ℝ)) :
    Slice.SymmetricGroup.coefficientRepresentation (constCoeff p) = fun _ => p.1 := by
  funext π
  classical
  let S0 : Slice.SymmetricGroup.OrderedTuple 0 n :=
    ⟨Fin.elim0, by intro x; exact Fin.elim0 x⟩
  let : Unique (Slice.SymmetricGroup.OrderedTuple 0 n) := {
    default := S0
    uniq := by
      intro S
      apply Subtype.ext
      funext a
      exact Fin.elim0 a }
  have hcard : Fintype.card (Slice.SymmetricGroup.OrderedTuple 0 n) = 1 := Fintype.card_unique
  simp [Slice.SymmetricGroup.coefficientRepresentation, constCoeff, Slice.SymmetricGroup.permMonomial]

theorem actLift_mem_permDegreeLE {n c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i)
    (u₀ : Multislice n c κ) (h : Multislice n c κ → ℝ) (hh : IsDegreeOne h) :
    actLift u₀ h ∈ Slice.SymmetricGroup.permDegreeLE n 1 := by
  obtain ⟨p, hrows, hcols, hp⟩ := degreeOne_normalForm_exists h hh hsum hpos
  have hconst :
      Slice.SymmetricGroup.coefficientRepresentation (constCoeff p) ∈ Slice.SymmetricGroup.permDegreeLE n 0 :=
    Slice.SymmetricGroup.coefficientRepresentation_mem_permDegreeLE (constCoeff p)
  have hlin :
      Slice.SymmetricGroup.coefficientRepresentation (liftCoeff u₀ p) ∈ Slice.SymmetricGroup.permDegreeLE n 1 := by
    apply Slice.SymmetricGroup.coefficientRepresentation_mem_permDegreeLE
  have hconst' :
      Slice.SymmetricGroup.coefficientRepresentation (constCoeff p) ∈ Slice.SymmetricGroup.permDegreeLE n 1 := by
    rw [Slice.SymmetricGroup.permDegreeLE] at hconst ⊢
    refine (Submodule.span_mono ?_) hconst
    intro F hF
    change ∃ k, k ≤ 0 ∧ ∃ S T : Slice.SymmetricGroup.OrderedTuple k n,
      F = Slice.SymmetricGroup.permMonomial S T at hF
    rcases hF with ⟨k, hk, S, T, rfl⟩
    exact ⟨k, by omega, S, T, rfl⟩
  have hsum_mem := Submodule.add_mem _ hconst' hlin
  have heq : actLift u₀ h =
      Slice.SymmetricGroup.coefficientRepresentation (constCoeff p) +
        Slice.SymmetricGroup.coefficientRepresentation (liftCoeff u₀ p) := by
    funext π
    simp only [Pi.add_apply]
    rw [constCoeff_representation, liftCoeff_representation]
    simp [actLift, permAction, Function.comp_apply, hp]
  rw [heq]
  exact hsum_mem

theorem fiber_card {n c : ℕ} {κ : Fin c → ℕ}
    (u : Multislice n c κ) (i : Fin c) :
    Fintype.card {x : Fin n // u.val x = i} = κ i := by
  rw [Fintype.card_of_subtype (colorBlock u i)]
  · exact u.property i
  · intro x
    simp [colorBlock]

/-- A bijection between the colour-`i` blocks of two multislice elements, which have the same
size `κ i`. -/
def fiberEquiv {n c : ℕ} {κ : Fin c → ℕ}
    (u v : Multislice n c κ) (i : Fin c) :
    {x : Fin n // v.val x = i} ≃ {x : Fin n // u.val x = i} :=
  Fintype.equivOfCardEq ((fiber_card v i).trans (fiber_card u i).symm)

/-- A permutation of `Fin n` carrying each colour block of `v` onto the block of the same colour
in `u`; `relabelEquiv_color` shows `u ∘ relabelEquiv u v = v`. -/
def relabelEquiv {n c : ℕ} {κ : Fin c → ℕ}
    (u v : Multislice n c κ) : Fin n ≃ Fin n :=
  ((Equiv.sigmaFiberEquiv v.val).symm).trans
    ((Equiv.sigmaCongrRight (fun i => fiberEquiv u v i)).trans
      (Equiv.sigmaFiberEquiv u.val))

theorem relabelEquiv_color {n c : ℕ} {κ : Fin c → ℕ}
    (u v : Multislice n c κ) (x : Fin n) :
    u.val (relabelEquiv u v x) = v.val x := by
  have hsig : (Equiv.sigmaFiberEquiv v.val).symm x =
      ⟨v.val x, ⟨x, rfl⟩⟩ := by
    apply Sigma.ext
    · rfl
    · exact HEq.rfl
  simp only [relabelEquiv, Equiv.trans_apply, hsig]
  simpa [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight] using
    ((Equiv.sigmaCongrRight (fun i => fiberEquiv u v i)
      ⟨v.val x, ⟨x, rfl⟩⟩).2).property

theorem permAction_transitive {n c : ℕ} {κ : Fin c → ℕ}
    (u v : Multislice n c κ) :
    ∃ σ : Equiv.Perm (Fin n), permAction σ u = v := by
  refine ⟨(relabelEquiv u v), ?_⟩
  apply Subtype.ext
  funext x
  have hx := relabelEquiv_color u v x
  simpa [permAction] using hx

theorem permAction_mul {n c : ℕ} {κ : Fin c → ℕ}
    (σ τ : Equiv.Perm (Fin n)) (u : Multislice n c κ) :
    permAction (σ * τ) u = permAction τ (permAction σ u) := by
  apply Subtype.ext
  funext x
  simp [permAction, Function.comp]

/-- Right multiplication by `σ`, a bijection between the fibres of the orbit map
`π ↦ π · u₀` over `u` and over `v` when `σ · u = v`. -/
def actFiberEquiv {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (u v : Multislice n c κ)
    (σ : Equiv.Perm (Fin n)) (hσ : permAction σ u = v) :
    {π : Equiv.Perm (Fin n) // permAction π u₀ = u} ≃
      {π : Equiv.Perm (Fin n) // permAction π u₀ = v} where
  toFun p := ⟨p.1 * σ, by
    rw [permAction_mul, p.2, hσ]⟩
  invFun q := ⟨q.1 * σ.symm, by
    rw [permAction_mul, q.2]
    rw [← hσ]
    apply Subtype.ext
    funext x
    simp [permAction, Function.comp]⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]
  right_inv q := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]

theorem actLift_avg {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (H : Multislice n c κ → ℝ) :
    Probability.avg (fun π => H (permAction π u₀)) = Probability.avg H := by
  let : Nonempty (Multislice n c κ) := ⟨u₀⟩
  apply avg_comp_of_equicard_fibers (fun π : Equiv.Perm (Fin n) => permAction π u₀)
  · intro u v
    obtain ⟨σ, hσ⟩ := permAction_transitive u v
    exact Fintype.card_congr (actFiberEquiv u₀ u v σ hσ)

theorem permCondSq_singleton_eq {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (j t : Fin n) :
    Slice.SymmetricGroup.permCondSq F (Slice.SymmetricGroup.orderedTupleSingleton j)
        (Slice.SymmetricGroup.orderedTupleSingleton t) =
      (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)), F π ^ 2) /
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).card : ℝ) := by
  simp [Slice.SymmetricGroup.permCondSq, Slice.SymmetricGroup.orderedTupleSingleton]

/-- Left multiplication by the transposition `(t t')`, a bijection between the permutations
sending `j` to `t` and those sending `j` to `t'`. -/
def pointFiberEquiv {n : ℕ} (j t t' : Fin n) :
    {π : Equiv.Perm (Fin n) // π j = t} ≃
      {π : Equiv.Perm (Fin n) // π j = t'} where
  toFun p := ⟨(Equiv.swap t t') * p.1, by
    simp [Equiv.Perm.mul_def, p.2]⟩
  invFun q := ⟨(Equiv.swap t t') * q.1, by
    simp [Equiv.Perm.mul_def, q.2]⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]
  right_inv q := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simp [Equiv.Perm.mul_def]

theorem permAction_swap_fix_of_color {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (t t' : Fin n) (hcolor : u₀.val t = u₀.val t') :
    permAction (Equiv.swap t t') u₀ = u₀ := by
  apply Subtype.ext
  funext x
  by_cases hxt : x = t
  · subst x
    simp [permAction, hcolor]
  by_cases hxt' : x = t'
  · subst x
    simp [permAction, hcolor]
  · simp [permAction, Equiv.swap_apply_of_ne_of_ne hxt hxt']

theorem actLift_pointFiber_sum_eq {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (h : Multislice n c κ → ℝ)
    (j t t' : Fin n) (hcolor : u₀.val t = u₀.val t') :
    (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
      (actLift u₀ h π) ^ 2) =
      ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t')),
        (actLift u₀ h π) ^ 2 := by
  let e := pointFiberEquiv j t t'
  have heval : ∀ p : {π : Equiv.Perm (Fin n) // π j = t},
      (actLift u₀ h p.1) ^ 2 = (actLift u₀ h (e p).1) ^ 2 := by
    intro p
    dsimp [e, pointFiberEquiv]
    have hfix := permAction_swap_fix_of_color u₀ t t' hcolor
    change (h (permAction p.1 u₀)) ^ 2 =
      (h (permAction ((Equiv.swap t t') * p.1) u₀)) ^ 2
    rw [permAction_mul, hfix]
  have hsub :
      (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
        (actLift u₀ h π) ^ 2) =
        ∑ p : {π : Equiv.Perm (Fin n) // π j = t}, (actLift u₀ h p.1) ^ 2 := by
    apply Finset.sum_subtype
    intro π
    simp
  have hsub' :
      (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t')),
        (actLift u₀ h π) ^ 2) =
        ∑ q : {π : Equiv.Perm (Fin n) // π j = t'}, (actLift u₀ h q.1) ^ 2 := by
    apply Finset.sum_subtype
    intro π
    simp
  rw [hsub, hsub']
  exact (Fintype.sum_equiv e
    (fun p : {π : Equiv.Perm (Fin n) // π j = t} => (actLift u₀ h p.1) ^ 2)
    (fun q : {π : Equiv.Perm (Fin n) // π j = t'} => (actLift u₀ h q.1) ^ 2)
    heval)

theorem pointFiber_card_eq {n : ℕ} (j t t' : Fin n) :
    Fintype.card {π : Equiv.Perm (Fin n) // π j = t} =
      Fintype.card {π : Equiv.Perm (Fin n) // π j = t'} := by
  exact Fintype.card_congr (pointFiberEquiv j t t')

theorem perm_card_eq_pointFiber_mul {n : ℕ} (j t : Fin n) :
    Fintype.card (Equiv.Perm (Fin n)) =
      n * Fintype.card {π : Equiv.Perm (Fin n) // π j = t} := by
  let g : Equiv.Perm (Fin n) → Fin n := fun π => π j
  have hsigma := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
  rw [Fintype.card_sigma] at hsigma
  calc
    Fintype.card (Equiv.Perm (Fin n)) =
        ∑ t' : Fin n, Fintype.card {π : Equiv.Perm (Fin n) // g π = t'} := hsigma.symm
    _ = ∑ _t' : Fin n, Fintype.card {π : Equiv.Perm (Fin n) // π j = t} := by
      apply Finset.sum_congr rfl
      intro t' _
      exact pointFiber_card_eq j t' t
    _ = n * Fintype.card {π : Equiv.Perm (Fin n) // π j = t} := by simp

theorem block_pointFiber_sum_eq_color_sum {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (h : Multislice n c κ → ℝ)
    (j : Fin n) (i : Fin c) :
    (∑ t ∈ colorBlock u₀ i,
      ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
        (actLift u₀ h π) ^ 2) =
      ∑ π : Equiv.Perm (Fin n),
        if u₀.val (π j) = i then (actLift u₀ h π) ^ 2 else 0 := by
  classical
  calc
    (∑ t ∈ colorBlock u₀ i,
        ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
          (actLift u₀ h π) ^ 2) =
        ∑ t ∈ colorBlock u₀ i, ∑ π : Equiv.Perm (Fin n),
          if π j = t then (actLift u₀ h π) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_filter]
    _ = ∑ π : Equiv.Perm (Fin n),
        ∑ t ∈ colorBlock u₀ i,
          if π j = t then (actLift u₀ h π) ^ 2 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ π : Equiv.Perm (Fin n),
        if u₀.val (π j) = i then (actLift u₀ h π) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro π hπ
      by_cases hp : u₀.val (π j) = i
      · have hmem : π j ∈ colorBlock u₀ i := by
          simp [colorBlock, hp]
        rw [Finset.sum_eq_single (π j)]
        · simp [hp]
        · intro t ht hne
          simp [Ne.symm hne]
        · intro hnot
          exact (hnot hmem).elim
      · have hzero : ∀ t ∈ colorBlock u₀ i, π j ≠ t := by
          intro t ht hEq
          apply hp
          rw [hEq]
          exact (Finset.mem_filter.mp ht).2
        have hsumzero :
            (∑ t ∈ colorBlock u₀ i,
              if π j = t then (actLift u₀ h π) ^ 2 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          simp [hzero t ht]
        rw [hsumzero]
        simp [hp]

theorem block_pointFiber_sum_eq_card_mul {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (h : Multislice n c κ → ℝ)
    (j : Fin n) (i : Fin c) (t : Fin n) (ht : t ∈ colorBlock u₀ i) :
    (∑ s ∈ colorBlock u₀ i,
      ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = s)),
        (actLift u₀ h π) ^ 2) =
      (κ i : ℝ) *
        (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
          (actLift u₀ h π) ^ 2) := by
  have hsame : ∀ s ∈ colorBlock u₀ i,
      (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = s)),
        (actLift u₀ h π) ^ 2) =
      ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
        (actLift u₀ h π) ^ 2 := by
    intro s hs
    apply actLift_pointFiber_sum_eq u₀ h j s t
    exact (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm
  calc
    (∑ s ∈ colorBlock u₀ i,
        ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = s)),
          (actLift u₀ h π) ^ 2) =
        ∑ s ∈ colorBlock u₀ i,
          ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact hsame s hs
    _ = (colorBlock u₀ i).card *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) := by
      simp [nsmul_eq_mul]
    _ = (κ i : ℝ) *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) := by
      rw [colorBlock_card]

theorem actLift_permCondSq_le {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (h : Multislice n c κ → ℝ)
    (j : Fin n) (t : Fin n) (i : Fin c) (ht : u₀.val t = i)
    (hi : 0 < κ i) :
    Slice.SymmetricGroup.permCondSq (actLift u₀ h)
        (Slice.SymmetricGroup.orderedTupleSingleton j) (Slice.SymmetricGroup.orderedTupleSingleton t) ≤
      ((n : ℝ) / (κ i : ℝ)) * Probability.avg (fun u => (h u) ^ 2) := by
  classical
  have hmem : t ∈ colorBlock u₀ i := by
    simp [colorBlock, ht]
  have hE : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).Nonempty := by
    obtain ⟨π, hπ⟩ := Slice.SymmetricGroup.exists_perm_apply_orderedTuple
      (Slice.SymmetricGroup.orderedTupleSingleton j) (Slice.SymmetricGroup.orderedTupleSingleton t)
    refine ⟨π, ?_⟩
    simpa [Slice.SymmetricGroup.orderedTupleSingleton] using hπ 0
  have hEpos : 0 <
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hE)
  have hPpos : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    positivity
  have hκpos : 0 < (κ i : ℝ) := by exact_mod_cast hi
  have hblock := block_pointFiber_sum_eq_card_mul u₀ h j i t hmem
  have hcolor := block_pointFiber_sum_eq_color_sum u₀ h j i
  have hle :
      (κ i : ℝ) *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) ≤
        ∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 2 := by
    calc
      (κ i : ℝ) *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) =
          (∑ s ∈ colorBlock u₀ i,
            ∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = s)),
              (actLift u₀ h π) ^ 2) := hblock.symm
      _ = ∑ π : Equiv.Perm (Fin n),
          if u₀.val (π j) = i then (actLift u₀ h π) ^ 2 else 0 := hcolor
      _ ≤ ∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 2 := by
        apply Finset.sum_le_sum
        intro π hπ
        by_cases hp : u₀.val (π j) = i
        · simp [hp]
        · simp [hp]
          positivity
  have hnpos : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hcard :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        (n : ℝ) *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).card : ℝ) := by
    have hcardNat := perm_card_eq_pointFiber_mul j t
    have hsubcard :
        Fintype.card {π : Equiv.Perm (Fin n) // π j = t} =
          (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).card := by
      simpa using (Fintype.card_subtype (fun π : Equiv.Perm (Fin n) => π j = t))
    calc
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
          (n * Fintype.card {π : Equiv.Perm (Fin n) // π j = t} : ℕ) := by
            rw [hcardNat]
      _ = (n : ℝ) * (Fintype.card {π : Equiv.Perm (Fin n) // π j = t} : ℝ) := by
            norm_num
      _ = (n : ℝ) *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).card : ℝ) := by
            rw [hsubcard]
  have hratio :
      (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
          (actLift u₀ h π) ^ 2) /
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).card : ℝ) =
        (n : ℝ) *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [hcard]
    field_simp [hEpos.ne', hnpos.ne']
  have hnum :
      (n : ℝ) *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) ≤
        (n : ℝ) *
          (∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 2) / (κ i : ℝ) := by
    apply (le_div_iff₀ hκpos).2
    calc
      (n : ℝ) *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) * (κ i : ℝ) =
          (n : ℝ) *
            ((κ i : ℝ) *
              (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
                (actLift u₀ h π) ^ 2)) := by ring
      _ ≤ (n : ℝ) * (∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hle (by positivity)
  calc
    Slice.SymmetricGroup.permCondSq (actLift u₀ h)
        (Slice.SymmetricGroup.orderedTupleSingleton j) (Slice.SymmetricGroup.orderedTupleSingleton t) =
      (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
          (actLift u₀ h π) ^ 2) /
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)).card : ℝ) :=
      permCondSq_singleton_eq _ _ _
    _ = (n : ℝ) *
          (∑ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = t)),
            (actLift u₀ h π) ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := hratio
    _ ≤ ((n : ℝ) *
          (∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 2) / (κ i : ℝ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      exact (div_le_div_iff_of_pos_right hPpos).2 hnum
    _ = ((n : ℝ) / (κ i : ℝ)) *
          ((∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
      field_simp [hκpos.ne', hPpos.ne']
    _ = ((n : ℝ) / (κ i : ℝ)) * Probability.avg (fun u => (h u) ^ 2) := by
      exact congrArg (fun x : ℝ => ((n : ℝ) / (κ i : ℝ)) * x)
        (actLift_avg u₀ (fun u => (h u) ^ 2))

/-- The lift `actLift u₀ h` of any function on a `ρ`-balanced multislice is
`ρ⁻¹ · E[h²]`-pseudorandom of degree one: its conditional second moment on every singleton
restriction `π j = t` is at most `ρ⁻¹ · E[h²]`. -/
theorem actLift_isPseudoRandom {n c : ℕ} {κ : Fin c → ℕ}
    (u₀ : Multislice n c κ) (h : Multislice n c κ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hκpos : ∀ i, 0 < κ i)
    (hbal : IsBalanced n c κ ρ) :
    Slice.SymmetricGroup.IsPseudoRandomPerm 1
      (ρ⁻¹ * Probability.avg (fun u => (h u) ^ 2)) (actLift u₀ h) := by
  let : Nonempty (Multislice n c κ) := ⟨u₀⟩
  intro S T
  have hS : S = Slice.SymmetricGroup.orderedTupleSingleton (S.1 0) := by
    apply Subtype.ext
    funext a
    have ha : a = 0 := Fin.eq_zero a
    subst a
    rfl
  have hT : T = Slice.SymmetricGroup.orderedTupleSingleton (T.1 0) := by
    apply Subtype.ext
    funext a
    have ha : a = 0 := Fin.eq_zero a
    subst a
    rfl
  let i : Fin c := u₀.val (T.1 0)
  have hi : 0 < κ i := hκpos i
  have hcond := actLift_permCondSq_le u₀ h (S.1 0) (T.1 0) i rfl hi
  have hratio : (n : ℝ) / (κ i : ℝ) ≤ ρ⁻¹ := by
    apply (div_le_iff₀ (by exact_mod_cast hi)).2
    calc
      (n : ℝ) ≤ (κ i : ℝ) / ρ := by
        apply (le_div_iff₀ hρ).2
        simpa [i, mul_comm] using hbal i
      _ = ρ⁻¹ * (κ i : ℝ) := by
        rw [inv_eq_one_div]
        ring
  have havgnonneg : 0 ≤ Probability.avg (fun u => (h u) ^ 2) := by
    apply Probability.avg_nonneg
    intro u
    positivity
  have hmul := mul_le_mul_of_nonneg_right hratio havgnonneg
  rw [hS, hT]
  calc
    Slice.SymmetricGroup.permCondSq (actLift u₀ h)
        (Slice.SymmetricGroup.orderedTupleSingleton (S.1 0))
        (Slice.SymmetricGroup.orderedTupleSingleton (T.1 0)) ≤
      ((n : ℝ) / (κ i : ℝ)) * Probability.avg (fun u => (h u) ^ 2) := hcond
    _ ≤ ρ⁻¹ * Probability.avg (fun u => (h u) ^ 2) := hmul

/-- The fourth-moment estimate of Filmus–O'Donnell–Wu [FOW18a] for degree-one functions on
balanced multislices: for every `ρ > 0` there are `N` and `K > 0` such that every degree-one `h`
on a `ρ`-balanced multislice with `n ≥ N` satisfies `E[h⁴] ≤ K · E[h²]²`. The proof takes `N = 1`
and `K = 2^40 · ρ⁻²`. -/
theorem fow18_degreeOne_fourth_moment (c : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧
      ∀ (n : ℕ) (κ : Fin c → ℕ), N ≤ n →
        (∑ i : Fin c, κ i = n) → IsBalanced n c κ ρ →
        ∀ h : Multislice n c κ → ℝ, IsDegreeOne h →
          Probability.avg (fun u => (h u) ^ 4) ≤
            K * (Probability.avg (fun u => (h u) ^ 2)) ^ 2 := by
  refine ⟨1, ((2 : ℝ) ^ 40) * (ρ⁻¹) ^ 2, ?_, ?_⟩
  · positivity
  · intro n κ hN hsum hbal h hdeg
    have hn : 0 < n := by omega
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hκpos : ∀ i : Fin c, 0 < κ i := by
      intro i
      have hρn : 0 < ρ * (n : ℝ) := mul_pos hρ hnR
      have hkR : 0 < (κ i : ℝ) := lt_of_lt_of_le hρn (hbal i)
      exact_mod_cast hkR
    let u₀ : Multislice n c κ := Classical.choice (Multislice.nonempty hsum)
    let : Nonempty (Multislice n c κ) := ⟨u₀⟩
    have hdegPerm : actLift u₀ h ∈ Slice.SymmetricGroup.permDegreeLE n 1 :=
      actLift_mem_permDegreeLE hsum hκpos u₀ h hdeg
    have hpr : Slice.SymmetricGroup.IsPseudoRandomPerm 1
        (ρ⁻¹ * Probability.avg (fun u => (h u) ^ 2)) (actLift u₀ h) :=
      actLift_isPseudoRandom u₀ h ρ hρ hκpos hbal
    have hhc : (∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        (2 : ℝ) ^ 40 * (ρ⁻¹ * Probability.avg (fun u => (h u) ^ 2)) ^ 2 := by
      by_cases hn3 : 3 ≤ n
      · exact Slice.SymmetricGroup.hypercontractivity_symmetricGroup_degree_one
          hn3 (actLift u₀ h) hdegPerm hpr
      · have hn12 : n = 1 ∨ n = 2 := by omega
        rcases hn12 with rfl | rfl
        · exact Slice.SymmetricGroup.hypercontractivity_symmetricGroup_top_degree
            (actLift u₀ h) hpr
        · exact Slice.SymmetricGroup.hypercontractivity_symmetricGroup_prefix_endpoint
            (d := 1) (k := 1) (actLift u₀ h) hpr (by norm_num)
    calc
      Probability.avg (fun u => (h u) ^ 4) =
          Probability.avg (fun π => (actLift u₀ h π) ^ 4) := by
        symm
        exact actLift_avg u₀ (fun u => (h u) ^ 4)
      _ = (∑ π : Equiv.Perm (Fin n), (actLift u₀ h π) ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := rfl
      _ ≤ 2 ^ (40 * 1 ^ 2) *
          (ρ⁻¹ * Probability.avg (fun u => (h u) ^ 2)) ^ 2 := hhc
      _ = (((2 : ℝ) ^ 40) * (ρ⁻¹) ^ 2) *
          (Probability.avg (fun u => (h u) ^ 2)) ^ 2 := by
        norm_num
        ring

end Slice.FKN
