import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Grassmann.Pseudorandom.Average.Bookkeeping
import Probability.Average.Lemmas
import Probability.Average.Fubini

/-!
# Lemma A.4: repeated Cauchy–Schwarz

This file proves Lemma A.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for an *arbitrary* number of factors and an *arbitrary*
incidence structure in which every variable is used by exactly two of the factors, and derives
the triangular (`m = 3`) and cyclic (`m = 4`) instances from it. The paper uses the lemma
for the three-wise correlation bound of §4.2 (the triangular instance) and for the four-wise
bounds of Sections 6 and 7 (the cyclic instance).

The paper's data is: uniform independent variables `X₁, …, Xₙ`, real-valued
functions `λ₁, …, λ_m`, and an assignment of each variable to exactly two
distinct factors.  Here the variables are indexed by a finite type `V`, the
variable `v` takes values in `X v`, the factors are indexed by a finite type
`I`, and the incidence structure is a map `e : V → I × I` sending a variable to
the (distinct) pair of factors that read it.  The hypothesis "`λ i` is a
function of the variables assigned to `i`" is the invariance statement
`hdep` below.

The conclusion is the paper's
`E[∏ᵢ |λᵢ|] ≤ ∏ᵢ √(E[λᵢ²])` (`avg_prod_abs_le_prod_sqrt_avg_sq`).

The paper writes the `i`-th right-hand factor as an expectation over the tuple
`(Y_{i1}, …, Y_{i s_i})` of the variables that `λ i` actually reads; since the
remaining coordinates are dummy for `λ i`, that is the same number as the
expectation over the whole product, which is the form used here.  The
translation between the two forms is `avg_comp_restrict` below.

## Main results

* `avg_prod_abs_le_prod_sqrt_avg_sq`: Lemma A.4 in general form.
* `fourCycle_abs_avg_mul_le_sqrt_avgs`: the cyclic instance `A–B–C–D–A`,
  `|E[f_AB f_BC f_CD f_DA]| ≤ ∏ √E[f²]`.
* `triangle_abs_avg_mul_le_sqrt_avgs`: the triangular instance on `W × P × Q`.
-/

noncomputable section

open scoped BigOperators

namespace Grassmann.Pseudorandom

namespace AppendixA4

section Ambient

variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/--
Rerolling one coordinate is an involution of `(∀ v, X v) × X a`: it swaps the
old and the new value of the coordinate `a`.
-/
def updateSwapEquiv (a : V) : ((∀ v, X v) × X a) ≃ ((∀ v, X v) × X a) :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 a p.2, p.1 a)) (by
    rintro ⟨x, u⟩
    simp [Function.update_idem, Function.update_eq_self])

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] in
@[simp]
theorem updateSwapEquiv_apply (a : V) (p : (∀ v, X v) × X a) :
    updateSwapEquiv a p = (Function.update p.1 a p.2, p.1 a) := rfl

/--
A uniform average over a finite product is unchanged if one coordinate is
rerolled uniformly and independently.  This is the elementary fact behind every
step of the Lemma A.4 induction.
-/
theorem avg_eq_avg_avg_update (a : V) (g : (∀ v, X v) → ℝ) :
    Probability.avg g =
      Probability.avg (fun x : ∀ v, X v =>
        Probability.avg (fun u : X a => g (Function.update x a u))) := by
  classical
  have hsplit :
      Probability.avg (fun p : (∀ v, X v) × X a => g (Function.update p.1 a p.2)) =
        Probability.avg (fun x : ∀ v, X v =>
          Probability.avg (fun u : X a => g (Function.update x a u))) :=
    Probability.avg_prod_eq_avg_avg
      (fun (x : ∀ v, X v) (u : X a) => g (Function.update x a u))
  have hswap :
      Probability.avg (fun p : (∀ v, X v) × X a => g (Function.update p.1 a p.2)) =
        Probability.avg (fun p : (∀ v, X v) × X a => g p.1) :=
    Probability.avg_equiv (updateSwapEquiv (X := X) a) (fun p => g p.1)
  have hdrop :
      Probability.avg (fun p : (∀ v, X v) × X a => g p.1) = Probability.avg g := by
    rw [Probability.avg_prod_eq_avg_avg (fun (x : ∀ v, X v) (_ : X a) => g x)]
    exact congrArg Probability.avg (funext fun x => Probability.avg_const (g x))
  rw [← hsplit, hswap, hdrop]

/--
The Cauchy-Schwarz replacement factor produced by a single step of the
Lemma A.4 induction: the root-mean-square of `f` over the rerolled
coordinate `a`.
-/
def rmsUpdate (a : V) (f : (∀ v, X v) → ℝ) (x : ∀ v, X v) : ℝ :=
  Real.sqrt (Probability.avg (fun u : X a => (f (Function.update x a u)) ^ 2))

omit [Fintype V] [∀ v, Nonempty (X v)] in
theorem rmsUpdate_nonneg (a : V) (f : (∀ v, X v) → ℝ) (x : ∀ v, X v) :
    0 ≤ rmsUpdate a f x := Real.sqrt_nonneg _

omit [Fintype V] [∀ v, Nonempty (X v)] in
@[simp]
theorem abs_rmsUpdate (a : V) (f : (∀ v, X v) → ℝ) (x : ∀ v, X v) :
    |rmsUpdate a f x| = rmsUpdate a f x :=
  abs_of_nonneg (rmsUpdate_nonneg a f x)

omit [Fintype V] in
theorem rmsUpdate_sq (a : V) (f : (∀ v, X v) → ℝ) (x : ∀ v, X v) :
    (rmsUpdate a f x) ^ 2 =
      Probability.avg (fun u : X a => (f (Function.update x a u)) ^ 2) :=
  Real.sq_sqrt (Probability.avg_nonneg (fun _ => sq_nonneg _))

/-- One replacement step does not change the second moment of a factor. -/
theorem avg_rmsUpdate_sq (a : V) (f : (∀ v, X v) → ℝ) :
    Probability.avg (fun x : ∀ v, X v => (rmsUpdate a f x) ^ 2) =
      Probability.avg (fun x : ∀ v, X v => (f x) ^ 2) := by
  have h : (fun x : ∀ v, X v => (rmsUpdate a f x) ^ 2) =
      fun x : ∀ v, X v =>
        Probability.avg (fun u : X a => (f (Function.update x a u)) ^ 2) :=
    funext fun x => rmsUpdate_sq a f x
  rw [h, ← avg_eq_avg_avg_update a (fun x => (f x) ^ 2)]

omit [Fintype V] in
/-- Cauchy-Schwarz over the rerolled coordinate, in root-mean-square form. -/
theorem avg_abs_mul_update_le_rmsUpdate_mul
    (a : V) (f g : (∀ v, X v) → ℝ) (x : ∀ v, X v) :
    Probability.avg (fun u : X a =>
        |f (Function.update x a u) * g (Function.update x a u)|) ≤
      rmsUpdate a f x * rmsUpdate a g x :=
  avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
    (fun u : X a => f (Function.update x a u))
    (fun u : X a => g (Function.update x a u))

/-- Split a product over a fintype off two distinct indices. -/
theorem prod_univ_pair_split {i₁ i₂ : I} (h : i₁ ≠ i₂) (f : I → ℝ) :
    ∏ i : I, f i =
      f i₁ * f i₂ * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
  classical
  have h₁ : f i₁ * ∏ i ∈ (Finset.univ : Finset I).erase i₁, f i = ∏ i : I, f i :=
    Finset.mul_prod_erase _ f (Finset.mem_univ i₁)
  have h₂ :
      f i₂ * ∏ i ∈ ((Finset.univ : Finset I).erase i₁).erase i₂, f i =
        ∏ i ∈ (Finset.univ : Finset I).erase i₁, f i :=
    Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ i₂⟩)
  rw [← h₁, ← h₂]
  ring

omit [Fintype V] in
/--
One Cauchy-Schwarz step of the Lemma A.4 induction, at a fixed value of all
coordinates other than `a`: the two factors that read `a` are replaced by their
root-mean-squares over `a`, and all other factors are untouched.
-/
theorem avg_prod_abs_update_le_step
    (a : V) (i₁ i₂ : I) (hi : i₁ ≠ i₂)
    (lam : I → (∀ v, X v) → ℝ)
    (hfix : ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ (x : ∀ v, X v) (u : X a),
      lam i (Function.update x a u) = lam i x)
    (x : ∀ v, X v) :
    Probability.avg (fun u : X a => ∏ i : I, |lam i (Function.update x a u)|) ≤
      rmsUpdate a (lam i₁) x * rmsUpdate a (lam i₂) x *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, |lam i x| := by
  classical
  set D : Finset I := (Finset.univ.erase i₁).erase i₂ with hD
  have hDmem : ∀ i ∈ D, i ≠ i₁ ∧ i ≠ i₂ := by
    intro i hi'
    rw [hD] at hi'
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1,
      (Finset.mem_erase.mp hi').1⟩
  have hC : 0 ≤ ∏ i ∈ D, |lam i x| :=
    Finset.prod_nonneg (fun i _ => abs_nonneg _)
  have hrw : ∀ u : X a,
      (∏ i : I, |lam i (Function.update x a u)|) =
        (∏ i ∈ D, |lam i x|) *
          |lam i₁ (Function.update x a u) * lam i₂ (Function.update x a u)| := by
    intro u
    have htail :
        (∏ i ∈ D, |lam i (Function.update x a u)|) = ∏ i ∈ D, |lam i x| :=
      Finset.prod_congr rfl fun i hi' => by
        rw [hfix i (hDmem i hi').1 (hDmem i hi').2 x u]
    rw [prod_univ_pair_split hi (fun i => |lam i (Function.update x a u)|),
      ← hD, htail, abs_mul]
    ring
  have hcongr :
      Probability.avg (fun u : X a => ∏ i : I, |lam i (Function.update x a u)|) =
        Probability.avg (fun u : X a => (∏ i ∈ D, |lam i x|) *
          |lam i₁ (Function.update x a u) * lam i₂ (Function.update x a u)|) :=
    congrArg Probability.avg (funext hrw)
  rw [hcongr, Probability.avg_mul_left]
  exact le_trans
    (mul_le_mul_of_nonneg_left
      (avg_abs_mul_update_le_rmsUpdate_mul a (lam i₁) (lam i₂) x) hC)
    (le_of_eq (by ring))

/--
The Lemma A.4 inequality, generalized to a finite set `s` of variables: the factors may depend
only on the variables in `s`, each of which is read by two distinct factors.

`e v` names the two factors that read the variable `v`; `hne` says the two are
distinct for `v ∈ s`; `hdep` says that `lam i` is a function of the variables `v ∈ s` that
are read by `i`.  The statement is proved by induction on `s`: each step
removes one variable by a Cauchy-Schwarz over that coordinate, replacing the
two factors that read it by their root-mean-squares.
-/
theorem avg_prod_abs_le_prod_sqrt_avg_sq_aux (e : V → I × I) :
    ∀ (s : Finset V) (lam : I → (∀ v, X v) → ℝ),
      (∀ v ∈ s, (e v).1 ≠ (e v).2) →
      (∀ (i : I) (x y : ∀ v, X v),
        (∀ v ∈ s, ((e v).1 = i ∨ (e v).2 = i) → x v = y v) → lam i x = lam i y) →
      Probability.avg (fun x : ∀ v, X v => ∏ i : I, |lam i x|) ≤
        ∏ i : I, Real.sqrt (Probability.avg (fun x : ∀ v, X v => (lam i x) ^ 2)) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro lam _ hdep
      obtain ⟨x₀⟩ : Nonempty (∀ v, X v) := inferInstance
      have hconst : ∀ (i : I) (x : ∀ v, X v), lam i x = lam i x₀ := by
        intro i x
        exact hdep i x x₀ (fun v hv => absurd hv (Finset.notMem_empty v))
      have hL : Probability.avg (fun x : ∀ v, X v => ∏ i : I, |lam i x|) =
          ∏ i : I, |lam i x₀| := by
        rw [show (fun x : ∀ v, X v => ∏ i : I, |lam i x|) =
            fun _ : ∀ v, X v => ∏ i : I, |lam i x₀| from
          funext fun x => Finset.prod_congr rfl fun i _ => by rw [hconst i x]]
        exact Probability.avg_const _
      have hR : ∀ i : I,
          Real.sqrt (Probability.avg (fun x : ∀ v, X v => (lam i x) ^ 2)) =
            |lam i x₀| := by
        intro i
        rw [show (fun x : ∀ v, X v => (lam i x) ^ 2) =
            fun _ : ∀ v, X v => (lam i x₀) ^ 2 from
          funext fun x => by rw [hconst i x]]
        rw [Probability.avg_const, Real.sqrt_sq_eq_abs]
      rw [hL]
      exact le_of_eq (Finset.prod_congr rfl fun i _ => (hR i).symm)
  | @insert a t ha ih =>
      intro lam hne hdep
      have hi : (e a).1 ≠ (e a).2 := hne a (Finset.mem_insert_self a t)
      set i₁ : I := (e a).1 with hi₁
      set i₂ : I := (e a).2 with hi₂
      set lam' : I → (∀ v, X v) → ℝ := fun i x =>
        if i = i₁ ∨ i = i₂ then rmsUpdate a (lam i) x else lam i x with hlam'
      -- Factors not reading `a` are unaffected by rerolling `a`.
      have hfix : ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ (x : ∀ v, X v) (u : X a),
          lam i (Function.update x a u) = lam i x := by
        intro i hne₁ hne₂ x u
        refine hdep i _ _ ?_
        intro v hv hinc
        rcases eq_or_ne v a with rfl | hva
        · exact absurd hinc (by
            rintro (h | h)
            · exact hne₁ h.symm
            · exact hne₂ h.symm)
        · exact Function.update_of_ne hva u x
      -- The replacement family still satisfies the hypotheses, over `t`.
      have hne' : ∀ v ∈ t, (e v).1 ≠ (e v).2 :=
        fun v hv => hne v (Finset.mem_insert_of_mem hv)
      have hdep' : ∀ (i : I) (x y : ∀ v, X v),
          (∀ v ∈ t, ((e v).1 = i ∨ (e v).2 = i) → x v = y v) →
          lam' i x = lam' i y := by
        intro i x y hxy
        by_cases hmem : i = i₁ ∨ i = i₂
        · have hupd : ∀ u : X a,
              lam i (Function.update x a u) = lam i (Function.update y a u) := by
            intro u
            refine hdep i _ _ ?_
            intro v hv hinc
            rcases eq_or_ne v a with rfl | hva
            · rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hva, Function.update_of_ne hva]
              exact hxy v ((Finset.mem_insert.mp hv).resolve_left hva) hinc
          simp only [hlam', ite_eq_left hmem, rmsUpdate]
          exact congrArg Real.sqrt
            (congrArg Probability.avg (funext fun u => by rw [hupd u]))
        · have hne₁ : i ≠ i₁ := fun h => hmem (Or.inl h)
          have hne₂ : i ≠ i₂ := fun h => hmem (Or.inr h)
          simp only [hlam', ite_eq_right hmem]
          refine hdep i x y ?_
          intro v hv hinc
          rcases eq_or_ne v a with rfl | hva
          · exact absurd hinc (by
              rintro (h | h)
              · exact hne₁ h.symm
              · exact hne₂ h.symm)
          · exact hxy v ((Finset.mem_insert.mp hv).resolve_left hva) hinc
      -- The pointwise Cauchy-Schwarz step.
      have hstep : ∀ x : ∀ v, X v,
          Probability.avg (fun u : X a => ∏ i : I, |lam i (Function.update x a u)|) ≤
            ∏ i : I, |lam' i x| := by
        intro x
        refine le_trans (avg_prod_abs_update_le_step a i₁ i₂ hi lam hfix x)
          (le_of_eq ?_)
        rw [prod_univ_pair_split hi (fun i => |lam' i x|)]
        have h₁ : |lam' i₁ x| = rmsUpdate a (lam i₁) x := by
          simp only [hlam', ite_eq_left (Or.inl rfl)]
          exact abs_rmsUpdate a (lam i₁) x
        have h₂ : |lam' i₂ x| = rmsUpdate a (lam i₂) x := by
          simp only [hlam', ite_eq_left (Or.inr rfl)]
          exact abs_rmsUpdate a (lam i₂) x
        have htail :
            (∏ i ∈ (Finset.univ.erase i₁).erase i₂, |lam' i x|) =
              ∏ i ∈ (Finset.univ.erase i₁).erase i₂, |lam i x| := by
          refine Finset.prod_congr rfl fun i hi' => ?_
          have hne₂ : i ≠ i₂ := (Finset.mem_erase.mp hi').1
          have hne₁ : i ≠ i₁ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
          have hnot : ¬(i = i₁ ∨ i = i₂) := by
            rintro (h | h)
            · exact hne₁ h
            · exact hne₂ h
          simp only [hlam', ite_eq_right hnot]
        rw [h₁, h₂, htail]
      have hIH := ih lam' hne' hdep'
      have hmain :
          Probability.avg (fun x : ∀ v, X v => ∏ i : I, |lam i x|) ≤
            Probability.avg (fun x : ∀ v, X v => ∏ i : I, |lam' i x|) := by
        rw [avg_eq_avg_avg_update a (fun x : ∀ v, X v => ∏ i : I, |lam i x|)]
        exact Probability.avg_le_avg hstep
      refine le_trans hmain (le_trans hIH (le_of_eq ?_))
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hmem : i = i₁ ∨ i = i₂
      · have hsq : (fun x : ∀ v, X v => (lam' i x) ^ 2) =
            fun x : ∀ v, X v => (rmsUpdate a (lam i) x) ^ 2 := by
          funext x; simp only [hlam', ite_eq_left hmem]
        rw [hsq, avg_rmsUpdate_sq a (lam i)]
      · have hsq : (fun x : ∀ v, X v => (lam' i x) ^ 2) =
            fun x : ∀ v, X v => (lam i x) ^ 2 := by
          funext x; simp only [hlam', ite_eq_right hmem]
        rw [hsq]

/--
Lemma A.4 of TR18-006 (repeated Cauchy–Schwarz), general form.

Variables are indexed by a finite type `V`, the variable `v` ranging uniformly
and independently over `X v`; factors are indexed by a finite type `I`.  The
incidence structure `e` assigns to every variable the two *distinct* factors
that read it -- this is the paper's "each `Xᵣ` appears exactly twice, as
`Y_{i'j'}` and `Y_{i''j''}` with `i' ≠ i''`" -- and `hdep` says that `lam i` is
a function of the variables assigned to `i`.  Then

`E[∏ᵢ |λᵢ|] ≤ ∏ᵢ √(E[λᵢ²])`.
-/
theorem avg_prod_abs_le_prod_sqrt_avg_sq
    (e : V → I × I) (lam : I → (∀ v, X v) → ℝ)
    (hne : ∀ v : V, (e v).1 ≠ (e v).2)
    (hdep : ∀ (i : I) (x y : ∀ v, X v),
      (∀ v : V, ((e v).1 = i ∨ (e v).2 = i) → x v = y v) → lam i x = lam i y) :
    Probability.avg (fun x : ∀ v, X v => ∏ i : I, |lam i x|) ≤
      ∏ i : I, Real.sqrt (Probability.avg (fun x : ∀ v, X v => (lam i x) ^ 2)) :=
  avg_prod_abs_le_prod_sqrt_avg_sq_aux e Finset.univ lam (fun v _ => hne v)
    (fun i x y h => hdep i x y fun v hinc => h v (Finset.mem_univ v) hinc)

/--
Marginalization: a function of an injectively-indexed subfamily of the
coordinates has the same uniform average over the whole product as over the
subfamily.

This is what identifies the paper's right-hand factor
`E_{Y_{i1},…,Y_{i s_i}}[λ_i²]` -- an expectation over the tuple of variables
that `λ_i` actually reads -- with the expectation of `λ_i²` over all of
`X₁,…,Xₙ`, which is the form `avg_prod_abs_le_prod_sqrt_avg_sq` uses.
-/
theorem avg_comp_restrict {J : Type*} [Fintype J] [DecidableEq J]
    (ι : J → V) (hι : Function.Injective ι) (h : (∀ j : J, X (ι j)) → ℝ) :
    Probability.avg (fun x : ∀ v, X v => h (fun j => x (ι j))) = Probability.avg h := by
  classical
  set p : V → Prop := fun v => ∃ j : J, ι j = v with hp
  have hEbij : Function.Bijective (fun j : J => (⟨ι j, ⟨j, rfl⟩⟩ : {v // p v})) := by
    constructor
    · intro j j' hjj'
      exact hι (congrArg Subtype.val hjj')
    · rintro ⟨v, j, rfl⟩
      exact ⟨j, rfl⟩
  set E : J ≃ {v // p v} := Equiv.ofBijective _ hEbij with hE
  set F : (∀ j : J, X (ι j)) ≃ (∀ v : {v // p v}, X v.1) :=
    Equiv.piCongrLeft (fun v : {v // p v} => X v.1) E with hF
  set G : (∀ v, X v) ≃
      ((∀ v : {v // p v}, X v.1) × ∀ v : {v // ¬ p v}, X v.1) :=
    Equiv.piEquivPiSubtypeProd p X with hG
  have hkey : ∀ q : (∀ v : {v // p v}, X v.1) × (∀ v : {v // ¬ p v}, X v.1),
      (fun j : J => G.symm q (ι j)) = F.symm q.1 := by
    intro q
    funext j
    have hpj : p (ι j) := ⟨j, rfl⟩
    have hleft : G.symm q (ι j) = q.1 ⟨ι j, hpj⟩ := by
      simp only [hG, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hpj]
    have hright : F.symm q.1 j = q.1 (E j) :=
      Equiv.piCongrLeft_symm_apply (fun v : {v // p v} => X v.1) E q.1 j
    rw [hleft, hright]
    exact rfl
  calc
    Probability.avg (fun x : ∀ v, X v => h (fun j => x (ι j)))
        = Probability.avg (fun q : (∀ v : {v // p v}, X v.1) × ∀ v : {v // ¬ p v}, X v.1 =>
            h (fun j : J => G.symm q (ι j))) :=
          (Probability.avg_equiv G.symm (fun x : ∀ v, X v => h (fun j => x (ι j)))).symm
    _ = Probability.avg (fun q : (∀ v : {v // p v}, X v.1) × ∀ v : {v // ¬ p v}, X v.1 =>
            h (F.symm q.1)) :=
          congrArg Probability.avg (funext fun q => by rw [hkey q])
    _ = Probability.avg (fun f : ∀ v : {v // p v}, X v.1 =>
            Probability.avg (fun _ : ∀ v : {v // ¬ p v}, X v.1 => h (F.symm f))) :=
          Probability.avg_prod_eq_avg_avg
            (fun (f : ∀ v : {v // p v}, X v.1)
                (_ : ∀ v : {v // ¬ p v}, X v.1) => h (F.symm f))
    _ = Probability.avg (fun f : ∀ v : {v // p v}, X v.1 => h (F.symm f)) :=
          congrArg Probability.avg (funext fun f => Probability.avg_const _)
    _ = Probability.avg h := Probability.avg_equiv F.symm h

end Ambient

section FourCycle

universe u

/-- The four coordinate types of the cyclic `m = 4` instance of Lemma A.4. -/
def cycle4Fam (A B C D : Type u) : Fin 4 → Type u := ![A, B, C, D]

instance cycle4Fam_fintype (A B C D : Type u)
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] :
    ∀ i : Fin 4, Fintype (cycle4Fam A B C D i)
  | 0 => inferInstanceAs (Fintype A)
  | 1 => inferInstanceAs (Fintype B)
  | 2 => inferInstanceAs (Fintype C)
  | 3 => inferInstanceAs (Fintype D)

instance cycle4Fam_nonempty (A B C D : Type u)
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] :
    ∀ i : Fin 4, Nonempty (cycle4Fam A B C D i)
  | 0 => inferInstanceAs (Nonempty A)
  | 1 => inferInstanceAs (Nonempty B)
  | 2 => inferInstanceAs (Nonempty C)
  | 3 => inferInstanceAs (Nonempty D)

/-- The four-fold product as a dependent tuple over `Fin 4`. -/
def cycle4Equiv (A B C D : Type u) :
    (∀ i : Fin 4, cycle4Fam A B C D i) ≃ A × B × C × D where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p :=
    Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2.1
      (Fin.cons p.2.2.2 (fun i : Fin 0 => i.elim0))))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- The cyclic incidence structure `A–B–C–D–A` of the four-factor instance. -/
def cycle4Incidence : Fin 4 → Fin 4 × Fin 4 := ![(0, 3), (0, 1), (1, 2), (2, 3)]

/-- The four factors of the cyclic instance, read off a four-fold product. -/
def cycle4Lam {A B C D : Type u}
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    Fin 4 → (A × B × C × D) → ℝ :=
  fun i p =>
    ![fAB p.1 p.2.1, fBC p.2.1 p.2.2.1, fCD p.2.2.1 p.2.2.2, fDA p.2.2.2 p.1] i

section Marginal

variable {P Q R : Type*} [Fintype P] [Fintype Q] [Fintype R]
  [Nonempty P] [Nonempty Q] [Nonempty R]

/-- Dropping an unused right factor of a product average. -/
theorem avg_pairFst_of_prod (g : P → Q → ℝ) :
    Probability.avg (fun z : (P × Q) × R => g z.1.1 z.1.2) =
      Probability.avg (fun y : P × Q => g y.1 y.2) := by
  rw [Probability.avg_prod_eq_avg_avg (fun (y : P × Q) (_ : R) => g y.1 y.2)]
  exact congrArg Probability.avg (funext fun _ => Probability.avg_const _)

end Marginal

variable {A B C D : Type u} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

/-- Marginal of a four-fold product average onto the first two coordinates. -/
theorem avg_prod4_marginal_ab (g : A → B → ℝ) :
    Probability.avg (fun p : A × B × C × D => g p.1 p.2.1) =
      Probability.avg (fun y : A × B => g y.1 y.2) :=
  (Probability.avg_equiv
      ({ toFun := fun p : A × B × C × D => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))
         invFun := fun z => (z.1.1, z.1.2, z.2.1, z.2.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (A × B × C × D) ≃ (A × B) × (C × D))
      (fun z : (A × B) × (C × D) => g z.1.1 z.1.2)).trans
    (avg_pairFst_of_prod g)

/-- Marginal of a four-fold product average onto the second and third coordinates. -/
theorem avg_prod4_marginal_bc (g : B → C → ℝ) :
    Probability.avg (fun p : A × B × C × D => g p.2.1 p.2.2.1) =
      Probability.avg (fun y : B × C => g y.1 y.2) :=
  (Probability.avg_equiv
      ({ toFun := fun p : A × B × C × D => ((p.2.1, p.2.2.1), (p.1, p.2.2.2))
         invFun := fun z => (z.2.1, z.1.1, z.1.2, z.2.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (A × B × C × D) ≃ (B × C) × (A × D))
      (fun z : (B × C) × (A × D) => g z.1.1 z.1.2)).trans
    (avg_pairFst_of_prod g)

/-- Marginal of a four-fold product average onto the last two coordinates. -/
theorem avg_prod4_marginal_cd (g : C → D → ℝ) :
    Probability.avg (fun p : A × B × C × D => g p.2.2.1 p.2.2.2) =
      Probability.avg (fun y : C × D => g y.1 y.2) :=
  (Probability.avg_equiv
      ({ toFun := fun p : A × B × C × D => ((p.2.2.1, p.2.2.2), (p.1, p.2.1))
         invFun := fun z => (z.2.1, z.2.2, z.1.1, z.1.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (A × B × C × D) ≃ (C × D) × (A × B))
      (fun z : (C × D) × (A × B) => g z.1.1 z.1.2)).trans
    (avg_pairFst_of_prod g)

/-- Marginal of a four-fold product average onto the last and first coordinates. -/
theorem avg_prod4_marginal_da (g : D → A → ℝ) :
    Probability.avg (fun p : A × B × C × D => g p.2.2.2 p.1) =
      Probability.avg (fun y : D × A => g y.1 y.2) :=
  (Probability.avg_equiv
      ({ toFun := fun p : A × B × C × D => ((p.2.2.2, p.1), (p.2.1, p.2.2.1))
         invFun := fun z => (z.1.2, z.2.1, z.2.2, z.1.1)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (A × B × C × D) ≃ (D × A) × (B × C))
      (fun z : (D × A) × (B × C) => g z.1.1 z.1.2)).trans
    (avg_pairFst_of_prod g)

/--
The cyclic `m = 4` instance of TR18-006 Lemma A.4 (`A–B–C–D–A`), derived from
the general statement `avg_prod_abs_le_prod_sqrt_avg_sq` by specializing the
variable index to `Fin 4`, the coordinate family to `![A, B, C, D]` and the
incidence structure to `cycle4Incidence`.
-/
theorem cycle4_avg_prod_abs_le_prod_sqrt_avg_sq
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    Probability.avg (fun p : A × B × C × D =>
      |fAB p.1 p.2.1 * fBC p.2.1 p.2.2.1 *
        fCD p.2.2.1 p.2.2.2 * fDA p.2.2.2 p.1|) ≤
      Real.sqrt (Probability.avg (fun y : A × B => (fAB y.1 y.2) ^ 2)) *
        Real.sqrt (Probability.avg (fun y : B × C => (fBC y.1 y.2) ^ 2)) *
          Real.sqrt (Probability.avg (fun y : C × D => (fCD y.1 y.2) ^ 2)) *
            Real.sqrt (Probability.avg (fun y : D × A => (fDA y.1 y.2) ^ 2)) := by
  classical
  have hne : ∀ v : Fin 4, (cycle4Incidence v).1 ≠ (cycle4Incidence v).2 := by decide
  set Lam : Fin 4 → (A × B × C × D) → ℝ := cycle4Lam fAB fBC fCD fDA with hLam
  set q : (∀ v : Fin 4, cycle4Fam A B C D v) ≃ A × B × C × D :=
    cycle4Equiv A B C D with hq
  have hdep : ∀ (i : Fin 4) (x y : ∀ v : Fin 4, cycle4Fam A B C D v),
      (∀ v : Fin 4,
        ((cycle4Incidence v).1 = i ∨ (cycle4Incidence v).2 = i) → x v = y v) →
      Lam i (q x) = Lam i (q y) := by
    intro i x y h
    fin_cases i
    · show fAB (x 0) (x 1) = fAB (y 0) (y 1)
      rw [h 0 (Or.inl rfl), h 1 (Or.inl rfl)]
    · show fBC (x 1) (x 2) = fBC (y 1) (y 2)
      rw [h 1 (Or.inr rfl), h 2 (Or.inl rfl)]
    · show fCD (x 2) (x 3) = fCD (y 2) (y 3)
      rw [h 2 (Or.inr rfl), h 3 (Or.inl rfl)]
    · show fDA (x 3) (x 0) = fDA (y 3) (y 0)
      rw [h 3 (Or.inr rfl), h 0 (Or.inr rfl)]
  have key := avg_prod_abs_le_prod_sqrt_avg_sq (X := cycle4Fam A B C D)
    cycle4Incidence (fun i x => Lam i (q x)) hne hdep
  have hLHS :
      Probability.avg (fun x : ∀ v : Fin 4, cycle4Fam A B C D v =>
          ∏ i : Fin 4, |Lam i (q x)|) =
        Probability.avg (fun p : A × B × C × D =>
          |fAB p.1 p.2.1 * fBC p.2.1 p.2.2.1 *
            fCD p.2.2.1 p.2.2.2 * fDA p.2.2.2 p.1|) := by
    rw [Probability.avg_equiv q (fun p : A × B × C × D => ∏ i : Fin 4, |Lam i p|)]
    refine congrArg Probability.avg (funext fun p => ?_)
    simp [Fin.prod_univ_four, hLam, cycle4Lam, abs_mul]
  have hsq : ∀ i : Fin 4,
      Probability.avg (fun x : ∀ v : Fin 4, cycle4Fam A B C D v => (Lam i (q x)) ^ 2) =
        Probability.avg (fun p : A × B × C × D => (Lam i p) ^ 2) := fun i =>
    Probability.avg_equiv q (fun p : A × B × C × D => (Lam i p) ^ 2)
  rw [hLHS] at key
  refine key.trans (le_of_eq ?_)
  rw [Fin.prod_univ_four]
  rw [hsq 0, hsq 1, hsq 2, hsq 3]
  have e0 : Probability.avg (fun p : A × B × C × D => (Lam 0 p) ^ 2) =
      Probability.avg (fun y : A × B => (fAB y.1 y.2) ^ 2) :=
    avg_prod4_marginal_ab (fun a b => (fAB a b) ^ 2)
  have e1 : Probability.avg (fun p : A × B × C × D => (Lam 1 p) ^ 2) =
      Probability.avg (fun y : B × C => (fBC y.1 y.2) ^ 2) :=
    avg_prod4_marginal_bc (fun b c => (fBC b c) ^ 2)
  have e2 : Probability.avg (fun p : A × B × C × D => (Lam 2 p) ^ 2) =
      Probability.avg (fun y : C × D => (fCD y.1 y.2) ^ 2) :=
    avg_prod4_marginal_cd (fun c d => (fCD c d) ^ 2)
  have e3 : Probability.avg (fun p : A × B × C × D => (Lam 3 p) ^ 2) =
      Probability.avg (fun y : D × A => (fDA y.1 y.2) ^ 2) :=
    avg_prod4_marginal_da (fun d a => (fDA d a) ^ 2)
  rw [e0, e1, e2, e3]

end FourCycle

section UniverseLift

universe w u₁ u₂ u₃ u₄

/-- A four-fold product of universe-lifted types is the lift of the product. -/
def uliftProd4Equiv (A : Type u₁) (B : Type u₂) (C : Type u₃) (D : Type u₄) :
    (ULift.{w} A × ULift.{w} B × ULift.{w} C × ULift.{w} D) ≃ A × B × C × D where
  toFun z := (z.1.down, z.2.1.down, z.2.2.1.down, z.2.2.2.down)
  invFun p := (⟨p.1⟩, ⟨p.2.1⟩, ⟨p.2.2.1⟩, ⟨p.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A pair of universe-lifted types is the lift of the pair. -/
def uliftProd2Equiv (P : Type u₁) (Q : Type u₂) :
    (ULift.{w} P × ULift.{w} Q) ≃ P × Q where
  toFun z := (z.1.down, z.2.down)
  invFun p := (⟨p.1⟩, ⟨p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/--
Lemma A.4 of TR18-006 at `m = 4` with the cyclic pairing `A–B–C–D–A`, in the form
`|E[f_AB · f_BC · f_CD · f_DA]| ≤ ∏ √E[f²]`, with the four coordinate types allowed to live in
different universes.

This is the statement of `four_cycle_abs_avg_mul_le_sqrt_avgs`, obtained here as a
specialization of the general Lemma A.4 `avg_prod_abs_le_prod_sqrt_avg_sq` instead of a direct
four-fold Cauchy-Schwarz computation.
-/
theorem fourCycle_abs_avg_mul_le_sqrt_avgs
    {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    |Probability.avg (fun x : A × B × C × D =>
      fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1)| ≤
      Real.sqrt (Probability.avg (fun y : A × B => (fAB y.1 y.2) ^ 2)) *
        Real.sqrt (Probability.avg (fun y : B × C => (fBC y.1 y.2) ^ 2)) *
          Real.sqrt (Probability.avg (fun y : C × D => (fCD y.1 y.2) ^ 2)) *
            Real.sqrt (Probability.avg (fun y : D × A => (fDA y.1 y.2) ^ 2)) := by
  classical
  have key := cycle4_avg_prod_abs_le_prod_sqrt_avg_sq
    (A := ULift.{max u₁ u₂ u₃ u₄} A) (B := ULift.{max u₁ u₂ u₃ u₄} B)
    (C := ULift.{max u₁ u₂ u₃ u₄} C) (D := ULift.{max u₁ u₂ u₃ u₄} D)
    (fun a b => fAB a.down b.down) (fun b c => fBC b.down c.down)
    (fun c d => fCD c.down d.down) (fun d a => fDA d.down a.down)
  have hL :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃ u₄} A × ULift.{max u₁ u₂ u₃ u₄} B ×
          ULift.{max u₁ u₂ u₃ u₄} C × ULift.{max u₁ u₂ u₃ u₄} D =>
        |fAB z.1.down z.2.1.down * fBC z.2.1.down z.2.2.1.down *
          fCD z.2.2.1.down z.2.2.2.down * fDA z.2.2.2.down z.1.down|) =
        Probability.avg (fun p : A × B × C × D =>
          |fAB p.1 p.2.1 * fBC p.2.1 p.2.2.1 *
            fCD p.2.2.1 p.2.2.2 * fDA p.2.2.2 p.1|) :=
    Probability.avg_equiv
      ((uliftProd4Equiv A B C D :
        (ULift.{max u₁ u₂ u₃ u₄} A × ULift.{max u₁ u₂ u₃ u₄} B × ULift.{max u₁ u₂ u₃ u₄} C ×
          ULift.{max u₁ u₂ u₃ u₄} D) ≃ A × B × C × D))
      (fun p : A × B × C × D =>
        |fAB p.1 p.2.1 * fBC p.2.1 p.2.2.1 *
          fCD p.2.2.1 p.2.2.2 * fDA p.2.2.2 p.1|)
  have hAB :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃ u₄} A × ULift.{max u₁ u₂ u₃ u₄} B =>
        (fAB z.1.down z.2.down) ^ 2) =
        Probability.avg (fun y : A × B => (fAB y.1 y.2) ^ 2) :=
    Probability.avg_equiv
      ((uliftProd2Equiv A B :
        (ULift.{max u₁ u₂ u₃ u₄} A × ULift.{max u₁ u₂ u₃ u₄} B) ≃ A × B))
      (fun y : A × B => (fAB y.1 y.2) ^ 2)
  have hBC :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃ u₄} B × ULift.{max u₁ u₂ u₃ u₄} C =>
        (fBC z.1.down z.2.down) ^ 2) =
        Probability.avg (fun y : B × C => (fBC y.1 y.2) ^ 2) :=
    Probability.avg_equiv
      ((uliftProd2Equiv B C :
        (ULift.{max u₁ u₂ u₃ u₄} B × ULift.{max u₁ u₂ u₃ u₄} C) ≃ B × C))
      (fun y : B × C => (fBC y.1 y.2) ^ 2)
  have hCD :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃ u₄} C × ULift.{max u₁ u₂ u₃ u₄} D =>
        (fCD z.1.down z.2.down) ^ 2) =
        Probability.avg (fun y : C × D => (fCD y.1 y.2) ^ 2) :=
    Probability.avg_equiv
      ((uliftProd2Equiv C D :
        (ULift.{max u₁ u₂ u₃ u₄} C × ULift.{max u₁ u₂ u₃ u₄} D) ≃ C × D))
      (fun y : C × D => (fCD y.1 y.2) ^ 2)
  have hDA :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃ u₄} D × ULift.{max u₁ u₂ u₃ u₄} A =>
        (fDA z.1.down z.2.down) ^ 2) =
        Probability.avg (fun y : D × A => (fDA y.1 y.2) ^ 2) :=
    Probability.avg_equiv
      ((uliftProd2Equiv D A :
        (ULift.{max u₁ u₂ u₃ u₄} D × ULift.{max u₁ u₂ u₃ u₄} A) ≃ D × A))
      (fun y : D × A => (fDA y.1 y.2) ^ 2)
  rw [hL, hAB, hBC, hCD, hDA] at key
  exact le_trans (Probability.abs_avg_le_avg_abs _) key

end UniverseLift

section Triangle

universe u

/-- The three coordinate types of the triangular `m = 3` instance of Lemma A.4. -/
def triangleFam (W P Q : Type u) : Fin 3 → Type u := ![W, P, Q]

instance triangleFam_fintype (W P Q : Type u)
    [Fintype W] [Fintype P] [Fintype Q] :
    ∀ i : Fin 3, Fintype (triangleFam W P Q i)
  | 0 => inferInstanceAs (Fintype W)
  | 1 => inferInstanceAs (Fintype P)
  | 2 => inferInstanceAs (Fintype Q)

instance triangleFam_nonempty (W P Q : Type u)
    [Nonempty W] [Nonempty P] [Nonempty Q] :
    ∀ i : Fin 3, Nonempty (triangleFam W P Q i)
  | 0 => inferInstanceAs (Nonempty W)
  | 1 => inferInstanceAs (Nonempty P)
  | 2 => inferInstanceAs (Nonempty Q)

/-- The three-fold product as a dependent tuple over `Fin 3`. -/
def triangleEquiv (W P Q : Type u) :
    (∀ i : Fin 3, triangleFam W P Q i) ≃ W × P × Q where
  toFun x := (x 0, x 1, x 2)
  invFun p :=
    Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 (fun i : Fin 0 => i.elim0)))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/--
The triangular incidence structure of the three-factor instance: the variable
`W` is read by the factors `a` and `b`, the variable `P` by `a` and `c`, and
the variable `Q` by `b` and `c`.
-/
def triangleIncidence : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The three factors of the triangular instance, read off a three-fold product. -/
def triangleLam {W P Q : Type u}
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    Fin 3 → (W × P × Q) → ℝ :=
  fun i p => ![a p.1 p.2.1, b p.1 p.2.2, c p.2.1 p.2.2] i

variable {W P Q : Type u} [Fintype W] [Fintype P] [Fintype Q]
  [Nonempty W] [Nonempty P] [Nonempty Q]

/-- Marginal of a three-fold product average onto the first two coordinates. -/
theorem avg_prod3_marginal_wp (g : W → P → ℝ) :
    Probability.avg (fun p : W × P × Q => g p.1 p.2.1) =
      Probability.avg (fun y : W × P => g y.1 y.2) :=
  (Probability.avg_equiv
      ({ toFun := fun p : W × P × Q => ((p.1, p.2.1), p.2.2)
         invFun := fun z => (z.1.1, z.1.2, z.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (W × P × Q) ≃ (W × P) × Q)
      (fun z : (W × P) × Q => g z.1.1 z.1.2)).trans
    (avg_pairFst_of_prod g)

/-- Marginal of a three-fold product average onto the outer two coordinates. -/
theorem avg_prod3_marginal_wq (g : W → Q → ℝ) :
    Probability.avg (fun p : W × P × Q => g p.1 p.2.2) =
      Probability.avg (fun y : W × Q => g y.1 y.2) :=
  (Probability.avg_equiv
      ({ toFun := fun p : W × P × Q => ((p.1, p.2.2), p.2.1)
         invFun := fun z => (z.1.1, z.2, z.1.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (W × P × Q) ≃ (W × Q) × P)
      (fun z : (W × Q) × P => g z.1.1 z.1.2)).trans
    (avg_pairFst_of_prod g)

/-- Marginal of a three-fold product average onto the last two coordinates. -/
theorem avg_prod3_marginal_pq (g : P → Q → ℝ) :
    Probability.avg (fun p : W × P × Q => g p.2.1 p.2.2) =
      Probability.avg (fun y : P × Q => g y.1 y.2) :=
  (Probability.avg_equiv
      ({ toFun := fun p : W × P × Q => ((p.2.1, p.2.2), p.1)
         invFun := fun z => (z.2, z.1.1, z.1.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : (W × P × Q) ≃ (P × Q) × W)
      (fun z : (P × Q) × W => g z.1.1 z.1.2)).trans
    (avg_pairFst_of_prod g)

/--
The triangular `m = 3` instance of TR18-006 Lemma A.4, derived from the
general statement by specializing the variable index to `Fin 3`, the
coordinate family to `![W, P, Q]` and the incidence structure to
`triangleIncidence`.
-/
theorem triangle_avg_prod_abs_le_prod_sqrt_avg_sq
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    Probability.avg (fun p : W × P × Q =>
      |a p.1 p.2.1 * b p.1 p.2.2 * c p.2.1 p.2.2|) ≤
      Real.sqrt (Probability.avg (fun y : W × P => (a y.1 y.2) ^ 2)) *
        Real.sqrt (Probability.avg (fun y : W × Q => (b y.1 y.2) ^ 2)) *
          Real.sqrt (Probability.avg (fun y : P × Q => (c y.1 y.2) ^ 2)) := by
  classical
  have hne : ∀ v : Fin 3, (triangleIncidence v).1 ≠ (triangleIncidence v).2 := by
    decide
  set Lam : Fin 3 → (W × P × Q) → ℝ := triangleLam a b c with hLam
  set q : (∀ v : Fin 3, triangleFam W P Q v) ≃ W × P × Q :=
    triangleEquiv W P Q with hq
  have hdep : ∀ (i : Fin 3) (x y : ∀ v : Fin 3, triangleFam W P Q v),
      (∀ v : Fin 3,
        ((triangleIncidence v).1 = i ∨ (triangleIncidence v).2 = i) →
          x v = y v) →
      Lam i (q x) = Lam i (q y) := by
    intro i x y h
    fin_cases i
    · show a (x 0) (x 1) = a (y 0) (y 1)
      rw [h 0 (Or.inl rfl), h 1 (Or.inl rfl)]
    · show b (x 0) (x 2) = b (y 0) (y 2)
      rw [h 0 (Or.inr rfl), h 2 (Or.inl rfl)]
    · show c (x 1) (x 2) = c (y 1) (y 2)
      rw [h 1 (Or.inr rfl), h 2 (Or.inr rfl)]
  have key := avg_prod_abs_le_prod_sqrt_avg_sq (X := triangleFam W P Q)
    triangleIncidence (fun i x => Lam i (q x)) hne hdep
  have hLHS :
      Probability.avg (fun x : ∀ v : Fin 3, triangleFam W P Q v =>
          ∏ i : Fin 3, |Lam i (q x)|) =
        Probability.avg (fun p : W × P × Q =>
          |a p.1 p.2.1 * b p.1 p.2.2 * c p.2.1 p.2.2|) := by
    rw [Probability.avg_equiv q (fun p : W × P × Q => ∏ i : Fin 3, |Lam i p|)]
    refine congrArg Probability.avg (funext fun p => ?_)
    simp [Fin.prod_univ_three, hLam, triangleLam, abs_mul]
  have hsq : ∀ i : Fin 3,
      Probability.avg (fun x : ∀ v : Fin 3, triangleFam W P Q v => (Lam i (q x)) ^ 2) =
        Probability.avg (fun p : W × P × Q => (Lam i p) ^ 2) := fun i =>
    Probability.avg_equiv q (fun p : W × P × Q => (Lam i p) ^ 2)
  rw [hLHS] at key
  refine key.trans (le_of_eq ?_)
  rw [Fin.prod_univ_three, hsq 0, hsq 1, hsq 2]
  have e0 : Probability.avg (fun p : W × P × Q => (Lam 0 p) ^ 2) =
      Probability.avg (fun y : W × P => (a y.1 y.2) ^ 2) :=
    avg_prod3_marginal_wp (fun w p => (a w p) ^ 2)
  have e1 : Probability.avg (fun p : W × P × Q => (Lam 1 p) ^ 2) =
      Probability.avg (fun y : W × Q => (b y.1 y.2) ^ 2) :=
    avg_prod3_marginal_wq (fun w q => (b w q) ^ 2)
  have e2 : Probability.avg (fun p : W × P × Q => (Lam 2 p) ^ 2) =
      Probability.avg (fun y : P × Q => (c y.1 y.2) ^ 2) :=
    avg_prod3_marginal_pq (fun p q => (c p q) ^ 2)
  rw [e0, e1, e2]

end Triangle

section TriangleUniverseLift

universe u₁ u₂ u₃

/--
Lemma A.4 of TR18-006 at `m = 3` with the triangular pairing, in the form
`|E[a(w,p) · b(w,q) · c(p,q)]| ≤ √E[a²] · √E[b²] · √E[c²]`, with the three coordinate types
allowed to live in different universes.

This is the statement of `triple_abs_avg_mul_le_sqrt_avgs`, obtained here as a specialization of
the general Lemma A.4.
-/
theorem triangle_abs_avg_mul_le_sqrt_avgs
    {W : Type u₁} {P : Type u₂} {Q : Type u₃}
    [Fintype W] [Fintype P] [Fintype Q] [Nonempty W] [Nonempty P] [Nonempty Q]
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    |Probability.avg (fun x : W × P × Q =>
      a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2)| ≤
      Real.sqrt (Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        Real.sqrt (Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          Real.sqrt (Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) := by
  classical
  have key := triangle_avg_prod_abs_le_prod_sqrt_avg_sq
    (W := ULift.{max u₁ u₂ u₃} W) (P := ULift.{max u₁ u₂ u₃} P)
    (Q := ULift.{max u₁ u₂ u₃} Q)
    (fun w p => a w.down p.down) (fun w q => b w.down q.down)
    (fun p q => c p.down q.down)
  have hL :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃} W × ULift.{max u₁ u₂ u₃} P ×
          ULift.{max u₁ u₂ u₃} Q =>
        |a z.1.down z.2.1.down * b z.1.down z.2.2.down *
          c z.2.1.down z.2.2.down|) =
        Probability.avg (fun p : W × P × Q =>
          |a p.1 p.2.1 * b p.1 p.2.2 * c p.2.1 p.2.2|) :=
    Probability.avg_equiv
      ({ toFun := fun z : ULift.{max u₁ u₂ u₃} W × ULift.{max u₁ u₂ u₃} P ×
            ULift.{max u₁ u₂ u₃} Q => (z.1.down, z.2.1.down, z.2.2.down)
         invFun := fun p => (⟨p.1⟩, ⟨p.2.1⟩, ⟨p.2.2⟩)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (ULift.{max u₁ u₂ u₃} W × ULift.{max u₁ u₂ u₃} P ×
          ULift.{max u₁ u₂ u₃} Q) ≃ W × P × Q)
      (fun p : W × P × Q => |a p.1 p.2.1 * b p.1 p.2.2 * c p.2.1 p.2.2|)
  have hWP :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃} W × ULift.{max u₁ u₂ u₃} P =>
        (a z.1.down z.2.down) ^ 2) =
        Probability.avg (fun y : W × P => (a y.1 y.2) ^ 2) :=
    Probability.avg_equiv
      ((uliftProd2Equiv W P :
        (ULift.{max u₁ u₂ u₃} W × ULift.{max u₁ u₂ u₃} P) ≃ W × P))
      (fun y : W × P => (a y.1 y.2) ^ 2)
  have hWQ :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃} W × ULift.{max u₁ u₂ u₃} Q =>
        (b z.1.down z.2.down) ^ 2) =
        Probability.avg (fun y : W × Q => (b y.1 y.2) ^ 2) :=
    Probability.avg_equiv
      ((uliftProd2Equiv W Q :
        (ULift.{max u₁ u₂ u₃} W × ULift.{max u₁ u₂ u₃} Q) ≃ W × Q))
      (fun y : W × Q => (b y.1 y.2) ^ 2)
  have hPQ :
      Probability.avg (fun z : ULift.{max u₁ u₂ u₃} P × ULift.{max u₁ u₂ u₃} Q =>
        (c z.1.down z.2.down) ^ 2) =
        Probability.avg (fun y : P × Q => (c y.1 y.2) ^ 2) :=
    Probability.avg_equiv
      ((uliftProd2Equiv P Q :
        (ULift.{max u₁ u₂ u₃} P × ULift.{max u₁ u₂ u₃} Q) ≃ P × Q))
      (fun y : P × Q => (c y.1 y.2) ^ 2)
  rw [hL, hWP, hWQ, hPQ] at key
  exact le_trans (Probability.abs_avg_le_avg_abs _) key

end TriangleUniverseLift

end AppendixA4

end Grassmann.Pseudorandom
