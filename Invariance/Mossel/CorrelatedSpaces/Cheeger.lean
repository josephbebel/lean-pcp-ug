import Expanders.Cheeger.Finite
import Invariance.Mossel.CorrelatedSpaces.CondExp

/-!
# Cheeger bound on maximal correlation

This file proves Lemma 2.9 of Mossel, "Gaussian bounds for noise correlation of functions",
from the finite Cheeger/Poincaré inequality of `Expanders.Cheeger.Finite`. A correlated pair
defines a reversible Markov chain on the bipartite state space `X ⊕ Y`; a spectral gap for this
chain gives a contraction of the conditional expectation operator, and the results below turn
that contraction into the maximal-correlation bound `1 - α²/2`, where `α` is the smallest atom
mass and the positive support graph is connected.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem sum_div_const {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    (∑ i : ι, f i / c) = (∑ i : ι, f i) / c := by
  calc
    (∑ i : ι, f i / c)
        = ∑ i : ι, f i * c⁻¹ := by
        simp [div_eq_mul_inv]
    _ = (∑ i : ι, f i) * c⁻¹ := by
        rw [Finset.sum_mul]
    _ = (∑ i : ι, f i) / c := by
        rw [div_eq_mul_inv]

theorem secondMoment_contraction_of_rayleigh_tests
    {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ1 : ρ ≤ 1)
    (htest : ∀ c : ℝ, 0 ≤ c →
      c * a ≤ ρ * ((1 / 2 : ℝ) * c ^ (2 : ℕ) * a + (1 / 2 : ℝ) * b)) :
    a ≤ ρ ^ (2 : ℕ) * b := by
  by_cases hazero : a = 0
  · subst a
    exact mul_nonneg (sq_nonneg ρ) hb
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hazero)
  by_cases hbzero : b = 0
  · subst b
    have h := htest 1 (by norm_num)
    have hhalf : ρ * ((1 / 2 : ℝ) * 1 ^ (2 : ℕ) * a + (1 / 2 : ℝ) * 0)
        ≤ (1 / 2 : ℝ) * a := by
      nlinarith
    have : a ≤ (1 / 2 : ℝ) * a := by
      nlinarith
    nlinarith
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbzero)
  let sa := Real.sqrt a
  let sb := Real.sqrt b
  have hsa_pos : 0 < sa := by
    exact Real.sqrt_pos.mpr hapos
  have hsb_pos : 0 < sb := by
    exact Real.sqrt_pos.mpr hbpos
  let c : ℝ := sb / sa
  have hc_nonneg : 0 ≤ c := by
    unfold c
    exact div_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg a)
  have h := htest c hc_nonneg
  have hsa_sq : sa ^ (2 : ℕ) = a := by
    unfold sa
    exact Real.sq_sqrt ha
  have hsb_sq : sb ^ (2 : ℕ) = b := by
    unfold sb
    exact Real.sq_sqrt hb
  have hc_mul_a : c * a = sa * sb := by
    unfold c
    field_simp [ne_of_gt hsa_pos]
    rw [← hsa_sq]
  have hc_sq_mul_a : c ^ (2 : ℕ) * a = b := by
    unfold c
    field_simp [ne_of_gt hsa_pos]
    rw [← hsa_sq, hsb_sq]
    ring
  have hsasb_le : sa * sb ≤ ρ * b := by
    have hterm : (1 / 2 : ℝ) * c ^ (2 : ℕ) * a = (1 / 2 : ℝ) * b := by
      calc
        (1 / 2 : ℝ) * c ^ (2 : ℕ) * a
            = (1 / 2 : ℝ) * (c ^ (2 : ℕ) * a) := by
            ring
        _ = (1 / 2 : ℝ) * b := by
            rw [hc_sq_mul_a]
    rw [hc_mul_a, hterm] at h
    nlinarith
  have hsasb_le' : sa * sb ≤ (ρ * sb) * sb := by
    rw [← hsb_sq] at hsasb_le
    nlinarith
  have hsa_le : sa ≤ ρ * sb := by
    exact le_of_mul_le_mul_right hsasb_le' hsb_pos
  have hsquare : sa ^ (2 : ℕ) ≤ (ρ * sb) ^ (2 : ℕ) := by
    exact pow_le_pow_left₀ (Real.sqrt_nonneg a) hsa_le 2
  calc
    a = sa ^ (2 : ℕ) := hsa_sq.symm
    _ ≤ (ρ * sb) ^ (2 : ℕ) := hsquare
    _ = ρ ^ (2 : ℕ) * b := by
        rw [mul_pow, hsb_sq]

/--
Stationary measure on the bipartite state space used in Mossel's
Lemma 2.9: half of the left marginal and half of the right
marginal.
-/
def bipartiteStationary
    (P : FiniteProbabilityMass (X × Y)) : FiniteProbabilityMass (X ⊕ Y) where
  weight z :=
    match z with
    | Sum.inl x => (1 / 2 : ℝ) * (marginalLeft P).weight x
    | Sum.inr y => (1 / 2 : ℝ) * (marginalRight P).weight y
  nonneg z := by
    cases z with
    | inl x =>
        exact mul_nonneg (by norm_num) ((marginalLeft P).nonneg x)
    | inr y =>
        exact mul_nonneg (by norm_num) ((marginalRight P).nonneg y)
  total := by
    classical
    rw [Fintype.sum_sum_type]
    calc
      (∑ x : X, (1 / 2 : ℝ) * (marginalLeft P).weight x) +
          (∑ y : Y, (1 / 2 : ℝ) * (marginalRight P).weight y)
          =
        (1 / 2 : ℝ) * (∑ x : X, (marginalLeft P).weight x) +
          (1 / 2 : ℝ) * (∑ y : Y, (marginalRight P).weight y) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by
          rw [(marginalLeft P).total, (marginalRight P).total]
          ring

/--
Conditional-probability transition kernel on the bipartite state space used in
the proof of Mossel's Lemma 2.9.
-/
def bipartiteKernel
    (P : FiniteProbabilityMass (X × Y)) : X ⊕ Y → X ⊕ Y → ℝ
  | Sum.inl x, Sum.inr y => P.weight (x, y) / (marginalLeft P).weight x
  | Sum.inr y, Sum.inl x => P.weight (x, y) / (marginalRight P).weight y
  | _, _ => 0

theorem bipartiteKernel_nonneg
    (P : FiniteProbabilityMass (X × Y)) (u v : X ⊕ Y) :
    0 ≤ bipartiteKernel P u v := by
  cases u with
  | inl x =>
      cases v with
      | inl x' =>
          simp [bipartiteKernel]
      | inr y =>
          exact div_nonneg (P.nonneg (x, y)) ((marginalLeft P).nonneg x)
  | inr y =>
      cases v with
      | inl x =>
          exact div_nonneg (P.nonneg (x, y)) ((marginalRight P).nonneg y)
      | inr y' =>
          simp [bipartiteKernel]

theorem bipartiteKernel_row_sum
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0) :
    ∀ u : X ⊕ Y, (∑ v : X ⊕ Y, bipartiteKernel P u v) = 1 := by
  intro u
  cases u with
  | inl x =>
      rw [Fintype.sum_sum_type]
      simp [bipartiteKernel]
      calc
        (∑ y : Y, P.weight (x, y) / (marginalLeft P).weight x)
            =
          (∑ y : Y, P.weight (x, y)) / (marginalLeft P).weight x := by
            exact sum_div_const (fun y : Y => P.weight (x, y))
              ((marginalLeft P).weight x)
        _ = (marginalLeft P).weight x / (marginalLeft P).weight x := by
            rfl
        _ = 1 := by
            exact div_self (hleft x)
  | inr y =>
      rw [Fintype.sum_sum_type]
      simp [bipartiteKernel]
      calc
        (∑ x : X, P.weight (x, y) / (marginalRight P).weight y)
            =
          (∑ x : X, P.weight (x, y)) / (marginalRight P).weight y := by
            exact sum_div_const (fun x : X => P.weight (x, y))
              ((marginalRight P).weight y)
        _ = (marginalRight P).weight y / (marginalRight P).weight y := by
            rfl
        _ = 1 := by
            exact div_self (hright y)

theorem bipartiteKernel_reversible
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0) :
    ∀ u v : X ⊕ Y,
      (bipartiteStationary P).weight u * bipartiteKernel P u v =
        (bipartiteStationary P).weight v * bipartiteKernel P v u := by
  intro u v
  cases u with
  | inl x =>
      cases v with
      | inl x' =>
          simp [bipartiteStationary, bipartiteKernel]
      | inr y =>
          change
            ((1 / 2 : ℝ) * (marginalLeft P).weight x) *
                (P.weight (x, y) / (marginalLeft P).weight x)
              =
            ((1 / 2 : ℝ) * (marginalRight P).weight y) *
                (P.weight (x, y) / (marginalRight P).weight y)
          calc
            ((1 / 2 : ℝ) * (marginalLeft P).weight x) *
                (P.weight (x, y) / (marginalLeft P).weight x)
                = (1 / 2 : ℝ) * P.weight (x, y) := by
                field_simp [hleft x]
            _ = ((1 / 2 : ℝ) * (marginalRight P).weight y) *
                (P.weight (x, y) / (marginalRight P).weight y) := by
                field_simp [hright y]
  | inr y =>
      cases v with
      | inl x =>
          change
            ((1 / 2 : ℝ) * (marginalRight P).weight y) *
                (P.weight (x, y) / (marginalRight P).weight y)
              =
            ((1 / 2 : ℝ) * (marginalLeft P).weight x) *
                (P.weight (x, y) / (marginalLeft P).weight x)
          calc
            ((1 / 2 : ℝ) * (marginalRight P).weight y) *
                (P.weight (x, y) / (marginalRight P).weight y)
                = (1 / 2 : ℝ) * P.weight (x, y) := by
                field_simp [hright y]
            _ = ((1 / 2 : ℝ) * (marginalLeft P).weight x) *
                (P.weight (x, y) / (marginalLeft P).weight x) := by
                field_simp [hleft x]
      | inr y' =>
          simp [bipartiteStationary, bipartiteKernel]

/--
The reversible finite Markov kernel on `X ⊕ Y` constructed from a correlated
pair in the proof of Mossel's Lemma 2.9.
-/
def bipartiteReversibleKernel
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0) :
    Expanders.Cheeger.ReversibleKernel (X ⊕ Y) where
  π := bipartiteStationary P
  K := bipartiteKernel P
  nonneg := bipartiteKernel_nonneg P
  row_sum := bipartiteKernel_row_sum P hleft hright
  reversible := bipartiteKernel_reversible P hleft hright

/-- Support edge relation of the bipartite graph in Mossel's Lemma 2.9: `x` and `y` are adjacent
when `(x, y)` has positive joint mass. -/
def bipartiteSupportEdge
    (P : FiniteProbabilityMass (X × Y)) : X ⊕ Y → X ⊕ Y → Prop
  | Sum.inl x, Sum.inr y => 0 < P.weight (x, y)
  | Sum.inr y, Sum.inl x => 0 < P.weight (x, y)
  | _, _ => False

/--
Graph connectedness of the positive bipartite support graph in Mossel's
Lemma 2.9.

The edge relation is `bipartiteSupportEdge P`, so paths alternate along atoms
of positive joint mass.
-/
def bipartiteSupportGraphConnected
    (P : FiniteProbabilityMass (X × Y)) : Prop :=
  ∀ u v : X ⊕ Y,
    Relation.ReflTransGen (bipartiteSupportEdge P) u v

/--
Cut-connectedness of the positive support graph, stated in the exact form used
to prove conductance: every nontrivial cut of stationary mass at most `1/2`
has a positive support edge leaving it.
-/
def bipartiteSupportCutConnected
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0) : Prop :=
  let M := bipartiteReversibleKernel P hleft hright
  ∀ S : Finset (X ⊕ Y), 0 < M.setMass S → M.setMass S ≤ (1 / 2 : ℝ) →
    ∃ u : X ⊕ Y, u ∈ S ∧ ∃ v : X ⊕ Y, v ∉ S ∧ bipartiteSupportEdge P u v

theorem bipartiteSupportPath_crosses_cut
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y)) (S : Finset (X ⊕ Y))
    {u v : X ⊕ Y} (huS : u ∈ S) (hvS : v ∉ S)
    (hpath : Relation.ReflTransGen (bipartiteSupportEdge P) u v) :
    ∃ a : X ⊕ Y, a ∈ S ∧
      ∃ b : X ⊕ Y, b ∉ S ∧ bipartiteSupportEdge P a b := by
  induction hpath with
  | refl =>
      exact False.elim (hvS huS)
  | tail hpath hab ih =>
      rename_i b c
      by_cases hbS : b ∈ S
      · exact ⟨b, hbS, c, hvS, hab⟩
      · exact ih hbS

theorem bipartiteSupportCutConnected_of_graphConnected
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    (hconnected : bipartiteSupportGraphConnected P) :
    bipartiteSupportCutConnected P hleft hright := by
  classical
  let M := bipartiteReversibleKernel P hleft hright
  intro S hSpos hSle
  have hSpos_sum :
      0 < ∑ u ∈ S, (bipartiteStationary P).weight u := by
    simpa [M, Expanders.Cheeger.ReversibleKernel.setMass, bipartiteReversibleKernel] using hSpos
  rcases (Finset.sum_pos_iff_of_nonneg
      (fun u _hu => (bipartiteStationary P).nonneg u)).mp hSpos_sum with
    ⟨u, huS, hu_pos⟩
  let T : Finset (X ⊕ Y) := Finset.univ.filter fun z : X ⊕ Y => z ∉ S
  have hS_filter :
      (Finset.univ.filter fun z : X ⊕ Y => z ∈ S) = S := by
    ext z
    simp
  have hTmass :
      M.setMass T = 1 - M.setMass S := by
    have h :=
      M.setMass_filter_not_eq_one_sub (fun z : X ⊕ Y => z ∈ S)
    simpa [T, hS_filter] using h
  have hTpos_mass : 0 < M.setMass T := by
    rw [hTmass]
    linarith
  have hTpos_sum :
      0 < ∑ v ∈ T, (bipartiteStationary P).weight v := by
    simpa [M, Expanders.Cheeger.ReversibleKernel.setMass, bipartiteReversibleKernel] using hTpos_mass
  rcases (Finset.sum_pos_iff_of_nonneg
      (fun v _hv => (bipartiteStationary P).nonneg v)).mp hTpos_sum with
    ⟨v, hvT, _hv_pos⟩
  have hvS : v ∉ S := by
    exact (Finset.mem_filter.mp hvT).2
  exact bipartiteSupportPath_crosses_cut P S huS hvS (hconnected u v)

theorem bipartiteReversibleKernel_edgeMass_ge_of_supportEdge
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hα : nonzeroAtomMassAtLeast P α)
    {u v : X ⊕ Y} (huv : bipartiteSupportEdge P u v) :
    α / 2 ≤ (bipartiteReversibleKernel P hleft hright).edgeMass u v := by
  cases u with
  | inl x =>
      cases v with
      | inl x' =>
          cases huv
      | inr y =>
          unfold bipartiteSupportEdge at huv
          have hαxy : α ≤ P.weight (x, y) := hα (x, y) (ne_of_gt huv)
          unfold Expanders.Cheeger.ReversibleKernel.edgeMass bipartiteReversibleKernel
            bipartiteStationary bipartiteKernel
          field_simp [hleft x]
          linarith
  | inr y =>
      cases v with
      | inl x =>
          unfold bipartiteSupportEdge at huv
          have hαxy : α ≤ P.weight (x, y) := hα (x, y) (ne_of_gt huv)
          unfold Expanders.Cheeger.ReversibleKernel.edgeMass bipartiteReversibleKernel
            bipartiteStationary bipartiteKernel
          field_simp [hright y]
          linarith
      | inr y' =>
          cases huv

theorem bipartiteReversibleKernel_conductanceAtLeast_of_cutConnected
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : nonzeroAtomMassAtLeast P α)
    (hcut : bipartiteSupportCutConnected P hleft hright) :
    (bipartiteReversibleKernel P hleft hright).conductanceAtLeast α := by
  classical
  let M := bipartiteReversibleKernel P hleft hright
  intro S hSpos hSle
  rcases hcut S hSpos hSle with ⟨u, huS, v, hvS, huv⟩
  have hedge_boundary : M.edgeMass u v ≤ M.boundaryMass S :=
    M.edgeMass_le_boundaryMass_of_mem_notMem S huS hvS
  have hedge_ge : α / 2 ≤ M.edgeMass u v := by
    unfold M
    exact bipartiteReversibleKernel_edgeMass_ge_of_supportEdge
      P hleft hright hα huv
  have hmass : α * M.setMass S ≤ α / 2 := by
    calc
      α * M.setMass S ≤ α * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hSle hα0
      _ = α / 2 := by ring
  exact hmass.trans (hedge_ge.trans hedge_boundary)

/-- Test function on `X ⊕ Y` whose Rayleigh quotient for the bipartite chain controls the
second moment of the conditional expectation of `g` (with shift `c`). -/
def bipartiteCheegerObservable
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) (c : ℝ) :
    X ⊕ Y → ℝ
  | Sum.inl x => c * markovRightToLeft P g x
  | Sum.inr y => g y

theorem bipartiteCheegerObservable_mean_zero
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {g : Y → ℝ} (hg : (marginalRight P).avg g = 0) (c : ℝ) :
    (bipartiteReversibleKernel P hleft hright).mean
      (bipartiteCheegerObservable P g c) = 0 := by
  classical
  have hTg : (marginalLeft P).avg (markovRightToLeft P g) = 0 :=
    marginalLeft_avg_markovRightToLeft_eq_zero P hleft hg
  unfold Expanders.Cheeger.ReversibleKernel.mean FiniteProbabilityMass.avg
    bipartiteReversibleKernel bipartiteStationary bipartiteCheegerObservable
  rw [Fintype.sum_sum_type]
  have hleft_sum :
      (∑ x : X,
          (1 / 2 : ℝ) * (marginalLeft P).weight x *
            (c * markovRightToLeft P g x))
        =
      ((1 / 2 : ℝ) * c) *
        (∑ x : X, (marginalLeft P).weight x * markovRightToLeft P g x) := by
    calc
      (∑ x : X,
          (1 / 2 : ℝ) * (marginalLeft P).weight x *
            (c * markovRightToLeft P g x))
          =
        ∑ x : X,
          ((1 / 2 : ℝ) * c) *
            ((marginalLeft P).weight x * markovRightToLeft P g x) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          ring
      _ = ((1 / 2 : ℝ) * c) *
        (∑ x : X, (marginalLeft P).weight x * markovRightToLeft P g x) := by
          rw [Finset.mul_sum]
  have hright_sum :
      (∑ y : Y,
          (1 / 2 : ℝ) * (marginalRight P).weight y * g y)
        =
      (1 / 2 : ℝ) *
        (∑ y : Y, (marginalRight P).weight y * g y) := by
    calc
      (∑ y : Y,
          (1 / 2 : ℝ) * (marginalRight P).weight y * g y)
          =
        ∑ y : Y, (1 / 2 : ℝ) * ((marginalRight P).weight y * g y) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          ring
      _ = (1 / 2 : ℝ) *
        (∑ y : Y, (marginalRight P).weight y * g y) := by
          rw [Finset.mul_sum]
  calc
    (∑ x : X,
          (1 / 2 : ℝ) * (marginalLeft P).weight x *
            (c * markovRightToLeft P g x)) +
        (∑ y : Y,
          (1 / 2 : ℝ) * (marginalRight P).weight y * g y)
        =
      ((1 / 2 : ℝ) * c) *
          (∑ x : X, (marginalLeft P).weight x * markovRightToLeft P g x) +
        (1 / 2 : ℝ) *
          (∑ y : Y, (marginalRight P).weight y * g y) := by
        rw [hleft_sum, hright_sum]
    _ = ((1 / 2 : ℝ) * c) * (marginalLeft P).avg (markovRightToLeft P g) +
        (1 / 2 : ℝ) * (marginalRight P).avg g := by
        rfl
    _ = 0 := by
        rw [hTg, hg]
        ring

theorem bipartiteCheegerObservable_secondMoment
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) (c : ℝ) :
    (bipartiteStationary P).secondMoment
      (bipartiteCheegerObservable P g c)
      =
    (1 / 2 : ℝ) * c ^ (2 : ℕ) *
        (marginalLeft P).secondMoment (markovRightToLeft P g) +
      (1 / 2 : ℝ) * (marginalRight P).secondMoment g := by
  classical
  unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
    bipartiteStationary bipartiteCheegerObservable
  rw [Fintype.sum_sum_type]
  have hleft_sum :
      (∑ x : X,
          (1 / 2 : ℝ) * (marginalLeft P).weight x *
            (c * markovRightToLeft P g x) ^ (2 : ℕ))
        =
      (1 / 2 : ℝ) * c ^ (2 : ℕ) *
        (∑ x : X,
          (marginalLeft P).weight x *
            markovRightToLeft P g x ^ (2 : ℕ)) := by
    calc
      (∑ x : X,
          (1 / 2 : ℝ) * (marginalLeft P).weight x *
            (c * markovRightToLeft P g x) ^ (2 : ℕ))
          =
        ∑ x : X,
          ((1 / 2 : ℝ) * c ^ (2 : ℕ)) *
            ((marginalLeft P).weight x *
              markovRightToLeft P g x ^ (2 : ℕ)) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          ring
      _ =
        (1 / 2 : ℝ) * c ^ (2 : ℕ) *
          (∑ x : X,
            (marginalLeft P).weight x *
              markovRightToLeft P g x ^ (2 : ℕ)) := by
          rw [Finset.mul_sum]
  have hright_sum :
      (∑ y : Y,
          (1 / 2 : ℝ) * (marginalRight P).weight y *
            g y ^ (2 : ℕ))
        =
      (1 / 2 : ℝ) *
        (∑ y : Y, (marginalRight P).weight y * g y ^ (2 : ℕ)) := by
    calc
      (∑ y : Y,
          (1 / 2 : ℝ) * (marginalRight P).weight y *
            g y ^ (2 : ℕ))
          =
        ∑ y : Y, (1 / 2 : ℝ) *
          ((marginalRight P).weight y * g y ^ (2 : ℕ)) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          ring
      _ = (1 / 2 : ℝ) *
        (∑ y : Y, (marginalRight P).weight y * g y ^ (2 : ℕ)) := by
          rw [Finset.mul_sum]
  rw [hleft_sum, hright_sum]

theorem bipartiteReversibleKernel_apply_observable_inl
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    (g : Y → ℝ) (c : ℝ) (x : X) :
    (bipartiteReversibleKernel P hleft hright).apply
        (bipartiteCheegerObservable P g c) (Sum.inl x)
      =
    markovRightToLeft P g x := by
  classical
  unfold Expanders.Cheeger.ReversibleKernel.apply bipartiteReversibleKernel
    bipartiteKernel bipartiteCheegerObservable markovRightToLeft
  rw [Fintype.sum_sum_type]
  simp
  calc
    (∑ y : Y, P.weight (x, y) / (marginalLeft P).weight x * g y)
        =
      (∑ y : Y, P.weight (x, y) * g y) /
        (marginalLeft P).weight x := by
      calc
        (∑ y : Y, P.weight (x, y) / (marginalLeft P).weight x * g y)
            =
          ∑ y : Y, (P.weight (x, y) * g y) /
            (marginalLeft P).weight x := by
            refine Finset.sum_congr rfl ?_
            intro y _hy
            ring
        _ = (∑ y : Y, P.weight (x, y) * g y) /
            (marginalLeft P).weight x := by
            exact sum_div_const (fun y : Y => P.weight (x, y) * g y)
              ((marginalLeft P).weight x)

theorem bipartiteReversibleKernel_apply_observable_inr
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    (g : Y → ℝ) (c : ℝ) (y : Y) :
    (bipartiteReversibleKernel P hleft hright).apply
        (bipartiteCheegerObservable P g c) (Sum.inr y)
      =
    c * ((∑ x : X, P.weight (x, y) * markovRightToLeft P g x) /
      (marginalRight P).weight y) := by
  classical
  unfold Expanders.Cheeger.ReversibleKernel.apply bipartiteReversibleKernel
    bipartiteKernel bipartiteCheegerObservable
  rw [Fintype.sum_sum_type]
  simp
  calc
    (∑ x : X,
        P.weight (x, y) / (marginalRight P).weight y *
          (c * markovRightToLeft P g x))
        =
      ∑ x : X,
        c * (P.weight (x, y) * markovRightToLeft P g x) /
          (marginalRight P).weight y := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        ring
    _ =
      c * ((∑ x : X, P.weight (x, y) * markovRightToLeft P g x) /
        (marginalRight P).weight y) := by
        rw [sum_div_const (fun x : X =>
          c * (P.weight (x, y) * markovRightToLeft P g x))
          ((marginalRight P).weight y)]
        rw [← Finset.mul_sum]
        ring

theorem bipartiteCheegerObservable_inner_apply
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    (g : Y → ℝ) (c : ℝ) :
    (bipartiteReversibleKernel P hleft hright).inner
      (bipartiteCheegerObservable P g c)
      ((bipartiteReversibleKernel P hleft hright).apply
        (bipartiteCheegerObservable P g c))
      =
    c * (marginalLeft P).secondMoment (markovRightToLeft P g) := by
  classical
  let Tg : X → ℝ := markovRightToLeft P g
  let M := bipartiteReversibleKernel P hleft hright
  let F : X ⊕ Y → ℝ := bipartiteCheegerObservable P g c
  have hleft_apply : ∀ x : X, M.apply F (Sum.inl x) = Tg x := by
    intro x
    exact bipartiteReversibleKernel_apply_observable_inl P hleft hright g c x
  have hright_apply : ∀ y : Y,
      M.apply F (Sum.inr y)
        = c * ((∑ x : X, P.weight (x, y) * Tg x) /
          (marginalRight P).weight y) := by
    intro y
    exact bipartiteReversibleKernel_apply_observable_inr P hleft hright g c y
  have hpair :
      pairAvg P Tg g = (marginalLeft P).secondMoment Tg := by
    exact (marginalLeft_secondMoment_markovRightToLeft_eq_pairAvg P hleft g).symm
  change M.inner F (M.apply F) =
    c * (marginalLeft P).secondMoment (markovRightToLeft P g)
  unfold Expanders.Cheeger.ReversibleKernel.inner FiniteProbabilityMass.avg
  rw [Fintype.sum_sum_type]
  simp only
  simp_rw [hleft_apply, hright_apply]
  unfold M F bipartiteReversibleKernel bipartiteStationary bipartiteCheegerObservable
  simp only
  have hleft_sum :
      (∑ x : X,
          (1 / 2 : ℝ) * (marginalLeft P).weight x *
            (c * Tg x * Tg x))
        =
      (1 / 2 : ℝ) * c * (marginalLeft P).secondMoment Tg := by
    unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
    calc
      (∑ x : X,
          (1 / 2 : ℝ) * (marginalLeft P).weight x *
            (c * Tg x * Tg x))
          =
        ∑ x : X,
          ((1 / 2 : ℝ) * c) *
            ((marginalLeft P).weight x * Tg x ^ (2 : ℕ)) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          ring
      _ =
        (1 / 2 : ℝ) * c *
          (∑ x : X, (marginalLeft P).weight x * Tg x ^ (2 : ℕ)) := by
          rw [Finset.mul_sum]
  have hright_sum :
      (∑ y : Y,
          (1 / 2 : ℝ) * (marginalRight P).weight y *
            (g y *
              (c * ((∑ x : X, P.weight (x, y) * Tg x) /
                (marginalRight P).weight y))))
        =
      (1 / 2 : ℝ) * c * pairAvg P Tg g := by
    unfold pairAvg FiniteProbabilityMass.avg
    calc
      (∑ y : Y,
          (1 / 2 : ℝ) * (marginalRight P).weight y *
            (g y *
              (c * ((∑ x : X, P.weight (x, y) * Tg x) /
                (marginalRight P).weight y))))
          =
        ∑ y : Y,
          ((1 / 2 : ℝ) * c) *
            ((∑ x : X, P.weight (x, y) * Tg x) * g y) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          field_simp [hright y]
      _ =
        (1 / 2 : ℝ) * c *
          (∑ y : Y, (∑ x : X, P.weight (x, y) * Tg x) * g y) := by
          rw [Finset.mul_sum]
      _ =
        (1 / 2 : ℝ) * c *
          (∑ p : X × Y, P.weight p * (Tg p.1 * g p.2)) := by
          congr 1
          calc
            (∑ y : Y, (∑ x : X, P.weight (x, y) * Tg x) * g y)
                =
              ∑ y : Y, ∑ x : X, P.weight (x, y) * (Tg x * g y) := by
              refine Finset.sum_congr rfl ?_
              intro y _hy
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro x _hx
              ring
            _ = ∑ x : X, ∑ y : Y, P.weight (x, y) * (Tg x * g y) := by
              rw [Finset.sum_comm]
            _ = ∑ p : X × Y, P.weight p * (Tg p.1 * g p.2) := by
              rw [Fintype.sum_prod_type]
  rw [hleft_sum, hright_sum, hpair]
  ring

/-- A spectral gap `γ ≥ 0` of the bipartite reversible chain gives the contraction
`E[(Tg)²] ≤ (1 - γ)² E[g²]` of the conditional expectation operator on centered `g`. -/
theorem cheegerRightContraction_of_bipartiteSpectralGap
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hgap : (bipartiteReversibleKernel P hleft hright).spectralGapAtLeast γ) :
    ∀ g : Y → ℝ,
      (marginalRight P).avg g = 0 →
        (marginalLeft P).secondMoment (markovRightToLeft P g)
          ≤ (1 - γ) ^ (2 : ℕ) * (marginalRight P).secondMoment g := by
  intro g hg
  let Tg : X → ℝ := markovRightToLeft P g
  let a : ℝ := (marginalLeft P).secondMoment Tg
  let b : ℝ := (marginalRight P).secondMoment g
  let ρ : ℝ := 1 - γ
  have ha : 0 ≤ a := by
    exact (marginalLeft P).secondMoment_nonneg Tg
  have hb : 0 ≤ b := by
    exact (marginalRight P).secondMoment_nonneg g
  have hρ1 : ρ ≤ 1 := by
    unfold ρ
    linarith
  have htest : ∀ c : ℝ, 0 ≤ c →
      c * a ≤ ρ * ((1 / 2 : ℝ) * c ^ (2 : ℕ) * a + (1 / 2 : ℝ) * b) := by
    intro c _hc
    let M := bipartiteReversibleKernel P hleft hright
    let F : X ⊕ Y → ℝ := bipartiteCheegerObservable P g c
    have hmean : M.mean F = 0 := by
      exact bipartiteCheegerObservable_mean_zero P hleft hright hg c
    have hray := M.inner_apply_le_of_spectralGapAtLeast hgap F hmean
    have hinner :
        M.inner F (M.apply F) = c * a := by
      unfold M F a Tg
      exact bipartiteCheegerObservable_inner_apply P hleft hright g c
    have hsecond :
        M.π.secondMoment F =
          (1 / 2 : ℝ) * c ^ (2 : ℕ) * a + (1 / 2 : ℝ) * b := by
      unfold M F a b Tg bipartiteReversibleKernel
      exact bipartiteCheegerObservable_secondMoment P g c
    rw [hinner, hsecond] at hray
    unfold ρ
    exact hray
  have hcontract := secondMoment_contraction_of_rayleigh_tests ha hb hρ1 htest
  unfold a b ρ Tg at hcontract
  exact hcontract

/--
The operator contraction in Mossel's Lemma 2.9: for every centered `g` on `Y`, the conditional
expectation `markovRightToLeft P g` has second moment at most `(1 - α²/2)²` times that of `g`.

For a correlated pair with smallest support atom at least `α` and connected bipartite support,
Cheeger's inequality for the associated reversible bipartite chain gives a spectral gap
`α²/2`, and hence this predicate (`cheegerRightContractionAtAtomBound_of_bipartiteSpectralGap`).
-/
def cheegerRightContractionAtAtomBound
    (P : FiniteProbabilityMass (X × Y)) (α : ℝ) : Prop :=
  ∀ g : Y → ℝ,
    (marginalRight P).avg g = 0 →
      (marginalLeft P).secondMoment (markovRightToLeft P g)
        ≤ (1 - α ^ (2 : ℕ) / 2) ^ (2 : ℕ) *
          (marginalRight P).secondMoment g

theorem weight_le_one_of_finiteProbabilityMass
    {Ω : Type*} [Fintype Ω] (P : FiniteProbabilityMass Ω) (ω : Ω) :
    P.weight ω ≤ 1 := by
  have hle : P.weight ω ≤ ∑ ω' : Ω, P.weight ω' :=
    Finset.single_le_sum
      (fun ω' _hω' => P.nonneg ω')
      (Finset.mem_univ ω)
  rw [P.total] at hle
  exact hle

theorem nonzeroAtomMassAtLeast_le_one
    {Ω : Type*} [Fintype Ω] {P : FiniteProbabilityMass Ω} {α : ℝ}
    (hα : nonzeroAtomMassAtLeast P α) :
    α ≤ 1 := by
  by_contra hnot
  have hαgt : 1 < α := lt_of_not_ge hnot
  have hzero : ∀ ω : Ω, P.weight ω = 0 := by
    intro ω
    by_contra hne
    have hαω : α ≤ P.weight ω := hα ω hne
    have hωle : P.weight ω ≤ 1 :=
      weight_le_one_of_finiteProbabilityMass P ω
    linarith
  have hsum_zero : (∑ ω : Ω, P.weight ω) = 0 := by
    simp [hzero]
  have hbad : (0 : ℝ) = 1 := by
    rw [← P.total, hsum_zero]
  norm_num at hbad

theorem one_sub_atomSqDivTwo_nonneg_of_nonzeroAtomMassAtLeast
    {Ω : Type*} [Fintype Ω] {P : FiniteProbabilityMass Ω} {α : ℝ}
    (hα0 : 0 ≤ α) (hα : nonzeroAtomMassAtLeast P α) :
    0 ≤ 1 - α ^ (2 : ℕ) / 2 := by
  have hα1 : α ≤ 1 := nonzeroAtomMassAtLeast_le_one hα
  nlinarith [sq_nonneg α]

/--
A spectral gap `α²/2` for the bipartite chain gives the right conditional-expectation
contraction with factor `1 - α²/2`.
-/
theorem cheegerRightContractionAtAtomBound_of_bipartiteSpectralGap
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ}
    (hgap :
      (bipartiteReversibleKernel P hleft hright).spectralGapAtLeast
        (α ^ (2 : ℕ) / 2)) :
    cheegerRightContractionAtAtomBound P α := by
  have hγ0 : 0 ≤ α ^ (2 : ℕ) / 2 := by
    exact div_nonneg (sq_nonneg α) (by norm_num)
  exact cheegerRightContraction_of_bipartiteSpectralGap
    P hleft hright hγ0 hgap

/--
Mossel's Lemma 2.9 from the operator contraction: if `cheegerRightContractionAtAtomBound P α`
holds and `1 - α²/2 ≥ 0`, the pair has maximal correlation at most `1 - α²/2`.
-/
theorem pairMaximalCorrelationAtMost_of_cheegerRightContractionAtAtomBound
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    {α : ℝ} (hρ : 0 ≤ 1 - α ^ (2 : ℕ) / 2)
    (hcontract : cheegerRightContractionAtAtomBound P α) :
    P.PairMaximalCorrelationAtMost (1 - α ^ (2 : ℕ) / 2) := by
  exact pairMaximalCorrelationAtMost_of_markovSecondMoment_le
    P hleft hρ hcontract

/--
Mossel's Lemma 2.9 from a spectral gap `α²/2` of the bipartite reversible chain.
-/
theorem pairMaximalCorrelationAtMost_of_bipartiteSpectralGap
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hρ : 0 ≤ 1 - α ^ (2 : ℕ) / 2)
    (hgap :
      (bipartiteReversibleKernel P hleft hright).spectralGapAtLeast
        (α ^ (2 : ℕ) / 2)) :
    P.PairMaximalCorrelationAtMost (1 - α ^ (2 : ℕ) / 2) := by
  exact pairMaximalCorrelationAtMost_of_cheegerRightContractionAtAtomBound
    P hleft hρ
    (cheegerRightContractionAtAtomBound_of_bipartiteSpectralGap
      P hleft hright hgap)

/--
Mossel's Lemma 2.9 from the Poincaré/Cheeger inequality on the bipartite reversible chain.
-/
theorem pairMaximalCorrelationAtMost_of_bipartiteCheegerInequality
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hρ : 0 ≤ 1 - α ^ (2 : ℕ) / 2)
    (hcheeger :
      (bipartiteReversibleKernel P hleft hright).cheegerInequalityAt α) :
    P.PairMaximalCorrelationAtMost (1 - α ^ (2 : ℕ) / 2) := by
  exact pairMaximalCorrelationAtMost_of_bipartiteSpectralGap
    P hleft hright hρ hcheeger.spectralGapAtLeast

/--
Mossel's Lemma 2.9 in the finite support-cut form: if every nonzero atom has mass at least `α`
and the bipartite support graph is cut-connected, then the maximal correlation is at most
`1 - α^2/2`.

The proof combines the support-cut conductance lower bound with the finite Cheeger inequality
from `Expanders.Cheeger.Finite`.
-/
theorem pairMaximalCorrelationAtMost_of_atomBound_cutConnected
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : nonzeroAtomMassAtLeast P α)
    (hcut : bipartiteSupportCutConnected P hleft hright) :
    P.PairMaximalCorrelationAtMost (1 - α ^ (2 : ℕ) / 2) := by
  let M := bipartiteReversibleKernel P hleft hright
  have hcond : M.conductanceAtLeast α := by
    unfold M
    exact bipartiteReversibleKernel_conductanceAtLeast_of_cutConnected
      P hleft hright hα0 hα hcut
  have hcheeger : M.cheegerInequalityAt α := by
    exact M.cheegerInequalityAt_of_conductanceAtLeast hα0 hcond
  have hρ : 0 ≤ 1 - α ^ (2 : ℕ) / 2 :=
    one_sub_atomSqDivTwo_nonneg_of_nonzeroAtomMassAtLeast hα0 hα
  exact pairMaximalCorrelationAtMost_of_bipartiteCheegerInequality
    P hleft hright hρ hcheeger

/--
Mossel's Lemma 2.9 with the usual graph-connectedness
hypothesis on the positive bipartite support graph.
-/
theorem pairMaximalCorrelationAtMost_of_atomBound_graphConnected
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : nonzeroAtomMassAtLeast P α)
    (hconnected : bipartiteSupportGraphConnected P) :
    P.PairMaximalCorrelationAtMost (1 - α ^ (2 : ℕ) / 2) := by
  exact pairMaximalCorrelationAtMost_of_atomBound_cutConnected
    P hleft hright hα0 hα
    (bipartiteSupportCutConnected_of_graphConnected
      P hleft hright hconnected)

/--
Mossel's unit-second-moment maximal-correlation bound `maxCorrelationAtMost` with constant
`1 - α²/2`, obtained from the operator contraction `cheegerRightContractionAtAtomBound`.
-/
theorem maxCorrelationAtMost_of_cheegerRightContractionAtAtomBound
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    {α : ℝ} (hρ : 0 ≤ 1 - α ^ (2 : ℕ) / 2)
    (hcontract : cheegerRightContractionAtAtomBound P α) :
    maxCorrelationAtMost P (1 - α ^ (2 : ℕ) / 2) := by
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost hρ
    (pairMaximalCorrelationAtMost_of_cheegerRightContractionAtAtomBound
      P hleft hρ hcontract)

/--
Unit-second-moment version of Mossel's Lemma 2.9,
derived from the finite atom lower bound and support-cut connectedness.
-/
theorem maxCorrelationAtMost_of_atomBound_cutConnected
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : nonzeroAtomMassAtLeast P α)
    (hcut : bipartiteSupportCutConnected P hleft hright) :
    maxCorrelationAtMost P (1 - α ^ (2 : ℕ) / 2) := by
  have hρ : 0 ≤ 1 - α ^ (2 : ℕ) / 2 :=
    one_sub_atomSqDivTwo_nonneg_of_nonzeroAtomMassAtLeast hα0 hα
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost hρ
    (pairMaximalCorrelationAtMost_of_atomBound_cutConnected
      P hleft hright hα0 hα hcut)

/--
Unit-second-moment version of Mossel's Lemma 2.9, with
the usual graph-connectedness hypothesis on the positive bipartite support
graph.
-/
theorem maxCorrelationAtMost_of_atomBound_graphConnected
    [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (hright : ∀ y : Y, (marginalRight P).weight y ≠ 0)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : nonzeroAtomMassAtLeast P α)
    (hconnected : bipartiteSupportGraphConnected P) :
    maxCorrelationAtMost P (1 - α ^ (2 : ℕ) / 2) := by
  exact maxCorrelationAtMost_of_atomBound_cutConnected
    P hleft hright hα0 hα
    (bipartiteSupportCutConnected_of_graphConnected
      P hleft hright hconnected)

end FiniteProbabilityMass

end

end Invariance.Mossel
