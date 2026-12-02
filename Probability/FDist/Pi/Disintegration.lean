import Probability.FDist.Pi.Basic
import Probability.FDist.Disintegration
import Probability.FDist.Prod

/-!
# Disintegration for dependent finite product distributions

These lemmas identify the conditional laws `condFst` (of a private variable given a public
variable) for finite sources and for coordinatewise product sources. The main results say that
for a product source the conditional law given the public vector factors over coordinates
(`pi_condFst_apply_forall`), and that private variables that are independent given the public
data in each coordinate stay conditionally independent globally
(`pi_condFst_private_maps_eq_prod_of_local`). They are the finite algebra behind the
conditional-independence steps of Rao's parallel-repetition argument, where the public data is
assembled coordinate by coordinate.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω C Z : ι → Type*}
variable [∀ i, Fintype (Ω i)] [∀ i, Fintype (C i)] [∀ i, Fintype (Z i)]
variable [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (Z i)]
variable [∀ i, Nonempty (Z i)]

variable {W : Type*}
variable [Fintype W] [DecidableEq W] [Nonempty W]

/-- Conditional fibers commute with deterministic postprocessing of the non-public coordinate on
positive public fibers. -/
theorem condFst_map_right_of_marginal_ne_zero
    {Ω C Z : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
    [DecidableEq C] [Nonempty Z]
    (μ : FDist Ω) (Cvar : Ω → C) (Zvar : Ω → Z) (f : Z → W)
    (c : C) (hc : (μ.map Cvar).p c ≠ 0) :
    (((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c).map f) =
      ((μ.map fun ω => (Cvar ω, f (Zvar ω))).condFst c) := by
  classical
  apply FDist.ext
  intro w
  let jointZ : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  let jointW : FDist (C × W) := μ.map fun ω => (Cvar ω, f (Zvar ω))
  have hfstZ : jointZ.map Prod.fst = μ.map Cvar := by
    unfold jointZ
    rw [FDist.map_map]
  have hfstW : jointW.map Prod.fst = μ.map Cvar := by
    unfold jointW
    rw [FDist.map_map]
  have hZ : (jointZ.map Prod.fst).p c ≠ 0 := by
    rw [hfstZ]
    exact hc
  have hW : (jointW.map Prod.fst).p c ≠ 0 := by
    rw [hfstW]
    exact hc
  rw [FDist.map_apply]
  rw [FDist.condFst_apply_of_marginal_ne_zero jointW c hW w]
  rw [FDist.probNNReal_congr (μ := jointZ.condFst c)
    (F := fun z => f z = w)]
  · unfold FDist.probNNReal
    calc
      (∑ z : Z, if f z = w then (jointZ.condFst c).p z else 0)
          = ∑ z : Z,
              if f z = w then jointZ.p (c, z) / (jointZ.map Prod.fst).p c else 0 := by
            refine Finset.sum_congr rfl ?_
            intro z _hz
            by_cases hzw : f z = w
            · simp [hzw, FDist.condFst_apply_of_marginal_ne_zero jointZ c hZ z]
            · simp [hzw]
      _ = (∑ z : Z, if f z = w then jointZ.p (c, z) else 0) /
            (jointZ.map Prod.fst).p c := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl ?_
            intro z _hz
            by_cases hzw : f z = w <;> simp [hzw]
      _ = jointW.p (c, w) / (jointW.map Prod.fst).p c := by
            rw [hfstZ, hfstW]
            congr 1
            unfold jointZ jointW
            rw [FDist.map_apply]
            unfold FDist.probNNReal
            calc
              (∑ z : Z, if f z = w then (μ.map fun ω => (Cvar ω, Zvar ω)).p (c, z)
                  else 0)
                  = ∑ z : Z,
                      if f z = w then
                        μ.probNNReal (fun ω => (Cvar ω, Zvar ω) = (c, z))
                      else 0 := by
                    refine Finset.sum_congr rfl ?_
                    intro z _hz
                    rw [FDist.map_apply]
              _ = μ.probNNReal (fun ω => (Cvar ω, f (Zvar ω)) = (c, w)) := by
                    unfold FDist.probNNReal
                    calc
                      (∑ z : Z,
                          if f z = w then
                            ∑ a : Ω, if (fun ω => (Cvar ω, Zvar ω) = (c, z)) a then
                              μ.p a
                            else 0
                          else 0)
                          =
                        ∑ z : Z, ∑ a : Ω,
                          if f z = w then
                            (if (fun ω => (Cvar ω, Zvar ω) = (c, z)) a then μ.p a else 0)
                          else 0 := by
                            refine Finset.sum_congr rfl ?_
                            intro z _hz
                            by_cases hzw : f z = w <;> simp [hzw]
                      _ =
                        ∑ a : Ω, ∑ z : Z,
                          if f z = w then
                            (if (fun ω => (Cvar ω, Zvar ω) = (c, z)) a then μ.p a else 0)
                          else 0 := by
                            rw [Finset.sum_comm]
                      _ = ∑ a : Ω, if (fun ω => (Cvar ω, f (Zvar ω)) = (c, w)) a then
                            μ.p a
                          else 0 := by
                            refine Finset.sum_congr rfl ?_
                            intro ω _hω
                            by_cases hcω : Cvar ω = c
                            · by_cases hfw : f (Zvar ω) = w
                              · rw [Finset.sum_eq_single (Zvar ω)]
                                · simp [hcω, hfw]
                                · intro z _hz hz
                                  have hpair : (Cvar ω, Zvar ω) ≠ (c, z) := by
                                    intro hp
                                    exact hz (Prod.ext_iff.mp hp).2.symm
                                  simp [hpair]
                                · intro hmem
                                  simp at hmem
                              · rw [Finset.sum_eq_zero]
                                · simp [hcω, hfw]
                                · intro z _hz
                                  by_cases hzw : f z = w
                                  · by_cases hz : Zvar ω = z
                                    · subst z
                                      simp [hfw]
                                    · simp [hzw, hz]
                                  · simp [hzw]
                            · rw [Finset.sum_eq_zero]
                              · simp [hcω]
                              · intro z _hz
                                simp [hcω]
  · intro z
    rfl

/-- Conditional fibers only depend on the non-public random variable on the selected positive
public fiber. -/
theorem condFst_congr_on_fiber_of_marginal_ne_zero
    {Ω C Z : Type*} [Fintype Ω] [Fintype C] [Fintype Z]
    [DecidableEq C] [DecidableEq Z] [Nonempty Z]
    (μ : FDist Ω) (Cvar : Ω → C) (Zvar Zvar' : Ω → Z)
    (c : C) (hc : (μ.map Cvar).p c ≠ 0)
    (hcongr : ∀ ω, Cvar ω = c → Zvar ω = Zvar' ω) :
    ((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c) =
      ((μ.map fun ω => (Cvar ω, Zvar' ω)).condFst c) := by
  classical
  apply FDist.ext
  intro z
  let joint : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  let joint' : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar' ω)
  have hfst : joint.map Prod.fst = μ.map Cvar := by
    unfold joint
    rw [FDist.map_map]
  have hfst' : joint'.map Prod.fst = μ.map Cvar := by
    unfold joint'
    rw [FDist.map_map]
  have hjoint : (joint.map Prod.fst).p c ≠ 0 := by
    rw [hfst]
    exact hc
  have hjoint' : (joint'.map Prod.fst).p c ≠ 0 := by
    rw [hfst']
    exact hc
  rw [FDist.condFst_apply_of_marginal_ne_zero joint c hjoint z]
  rw [FDist.condFst_apply_of_marginal_ne_zero joint' c hjoint' z]
  rw [hfst, hfst']
  congr 1
  unfold joint joint'
  rw [FDist.map_apply, FDist.map_apply]
  apply FDist.probNNReal_congr
  intro ω
  constructor
  · intro h
    have hcω : Cvar ω = c := (Prod.ext_iff.mp h).1
    exact Prod.ext hcω ((hcongr ω hcω).symm.trans (Prod.ext_iff.mp h).2)
  · intro h
    have hcω : Cvar ω = c := (Prod.ext_iff.mp h).1
    exact Prod.ext hcω ((hcongr ω hcω).trans (Prod.ext_iff.mp h).2)

/-- Conditional fibers are invariant under changing the public variable when the two public
events define the same positive source fiber. -/
theorem condFst_eq_of_public_event_iff
    {Ω C C' Z : Type*} [Fintype Ω] [Fintype C] [Fintype C'] [Fintype Z]
    [DecidableEq C] [DecidableEq C'] [DecidableEq Z] [Nonempty Z]
    (μ : FDist Ω) (Cvar : Ω → C) (Cvar' : Ω → C') (Zvar : Ω → Z)
    (c : C) (c' : C')
    (hc : (μ.map Cvar).p c ≠ 0)
    (hiff : ∀ ω, Cvar ω = c ↔ Cvar' ω = c') :
    ((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c) =
      ((μ.map fun ω => (Cvar' ω, Zvar ω)).condFst c') := by
  classical
  apply FDist.ext
  intro z
  let joint : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  let joint' : FDist (C' × Z) := μ.map fun ω => (Cvar' ω, Zvar ω)
  have hfst : joint.map Prod.fst = μ.map Cvar := by
    unfold joint
    rw [FDist.map_map]
  have hfst' : joint'.map Prod.fst = μ.map Cvar' := by
    unfold joint'
    rw [FDist.map_map]
  have hmarg : (μ.map Cvar).p c = (μ.map Cvar').p c' := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro ω
    exact hiff ω
  have hjoint : (joint.map Prod.fst).p c ≠ 0 := by
    rw [hfst]
    exact hc
  have hjoint' : (joint'.map Prod.fst).p c' ≠ 0 := by
    rw [hfst', ← hmarg]
    exact hc
  rw [FDist.condFst_apply_of_marginal_ne_zero joint c hjoint z]
  rw [FDist.condFst_apply_of_marginal_ne_zero joint' c' hjoint' z]
  have hden : (joint.map Prod.fst).p c = (joint'.map Prod.fst).p c' := by
    rw [hfst, hfst', hmarg]
  have hnum : joint.p (c, z) = joint'.p (c', z) := by
    unfold joint joint'
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro ω
    constructor
    · intro h
      have hcω : Cvar ω = c := (Prod.ext_iff.mp h).1
      exact Prod.ext ((hiff ω).mp hcω) (Prod.ext_iff.mp h).2
    · intro h
      have hcω : Cvar' ω = c' := (Prod.ext_iff.mp h).1
      exact Prod.ext ((hiff ω).mpr hcω) (Prod.ext_iff.mp h).2
  rw [hnum, hden]

/-- If the public fiber has positive mass, conditioning a constant non-public variable gives the
corresponding point mass. -/
theorem condFst_const_right_of_marginal_ne_zero
    {Ω C A : Type*} [Fintype Ω] [Fintype C] [Fintype A]
    [DecidableEq C] [DecidableEq A] [Nonempty A]
    (μ : FDist Ω) (Cvar : Ω → C) (a0 : A)
    (c : C) (hc : (μ.map Cvar).p c ≠ 0) :
    ((μ.map fun ω => (Cvar ω, a0)).condFst c) = FDist.pure a0 := by
  classical
  apply FDist.ext
  intro a
  let joint : FDist (C × A) := μ.map fun ω => (Cvar ω, a0)
  have hfst : joint.map Prod.fst = μ.map Cvar := by
    unfold joint
    rw [FDist.map_map]
  have hjoint : (joint.map Prod.fst).p c ≠ 0 := by
    rw [hfst]
    exact hc
  rw [FDist.condFst_apply_of_marginal_ne_zero joint c hjoint a]
  rw [hfst]
  by_cases ha : a = a0
  · subst a
    rw [FDist.pure_apply_self]
    unfold joint
    rw [FDist.map_apply]
    rw [FDist.probNNReal_congr (μ := μ) (F := fun ω => Cvar ω = c)]
    · rw [← FDist.map_apply]
      rw [div_self hc]
    · intro ω
      constructor
      · intro h
        exact (Prod.ext_iff.mp h).1
      · intro h
        exact Prod.ext h rfl
  · rw [FDist.pure_apply_ne ha]
    unfold joint
    rw [FDist.map_apply]
    have hzero : μ.probNNReal (fun ω => (Cvar ω, a0) = (c, a)) = 0 := by
      unfold FDist.probNNReal
      rw [Finset.sum_eq_zero]
      intro ω _hω
      have hne : (Cvar ω, a0) ≠ (c, a) := by
        intro hp
        exact ha (Prod.ext_iff.mp hp).2.symm
      simp [hne]
    rw [hzero, zero_div]

/-- A positive public fiber whose public data determines the left endpoint has a product
conditional pair law. -/
theorem condFst_pair_eq_prod_of_left_determined
    {Ω C A B : Type*} [Fintype Ω] [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (μ : FDist Ω) (Cvar : Ω → C) (Avar : Ω → A) (Bvar : Ω → B)
    (c : C) (hc : (μ.map Cvar).p c ≠ 0)
    (a0 : A) (hdet : ∀ ω, Cvar ω = c → Avar ω = a0) :
    ((μ.map fun ω => (Cvar ω, (Avar ω, Bvar ω))).condFst c) =
      (((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
        ((μ.map fun ω => (Cvar ω, Bvar ω)).condFst c).map fun b => (a, b)) := by
  classical
  have hjoint := FDist.condFst_congr_on_fiber_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) (Zvar := fun ω => (Avar ω, Bvar ω))
    (Zvar' := fun ω => (a0, Bvar ω)) c hc (by
      intro ω hω
      exact Prod.ext (hdet ω hω) rfl)
  have hA := FDist.condFst_congr_on_fiber_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) (Zvar := Avar)
    (Zvar' := fun _ => a0) c hc hdet
  have hAconst := FDist.condFst_const_right_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) a0 c hc
  have hpair := FDist.condFst_map_right_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) (Zvar := Bvar) (f := fun b => (a0, b)) c hc
  rw [hjoint, hA, hAconst]
  rw [FDist.pure_bind]
  exact hpair.symm

/-- A positive public fiber whose public data determines the right endpoint has a product
conditional pair law. -/
theorem condFst_pair_eq_prod_of_right_determined
    {Ω C A B : Type*} [Fintype Ω] [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (μ : FDist Ω) (Cvar : Ω → C) (Avar : Ω → A) (Bvar : Ω → B)
    (c : C) (hc : (μ.map Cvar).p c ≠ 0)
    (b0 : B) (hdet : ∀ ω, Cvar ω = c → Bvar ω = b0) :
    ((μ.map fun ω => (Cvar ω, (Avar ω, Bvar ω))).condFst c) =
      (((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
        ((μ.map fun ω => (Cvar ω, Bvar ω)).condFst c).map fun b => (a, b)) := by
  classical
  have hjoint := FDist.condFst_congr_on_fiber_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) (Zvar := fun ω => (Avar ω, Bvar ω))
    (Zvar' := fun ω => (Avar ω, b0)) c hc (by
      intro ω hω
      exact Prod.ext rfl (hdet ω hω))
  have hB := FDist.condFst_congr_on_fiber_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) (Zvar := Bvar)
    (Zvar' := fun _ => b0) c hc hdet
  have hBconst := FDist.condFst_const_right_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) b0 c hc
  have hpair := FDist.condFst_map_right_of_marginal_ne_zero
    (μ := μ) (Cvar := Cvar) (Zvar := Avar) (f := fun a => (a, b0)) c hc
  rw [hjoint, hB, hBconst]
  change ((μ.map fun ω => (Cvar ω, (fun a => (a, b0)) (Avar ω))).condFst c) =
    (((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
      (FDist.pure b0).map fun b => (a, b))
  rw [← hpair]
  change (((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).map (fun a => (a, b0))) =
    (((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).prod (FDist.pure b0))
  rw [FDist.prod_pure_right]

/-- Conditional point masses for a coordinatewise product distribution factor into the product of
one-coordinate conditional point masses. -/
theorem pi_condFst_apply_forall
    (κ : ∀ i, FDist (Ω i))
    (Cvar : ∀ i, Ω i → C i) (Zvar : ∀ i, Ω i → Z i)
    (c : ∀ i, C i)
    (hc : ((pi κ).map (fun ω i => Cvar i (ω i))).p c ≠ 0)
    (z : ∀ i, Z i) :
    (((pi κ).map fun ω => (fun i => Cvar i (ω i), fun i => Zvar i (ω i))).condFst c).p z =
      ∏ i, ((((κ i).map fun ω => (Cvar i ω, Zvar i ω)).condFst (c i)).p (z i)) := by
  classical
  let joint : FDist (((i : ι) → C i) × ((i : ι) → Z i)) :=
    (pi κ).map fun ω => (fun i => Cvar i (ω i), fun i => Zvar i (ω i))
  let pub : FDist ((i : ι) → C i) := (pi κ).map (fun ω i => Cvar i (ω i))
  have hfst : joint.map Prod.fst = pub := by
    unfold joint pub
    rw [FDist.map_map]
  have hjoint : (joint.map Prod.fst).p c ≠ 0 := by
    rw [hfst]
    exact hc
  rw [FDist.condFst_apply_of_marginal_ne_zero joint c hjoint z]
  have hjoint_p : joint.p (c, z) =
      ∏ i, ((κ i).map fun ω => (Cvar i ω, Zvar i ω)).p (c i, z i) := by
    unfold joint
    rw [FDist.map_apply]
    rw [FDist.probNNReal_congr (μ := pi κ) (F := fun ω : (i : ι) → Ω i =>
      ∀ i, (Cvar i (ω i), Zvar i (ω i)) = (c i, z i))]
    · rw [FDist.pi_probNNReal_forall (κ := κ)
          (E := fun i ω => (Cvar i ω, Zvar i ω) = (c i, z i))]
      refine Finset.prod_congr rfl ?_
      intro i _hi
      rw [FDist.map_apply]
    · intro ω
      constructor
      · intro h i
        exact Prod.ext (congrFun (Prod.ext_iff.mp h).1 i)
          (congrFun (Prod.ext_iff.mp h).2 i)
      · intro h
        apply Prod.ext <;> funext i
        · exact (Prod.ext_iff.mp (h i)).1
        · exact (Prod.ext_iff.mp (h i)).2
  have hpub_p : pub.p c = ∏ i, ((κ i).map (Cvar i)).p (c i) := by
    unfold pub
    rw [FDist.map_apply]
    rw [FDist.probNNReal_congr (μ := pi κ) (F := fun ω : (i : ι) → Ω i =>
      ∀ i, Cvar i (ω i) = c i)]
    · rw [FDist.pi_probNNReal_forall (κ := κ)
          (E := fun i ω => Cvar i ω = c i)]
      refine Finset.prod_congr rfl ?_
      intro i _hi
      rw [FDist.map_apply]
    · intro ω
      constructor
      · intro h i
        exact congrFun h i
      · intro h
        funext i
        exact h i
  rw [hjoint_p]
  rw [hfst]
  rw [hpub_p]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  have hci : ((κ i).map (Cvar i)).p (c i) ≠ 0 := by
    intro hzero
    have hprod_zero : (∏ j, ((κ j).map (Cvar j)).p (c j)) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    exact hc (by
      rw [hpub_p]
      exact hprod_zero)
  have hlocal_marg :
      (((κ i).map fun ω => (Cvar i ω, Zvar i ω)).map Prod.fst).p (c i) ≠ 0 := by
    rw [FDist.map_map]
    exact hci
  rw [FDist.condFst_apply_of_marginal_ne_zero _ (c i) hlocal_marg (z i)]
  rw [FDist.map_map]

omit [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] [∀ i, Nonempty (Z i)] in
/-- Point mass formula for a coordinatewise public variable under a finite product source. -/
theorem pi_map_public_apply
    (κ : ∀ i, FDist (Ω i))
    (Cvar : ∀ i, Ω i → C i)
    (c : ∀ i, C i) :
    ((pi κ).map (fun ω i => Cvar i (ω i))).p c =
      ∏ i, ((κ i).map (Cvar i)).p (c i) := by
  classical
  rw [FDist.map_apply]
  rw [FDist.probNNReal_congr (μ := pi κ)
    (F := fun ω : (i : ι) → Ω i => ∀ i, Cvar i (ω i) = c i)]
  · rw [FDist.pi_probNNReal_forall (κ := κ)
      (E := fun i ω => Cvar i ω = c i)]
    refine Finset.prod_congr rfl ?_
    intro i _hi
    rw [FDist.map_apply]
  · intro ω
    constructor
    · intro h i
      exact congrFun h i
    · intro h
      funext i
      exact h i

omit [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] [∀ i, Nonempty (Z i)] in
/-- A positive coordinatewise public fiber has positive one-coordinate public fibers. -/
theorem pi_map_public_coord_ne_zero_of_ne_zero
    (κ : ∀ i, FDist (Ω i))
    (Cvar : ∀ i, Ω i → C i)
    (c : ∀ i, C i)
    (hc : ((pi κ).map (fun ω i => Cvar i (ω i))).p c ≠ 0)
    (i : ι) :
    ((κ i).map (Cvar i)).p (c i) ≠ 0 := by
  intro hzero
  apply hc
  rw [FDist.pi_map_public_apply (κ := κ) (Cvar := Cvar) c]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

variable {A B : ι → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- Pair-valued version of `pi_condFst_apply_forall`, with the output represented as a pair of
coordinate vectors. -/
theorem pi_condFst_pair_apply_forall
    (κ : ∀ i, FDist (Ω i))
    (Cvar : ∀ i, Ω i → C i) (Avar : ∀ i, Ω i → A i) (Bvar : ∀ i, Ω i → B i)
    (c : ∀ i, C i)
    (hc : ((pi κ).map (fun ω i => Cvar i (ω i))).p c ≠ 0)
    (a : ∀ i, A i) (b : ∀ i, B i) :
    (((pi κ).map fun ω =>
      (fun i => Cvar i (ω i), (fun i => Avar i (ω i), fun i => Bvar i (ω i)))).condFst c).p
        (a, b) =
      ∏ i, ((((κ i).map fun ω => (Cvar i ω, (Avar i ω, Bvar i ω))).condFst (c i)).p
        (a i, b i)) := by
  classical
  let joint : FDist (((i : ι) → C i) × (((i : ι) → A i) × ((i : ι) → B i))) :=
    (pi κ).map fun ω =>
      (fun i => Cvar i (ω i), (fun i => Avar i (ω i), fun i => Bvar i (ω i)))
  let pub : FDist ((i : ι) → C i) := (pi κ).map (fun ω i => Cvar i (ω i))
  have hfst : joint.map Prod.fst = pub := by
    unfold joint pub
    rw [FDist.map_map]
  have hjoint : (joint.map Prod.fst).p c ≠ 0 := by
    rw [hfst]
    exact hc
  rw [FDist.condFst_apply_of_marginal_ne_zero joint c hjoint (a, b)]
  have hjoint_p : joint.p (c, (a, b)) =
      ∏ i, ((κ i).map fun ω => (Cvar i ω, (Avar i ω, Bvar i ω))).p
        (c i, (a i, b i)) := by
    unfold joint
    rw [FDist.map_apply]
    rw [FDist.probNNReal_congr (μ := pi κ) (F := fun ω : (i : ι) → Ω i =>
      ∀ i, (Cvar i (ω i), (Avar i (ω i), Bvar i (ω i))) = (c i, (a i, b i)))]
    · rw [FDist.pi_probNNReal_forall (κ := κ)
          (E := fun i ω => (Cvar i ω, (Avar i ω, Bvar i ω)) = (c i, (a i, b i)))]
      refine Finset.prod_congr rfl ?_
      intro i _hi
      rw [FDist.map_apply]
    · intro ω
      constructor
      · intro h i
        exact Prod.ext (congrFun (Prod.ext_iff.mp h).1 i)
          (Prod.ext (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1 i)
            (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2 i))
      · intro h
        apply Prod.ext
        · funext i
          exact (Prod.ext_iff.mp (h i)).1
        · apply Prod.ext <;> funext i
          · exact (Prod.ext_iff.mp (Prod.ext_iff.mp (h i)).2).1
          · exact (Prod.ext_iff.mp (Prod.ext_iff.mp (h i)).2).2
  have hpub_p : pub.p c = ∏ i, ((κ i).map (Cvar i)).p (c i) := by
    unfold pub
    rw [FDist.map_apply]
    rw [FDist.probNNReal_congr (μ := pi κ) (F := fun ω : (i : ι) → Ω i =>
      ∀ i, Cvar i (ω i) = c i)]
    · rw [FDist.pi_probNNReal_forall (κ := κ) (E := fun i ω => Cvar i ω = c i)]
      refine Finset.prod_congr rfl ?_
      intro i _hi
      rw [FDist.map_apply]
    · intro ω
      constructor
      · intro h i
        exact congrFun h i
      · intro h
        funext i
        exact h i
  rw [hjoint_p]
  rw [hfst]
  rw [hpub_p]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  have hci : ((κ i).map (Cvar i)).p (c i) ≠ 0 := by
    intro hzero
    have hprod_zero : (∏ j, ((κ j).map (Cvar j)).p (c j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    exact hc (by rw [hpub_p, hprod_zero])
  have hlocal_marg :
      (((κ i).map fun ω => (Cvar i ω, (Avar i ω, Bvar i ω))).map Prod.fst).p
          (c i) ≠ 0 := by
    rw [FDist.map_map]
    exact hci
  rw [FDist.condFst_apply_of_marginal_ne_zero _ (c i) hlocal_marg (a i, b i)]
  rw [FDist.map_map]

/-- A coordinatewise product conditional law has a product `A/B` fiber whenever each positive
one-coordinate public fiber has a product `A/B` law. -/
theorem pi_condFst_pair_eq_prod_of_local
    (κ : ∀ i, FDist (Ω i))
    (Cvar : ∀ i, Ω i → C i) (Avar : ∀ i, Ω i → A i) (Bvar : ∀ i, Ω i → B i)
    (hlocal : ∀ i (c : C i), ((κ i).map (Cvar i)).p c ≠ 0 →
      (((κ i).map fun ω => (Cvar i ω, (Avar i ω, Bvar i ω))).condFst c) =
        ((((κ i).map fun ω => (Cvar i ω, Avar i ω)).condFst c).bind fun a =>
          (((κ i).map fun ω => (Cvar i ω, Bvar i ω)).condFst c).map fun b => (a, b)))
    (c : ∀ i, C i)
    (hc : ((pi κ).map (fun ω i => Cvar i (ω i))).p c ≠ 0) :
    (((pi κ).map fun ω =>
      (fun i => Cvar i (ω i), (fun i => Avar i (ω i), fun i => Bvar i (ω i)))).condFst c) =
      ((((pi κ).map fun ω => (fun i => Cvar i (ω i), fun i => Avar i (ω i))).condFst c).bind
        fun a =>
          (((pi κ).map fun ω => (fun i => Cvar i (ω i), fun i => Bvar i (ω i))).condFst c).map
            fun b => (a, b)) := by
  classical
  let PA : FDist ((i : ι) → A i) :=
    ((pi κ).map fun ω => (fun i => Cvar i (ω i), fun i => Avar i (ω i))).condFst c
  let PB : FDist ((i : ι) → B i) :=
    ((pi κ).map fun ω => (fun i => Cvar i (ω i), fun i => Bvar i (ω i))).condFst c
  apply FDist.ext
  intro z
  rw [FDist.pi_condFst_pair_apply_forall (κ := κ) (Cvar := Cvar)
    (Avar := Avar) (Bvar := Bvar) c hc z.1 z.2]
  change (∏ i,
      ((((κ i).map fun ω => (Cvar i ω, (Avar i ω, Bvar i ω))).condFst (c i)).p
        (z.1 i, z.2 i))) =
    (PA.bind fun a => PB.map fun b => (a, b)).p z
  change (∏ i,
      ((((κ i).map fun ω => (Cvar i ω, (Avar i ω, Bvar i ω))).condFst (c i)).p
        (z.1 i, z.2 i))) =
    (PA.prod PB).p z
  rw [FDist.prod_apply]
  have hA : PA.p z.1 =
      ∏ i, ((((κ i).map fun ω => (Cvar i ω, Avar i ω)).condFst (c i)).p (z.1 i)) := by
    dsimp [PA]
    rw [FDist.pi_condFst_apply_forall (κ := κ) (Cvar := Cvar) (Zvar := Avar) c hc z.1]
  have hB : PB.p z.2 =
      ∏ i, ((((κ i).map fun ω => (Cvar i ω, Bvar i ω)).condFst (c i)).p (z.2 i)) := by
    dsimp [PB]
    rw [FDist.pi_condFst_apply_forall (κ := κ) (Cvar := Cvar) (Zvar := Bvar) c hc z.2]
  rw [hA, hB]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  have hpub : ((pi κ).map (fun ω i => Cvar i (ω i))).p c =
      ∏ j, ((κ j).map (Cvar j)).p (c j) := by
    rw [FDist.map_apply]
    rw [FDist.probNNReal_congr (μ := pi κ)
      (F := fun ω : (j : ι) → Ω j => ∀ j, Cvar j (ω j) = c j)]
    · rw [FDist.pi_probNNReal_forall (κ := κ) (E := fun j ω => Cvar j ω = c j)]
      refine Finset.prod_congr rfl ?_
      intro j _hj
      rw [FDist.map_apply]
    · intro ω
      constructor
      · intro h j
        exact congrFun h j
      · intro h
        funext j
        exact h j
  have hci : ((κ i).map (Cvar i)).p (c i) ≠ 0 := by
    intro hzero
    have hprod_zero : (∏ j, ((κ j).map (Cvar j)).p (c j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    exact hc (by rw [hpub, hprod_zero])
  rw [hlocal i (c i) hci]
  change (((((κ i).map fun ω => (Cvar i ω, Avar i ω)).condFst (c i)).prod
      (((κ i).map fun ω => (Cvar i ω, Bvar i ω)).condFst (c i))).p
        (z.1 i, z.2 i)) = _
  rw [FDist.prod_apply]

variable {U V : ι → Type*}
variable {Ares Bres : Type*}
variable [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
variable [Fintype Ares] [Fintype Bres]
variable [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)]
variable [DecidableEq Ares] [DecidableEq Bres]
variable [∀ i, Nonempty (U i)] [∀ i, Nonempty (V i)]
variable [Nonempty Ares] [Nonempty Bres]

/-- If a coordinatewise product source has independent private `U` and `V` residuals in every
positive coordinate public fiber, then any deterministic functions of the global `U`-vector and
global `V`-vector are conditionally independent given the global public vector. -/
theorem pi_condFst_private_maps_eq_prod_of_local
    (κ : ∀ i, FDist (Ω i))
    (Cvar : ∀ i, Ω i → C i) (Uvar : ∀ i, Ω i → U i) (Vvar : ∀ i, Ω i → V i)
    (Amap : ((i : ι) → U i) → Ares) (Bmap : ((i : ι) → V i) → Bres)
    (hlocal : ∀ i (c : C i), ((κ i).map (Cvar i)).p c ≠ 0 →
      (((κ i).map fun ω => (Cvar i ω, (Uvar i ω, Vvar i ω))).condFst c) =
        ((((κ i).map fun ω => (Cvar i ω, Uvar i ω)).condFst c).bind fun u =>
          (((κ i).map fun ω => (Cvar i ω, Vvar i ω)).condFst c).map fun v => (u, v)))
    (c : ∀ i, C i)
    (hc : ((pi κ).map (fun ω i => Cvar i (ω i))).p c ≠ 0) :
    (((pi κ).map fun ω =>
      (fun i => Cvar i (ω i),
        (Amap (fun i => Uvar i (ω i)), Bmap (fun i => Vvar i (ω i))))).condFst c) =
      ((((pi κ).map fun ω =>
        (fun i => Cvar i (ω i), Amap (fun i => Uvar i (ω i)))).condFst c).bind fun a =>
          (((pi κ).map fun ω =>
            (fun i => Cvar i (ω i), Bmap (fun i => Vvar i (ω i)))).condFst c).map fun b =>
              (a, b)) := by
  classical
  let Cvec : ((i : ι) → Ω i) → ((i : ι) → C i) := fun ω i => Cvar i (ω i)
  let Uvec : ((i : ι) → Ω i) → ((i : ι) → U i) := fun ω i => Uvar i (ω i)
  let Vvec : ((i : ι) → Ω i) → ((i : ι) → V i) := fun ω i => Vvar i (ω i)
  let uvCond : FDist (((i : ι) → U i) × ((i : ι) → V i)) :=
    ((pi κ).map fun ω => (Cvec ω, (Uvec ω, Vvec ω))).condFst c
  let PU : FDist ((i : ι) → U i) := ((pi κ).map fun ω => (Cvec ω, Uvec ω)).condFst c
  let PV : FDist ((i : ι) → V i) := ((pi κ).map fun ω => (Cvec ω, Vvec ω)).condFst c
  have huv : uvCond = PU.prod PV := by
    dsimp [uvCond, PU, PV, Cvec, Uvec, Vvec]
    exact FDist.pi_condFst_pair_eq_prod_of_local (κ := κ) (Cvar := Cvar)
      (Avar := Uvar) (Bvar := Vvar) hlocal c hc
  rw [← FDist.condFst_map_right_of_marginal_ne_zero (μ := pi κ) (Cvar := Cvec)
    (Zvar := fun ω => (Uvec ω, Vvec ω))
    (f := fun uv => (Amap uv.1, Bmap uv.2)) c]
  rw [← FDist.condFst_map_right_of_marginal_ne_zero (μ := pi κ) (Cvar := Cvec)
    (Zvar := Uvec) (f := Amap) c]
  rw [← FDist.condFst_map_right_of_marginal_ne_zero (μ := pi κ) (Cvar := Cvec)
    (Zvar := Vvec) (f := Bmap) c]
  change (uvCond.map fun uv => (Amap uv.1, Bmap uv.2)) =
    (PU.map Amap).bind fun a => (PV.map Bmap).map fun b => (a, b)
  rw [huv]
  change ((PU.prod PV).map fun uv => (Amap uv.1, Bmap uv.2)) =
    (PU.map Amap).prod (PV.map Bmap)
  rw [FDist.prod_map_pair]
  all_goals
    dsimp [Cvec]
    exact hc

end FDist

end

end Probability
