import Probability.FDist.Pi.Basic
import Probability.FDist.Pi.Update
import Probability.FDist.Prod
import Probability.FDist.Iid
import Probability.FDist.Uniform
import Probability.FDist.Equiv
import Probability.FDist.BindAssoc

/-!
# Coordinatewise algebra of the finite product distribution

A coordinatewise `map`, `bind`, `prod` or reindexing of a product distribution `FDist.pi` is the
product of the coordinatewise operations. These lemmas turn an argument of the form "the
`m`-fold i.i.d. law factorizes, so the win event decomposes coordinatewise" into rewriting. The
module `Hardness.FourToOne.Outer.Product` uses them for the product decompositions of Remark 4.17
of Fei, Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness* (ECCC
TR26-179).

The main statements are

* `FDist.pi_map_pi`: a coordinatewise pushforward of a product is the product of pushforwards;
* `FDist.pi_bind_pi`: a coordinatewise kernel applied to a product is the product of the
  composed kernels;
* `FDist.pi_prod_pi`: the product of two product distributions, reindexed;
* `FDist.pi_swap`: exchanging the two indices of an iterated product;
* `FDist.pi_sum`, `FDist.iid_add`: splitting the index set into two pieces;
* `FDist.pi_uniform`, `FDist.pi_unique`, `FDist.uniform_map_equiv`.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Point masses -/

theorem probNNReal_eq_self {α : Type*} [Fintype α] [DecidableEq α] (μ : FDist α) (a : α) :
    μ.probNNReal (fun x => x = a) = μ.p a := by
  classical
  unfold probNNReal
  rw [Finset.sum_ite_eq' Finset.univ a μ.p]
  simp

/-- Undo a pushforward along a map with a left inverse. -/
theorem map_eq_of_map_left_inv {α β : Type*} [Fintype α] [Fintype β]
    (μ : FDist α) (ν : FDist β) (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) (h : μ.map f = ν) : μ = ν.map g := by
  classical
  rw [← h, FDist.map_map, funext hgf]
  exact (FDist.map_id μ).symm

/-! ## Uniform distributions -/

theorem uniform_map_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (FDist.uniform α).map e = FDist.uniform β := by
  classical
  refine FDist.ext ?_
  intro b
  rw [map_equiv_apply, uniform_apply, uniform_apply, Fintype.card_congr e]

/-- The product of uniform distributions is the uniform distribution on the product. -/
theorem pi_uniform {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    FDist.pi (fun i => FDist.uniform (α i)) = FDist.uniform ((i : ι) → α i) := by
  classical
  refine FDist.ext ?_
  intro f
  rw [pi_apply, uniform_apply]
  have hcard : Fintype.card ((i : ι) → α i) = ∏ i, Fintype.card (α i) := Fintype.card_pi
  rw [hcard]
  rw [Finset.prod_congr rfl (fun i _ => uniform_apply (α i) (f i))]
  push_cast
  rw [← Finset.prod_inv_distrib]

/-! ## Coordinatewise maps -/

/-- A coordinatewise pushforward of a product distribution is the product of the pushforwards. -/
theorem pi_map_pi {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (κ : ∀ i, FDist (α i)) (g : ∀ i, α i → β i) :
    (FDist.pi κ).map (fun f i => g i (f i)) = FDist.pi (fun i => (κ i).map (g i)) := by
  classical
  refine FDist.ext ?_
  intro y
  rw [map_apply, pi_apply]
  have hcongr : (FDist.pi κ).probNNReal (fun f => (fun i => g i (f i)) = y)
      = (FDist.pi κ).probNNReal (fun f => ∀ i, g i (f i) = y i) :=
    FDist.probNNReal_congr _ (fun f => funext_iff)
  rw [hcongr, pi_probNNReal_forall κ (fun i a => g i a = y i)]
  exact Finset.prod_congr rfl (fun i _ => (map_apply (κ i) (g i) (y i)).symm)

/-- The i.i.d. law of a pushforward is the coordinatewise pushforward of the i.i.d. law. -/
theorem iid_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FDist α) (f : α → β) (n : ℕ) :
    FDist.iid (μ.map f) n = (FDist.iid μ n).map (fun g i => f (g i)) := by
  classical
  rw [iid_eq_pi, iid_eq_pi, pi_map_pi (fun _ : Fin n => μ) (fun _ : Fin n => f)]

/-! ## Coordinatewise kernels -/

/-- A coordinatewise kernel applied to a product distribution gives the product of the composed
kernels: the joint law of `(X_i, Y_i)_i`, with `X` drawn from a product and each `Y_i` drawn from
a kernel depending only on `X_i`, is again a product. -/
theorem pi_bind_pi {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (κ : ∀ i, FDist (α i)) (ν : ∀ i, α i → FDist (β i)) :
    (FDist.pi κ).bind (fun f => FDist.pi (fun i => ν i (f i)))
      = FDist.pi (fun i => (κ i).bind (ν i)) := by
  classical
  refine FDist.ext ?_
  intro y
  rw [bind_apply, pi_apply]
  have hterm : ∀ f : (i : ι) → α i,
      (FDist.pi κ).p f * (FDist.pi (fun i => ν i (f i))).p y
        = ∏ i, ((κ i).p (f i) * (ν i (f i)).p (y i)) := by
    intro f
    rw [pi_apply, pi_apply, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun f _ => hterm f)]
  rw [Finset.prod_congr rfl (fun i _ => (bind_apply (κ i) (ν i) (y i)))]
  rw [Fintype.prod_sum (fun i (a : α i) => (κ i).p a * (ν i a).p (y i))]

/-! ## Products of products -/

/-- The coordinatewise product of two product distributions. -/
theorem pi_prod_pi {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]
    (κ : ∀ i, FDist (α i)) (ν : ∀ i, FDist (β i)) :
    FDist.pi (fun i => (κ i).prod (ν i))
      = ((FDist.pi κ).prod (FDist.pi ν)).map (fun z i => (z.1 i, z.2 i)) := by
  classical
  refine FDist.ext ?_
  intro w
  rw [pi_apply, map_apply]
  have hev : ((FDist.pi κ).prod (FDist.pi ν)).probNNReal (fun z => (fun i => (z.1 i, z.2 i)) = w)
      = ((FDist.pi κ).prod (FDist.pi ν)).probNNReal
          (fun z => z.1 = (fun i => (w i).1) ∧ z.2 = (fun i => (w i).2)) := by
    refine FDist.probNNReal_congr _ (fun z => ?_)
    constructor
    · intro h
      exact ⟨funext fun i => congrArg Prod.fst (congrFun h i),
        funext fun i => congrArg Prod.snd (congrFun h i)⟩
    · rintro ⟨h1, h2⟩
      funext i
      rw [show z.1 i = (w i).1 from congrFun h1 i, show z.2 i = (w i).2 from congrFun h2 i]
  rw [hev, probNNReal_prod_event (FDist.pi κ) (FDist.pi ν)
      (fun x => x = fun i => (w i).1) (fun x => x = fun i => (w i).2),
    probNNReal_eq_self, probNNReal_eq_self, pi_apply, pi_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => prod_apply (κ i) (ν i) (w i))

/-! ## Exchanging two product indices -/

/-- Exchanging the two indices of an iterated product distribution. -/
theorem pi_swap {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {α : Type*} [Fintype α] [DecidableEq α] (κ : ι → ι' → FDist α) :
    (FDist.pi (fun i : ι => FDist.pi (fun j : ι' => κ i j))).map (fun f j i => f i j)
      = FDist.pi (fun j : ι' => FDist.pi (fun i : ι => κ i j)) := by
  classical
  refine FDist.ext ?_
  intro g
  rw [map_apply, pi_apply]
  have hcongr :
      (FDist.pi (fun i : ι => FDist.pi (fun j : ι' => κ i j))).probNNReal
          (fun f => (fun j i => f i j) = g)
        = (FDist.pi (fun i : ι => FDist.pi (fun j : ι' => κ i j))).probNNReal
          (fun f => ∀ i, f i = fun j => g j i) := by
    refine FDist.probNNReal_congr _ (fun f => ?_)
    constructor
    · intro h i
      funext j
      exact congrFun (congrFun h j) i
    · intro h
      funext j i
      exact congrFun (h i) j
  rw [hcongr,
    pi_probNNReal_forall (fun i : ι => FDist.pi (fun j : ι' => κ i j))
      (fun i a => a = fun j => g j i)]
  have hstep : ∀ i : ι,
      (FDist.pi (fun j : ι' => κ i j)).probNNReal (fun a => a = fun j => g j i)
        = ∏ j : ι', (κ i j).p (g j i) := by
    intro i
    rw [probNNReal_eq_self, pi_apply]
  rw [Finset.prod_congr rfl (fun i _ => hstep i)]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun j _ => (pi_apply (fun i : ι => κ i j) (fun i => g j i)).symm)

/-! ## Conditioning a product on its second coordinate -/

theorem probNNReal_prod_snd_decomp {α β : Type*} [Fintype α] [Fintype β]
    (μ : FDist α) (ν : FDist β) (E : α × β → Prop) [DecidablePred E] :
    (μ.prod ν).probNNReal E = ∑ b : β, ν.p b * μ.probNNReal (fun a => E (a, b)) := by
  classical
  unfold probNNReal
  calc
    (∑ z : α × β, if E z then (μ.prod ν).p z else 0)
        = ∑ a : α, ∑ b : β, if E (a, b) then μ.p a * ν.p b else 0 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
            by_cases h : E (a, b) <;> simp [h, prod_apply]))
    _ = ∑ b : β, ∑ a : α, if E (a, b) then μ.p a * ν.p b else 0 := Finset.sum_comm
    _ = ∑ b : β, ν.p b * ∑ a : α, if E (a, b) then μ.p a else 0 := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => by by_cases h : E (a, b) <;> simp [h, mul_comm])

theorem prob_prod_snd_decomp {α β : Type*} [Fintype α] [Fintype β]
    (μ : FDist α) (ν : FDist β) (E : α × β → Prop) [DecidablePred E] :
    (μ.prod ν).prob E = ∑ b : β, (ν.p b : ℝ) * μ.prob (fun a => E (a, b)) := by
  classical
  rw [prob, probNNReal_prod_snd_decomp, NNReal.coe_sum]
  exact Finset.sum_congr rfl (fun b _ => by rw [NNReal.coe_mul, prob])

/-! ## Splitting a product index into two pieces -/

/-- A product over a disjoint union of index types is the product of the two partial products. -/
theorem pi_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {γ : Type*} [Fintype γ] [DecidableEq γ] (κ : α ⊕ β → FDist γ) :
    FDist.pi κ
      = ((FDist.pi (fun a => κ (Sum.inl a))).prod (FDist.pi (fun b => κ (Sum.inr b)))).map
          (fun z => Sum.elim z.1 z.2) := by
  classical
  refine FDist.ext ?_
  intro f
  rw [pi_apply, map_apply]
  have hev : ((FDist.pi (fun a => κ (Sum.inl a))).prod
        (FDist.pi (fun b => κ (Sum.inr b)))).probNNReal (fun z => Sum.elim z.1 z.2 = f)
      = ((FDist.pi (fun a => κ (Sum.inl a))).prod
        (FDist.pi (fun b => κ (Sum.inr b)))).probNNReal
          (fun z => z.1 = (fun a => f (Sum.inl a)) ∧ z.2 = (fun b => f (Sum.inr b))) := by
    refine FDist.probNNReal_congr _ (fun z => ?_)
    constructor
    · intro h
      exact ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩
    · rintro ⟨h1, h2⟩
      funext i
      cases i with
      | inl a => exact congrFun h1 a
      | inr b => exact congrFun h2 b
  rw [hev, probNNReal_prod_event _ _ (fun x => x = fun a => f (Sum.inl a))
      (fun x => x = fun b => f (Sum.inr b)),
    probNNReal_eq_self, probNNReal_eq_self, pi_apply, pi_apply]
  exact Fintype.prod_sum_type (fun i => (κ i).p (f i))

/-- Splitting the `m + l`-fold i.i.d. law into its first `m` and last `l` coordinates. -/
theorem iid_add {γ : Type*} [Fintype γ] [DecidableEq γ] (μ : FDist γ) (m l : ℕ) :
    FDist.iid μ (m + l)
      = ((FDist.iid μ m).prod (FDist.iid μ l)).map
          (fun z j => Sum.elim z.1 z.2 (finSumFinEquiv.symm j)) := by
  classical
  have hre := FDist.pi_reindex_equiv (ι := Fin m ⊕ Fin l)
    (finSumFinEquiv (m := m) (n := l)) (fun _ : Fin m ⊕ Fin l => μ)
  calc FDist.iid μ (m + l)
      = FDist.pi (fun _ : Fin (m + l) => μ) := iid_eq_pi μ (m + l)
    _ = (FDist.pi (fun _ : Fin m ⊕ Fin l => μ)).map
          (fun xs j => xs (finSumFinEquiv.symm j)) := hre.symm
    _ = (((FDist.pi (fun _ : Fin m => μ)).prod (FDist.pi (fun _ : Fin l => μ))).map
          (fun z => Sum.elim z.1 z.2)).map (fun xs j => xs (finSumFinEquiv.symm j)) := by
          rw [pi_sum (fun _ : Fin m ⊕ Fin l => μ)]
    _ = ((FDist.pi (fun _ : Fin m => μ)).prod (FDist.pi (fun _ : Fin l => μ))).map
          (fun z j => Sum.elim z.1 z.2 (finSumFinEquiv.symm j)) := FDist.map_map _ _ _
    _ = ((FDist.iid μ m).prod (FDist.iid μ l)).map
          (fun z j => Sum.elim z.1 z.2 (finSumFinEquiv.symm j)) := by
          rw [iid_eq_pi, iid_eq_pi]

/-! ## Products over a singleton index -/

/-- A product of copies of one distribution over a one-element index type. -/
theorem pi_const_unique {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [Unique ι']
    {α : Type*} [Fintype α] [DecidableEq α] (μ : FDist α) :
    FDist.pi (fun _ : ι' => μ) = μ.map (fun a _ => a) := by
  classical
  refine FDist.ext ?_
  intro f
  rw [pi_apply, map_apply, Fintype.prod_unique]
  have hev : μ.probNNReal (fun a => (fun _ : ι' => a) = f)
      = μ.probNNReal (fun a => a = f default) := by
    refine FDist.probNNReal_congr _ (fun a => ?_)
    constructor
    · intro h
      exact congrFun h default
    · intro h
      funext i
      rw [Subsingleton.elim i default]
      exact h
  rw [hev, probNNReal_eq_self]

/-- The one-fold i.i.d. law is the original law, repackaged as a one-coordinate vector. -/
theorem iid_one {α : Type*} [Fintype α] [DecidableEq α] (μ : FDist α) :
    FDist.iid μ 1 = μ.map (fun a _ => a) := by
  rw [iid_eq_pi]
  exact pi_const_unique μ

/-- A product over a one-element index type is the pushforward of the single factor. -/
theorem pi_unique {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [Unique ι']
    {α : ι' → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (κ : ∀ i, FDist (α i)) :
    FDist.pi κ = (κ default).map (fun a => (fun i => (Unique.eq_default i ▸ a : α i))) := by
  classical
  refine FDist.ext ?_
  intro f
  rw [pi_apply, map_apply, Fintype.prod_unique]
  have hev : (κ default).probNNReal
      (fun a => (fun i => (Unique.eq_default i ▸ a : α i)) = f)
      = (κ default).probNNReal (fun a => a = f default) := by
    refine FDist.probNNReal_congr _ (fun a => ?_)
    constructor
    · intro h
      have := congrFun h default
      simpa using this
    · intro h
      funext i
      cases Unique.eq_default i
      simpa using h
  rw [hev, probNNReal_eq_self]

end FDist

end

end Probability
