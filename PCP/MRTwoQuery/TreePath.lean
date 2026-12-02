import Probability.Events.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Tree-Path game (Section 17 of Moshkovitz–Raz)

The Tree-Path game of Section 17 of Moshkovitz–Raz, *Two Query PCP with Sub-Constant Error*, is a
finite two-prover consistency test between a tree prover, queried at a codeword position, and a
path prover, queried at a leaf of a regular rooted tree.  Proposition 17.1
(`proposition171_treePath_weighted_assignment`) extracts, for any leaf weight in `[0, 1]`, a
global tree assignment whose weighted consistency is at least the `2^d`-th power of the weighted
acceptance minus `(2^d - 1)ε`.  Proposition 17.2 (`proposition172_treePath_list_extraction`)
extracts, by repeating this greedily, a short list of global tree assignments explaining all but
a `δ` fraction of accepted path answers.

The file also defines tree-consistency of a leaf-evaluation table (`TreeConsistent`, Definition
7.5 of the paper).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open scoped BigOperators

/-- Uniform finite averages are invariant under equivalence of sample spaces. -/
theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) :
    Probability.avg f = Probability.avg (fun a : α => f (e a)) := by
  classical
  unfold Probability.avg
  have hcard : Fintype.card β = Fintype.card α := (Fintype.card_congr e).symm
  rw [hcard]
  congr 1
  exact (Fintype.sum_equiv e (fun a : α => f (e a)) f (fun _ => rfl)).symm

/-- Pointwise domination implies domination of uniform finite averages. -/
theorem avg_le_avg {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ a, f a ≤ g a) :
    Probability.avg f ≤ Probability.avg g := by
  classical
  unfold Probability.avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ha => hfg a)
    (Nat.cast_nonneg _)

/-- The uniform average of a constant over a nonempty finite type is that constant. -/
theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    Probability.avg (fun _ : α => c) = c := by
  classical
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty α)).ne'
  field_simp [hcard]

/-- A pointwise upper bound by a constant gives the same bound on the average. -/
theorem avg_le_const {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (hf : ∀ a, f a ≤ c) :
    Probability.avg f ≤ c := by
  calc
    Probability.avg f ≤ Probability.avg (fun _ : α => c) := avg_le_avg hf
    _ = c := avg_const c

/-- Uniform finite averages distribute over addition. -/
theorem avg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    Probability.avg (fun a : α => f a + g a) = Probability.avg f + Probability.avg g := by
  classical
  unfold Probability.avg
  rw [Finset.sum_add_distrib]
  ring

/-- Adding a constant inside a nonempty uniform average adds that constant outside. -/
theorem avg_add_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    Probability.avg (fun a : α => f a + c) = Probability.avg f + c := by
  rw [avg_add, avg_const]

/-- Uniform averages over finite products can be evaluated by iterated averages. -/
theorem avg_prod_eq_avg_avg {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α × β → ℝ) :
    Probability.avg f = Probability.avg (fun a : α => Probability.avg fun b : β => f (a, b)) := by
  classical
  unfold Probability.avg
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [show Finset.univ.sum f = ∑ a : α, ∑ b : β, f (a, b) by
    rw [← Finset.sum_product]
    rfl]
  rw [Finset.sum_div]
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _ha
  ring

/-- Finite sums commute with uniform finite averages. -/
theorem sum_avg_eq_avg_sum {ι α : Type*} [Fintype ι] [Fintype α]
    (f : ι → α → ℝ) :
    (∑ i : ι, Probability.avg (f i)) = Probability.avg (fun a : α => ∑ i : ι, f i a) := by
  classical
  unfold Probability.avg
  rw [show (∑ i : ι, Finset.univ.sum (f i) / (Fintype.card α : ℝ)) =
      (∑ i : ι, Finset.univ.sum (f i)) / (Fintype.card α : ℝ) by
    rw [Finset.sum_div]]
  rw [show Finset.univ.sum (fun a : α => ∑ i : ι, f i a) =
      ∑ i : ι, Finset.univ.sum (f i) by
    rw [Finset.sum_comm]]

/-- A constant right factor can be pulled out of a uniform finite average. -/
theorem avg_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    Probability.avg (fun a : α => f a * c) = Probability.avg f * c := by
  classical
  unfold Probability.avg
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

/-- A constant left factor can be pulled out of a uniform finite average. -/
theorem avg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    Probability.avg (fun a : α => c * f a) = c * Probability.avg f := by
  calc
    Probability.avg (fun a : α => c * f a) = Probability.avg (fun a : α => f a * c) := by
      apply Probability.avg_eq_of_const
      intro a
      ring
    _ = c * Probability.avg f := by
      rw [avg_mul_const]
      ring

/-- Finite Cauchy--Schwarz/Jensen for uniform finite averages. -/
theorem avg_sq_le_avg_square {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Probability.avg f ^ (2 : ℕ) ≤ Probability.avg (fun a : α => f a ^ (2 : ℕ)) := by
  classical
  unfold Probability.avg
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := f)
  have hcard_pos : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  calc
    ((∑ x : α, f x) / (Fintype.card α : ℝ)) ^ (2 : ℕ)
        = (∑ x : α, f x) ^ (2 : ℕ) / (Fintype.card α : ℝ) ^ (2 : ℕ) := by
          ring
    _ ≤ ((Fintype.card α : ℝ) * ∑ x : α, f x ^ (2 : ℕ)) /
          (Fintype.card α : ℝ) ^ (2 : ℕ) := by
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = (∑ x : α, f x ^ (2 : ℕ)) / (Fintype.card α : ℝ) := by
          field_simp [hcard_ne]

/-- The product of independent uniform averages is the product-space average. -/
theorem avg_mul_avg_eq_avg_prod {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → ℝ) (g : β → ℝ) :
    Probability.avg f * Probability.avg g = Probability.avg (fun sample : α × β => f sample.1 * g sample.2) := by
  classical
  rw [avg_prod_eq_avg_avg]
  simp_rw [avg_const_mul]
  rw [avg_mul_const]

/-- Two nested uniform finite averages commute. -/
theorem avg_avg_comm {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg fun b : β => f a b) =
      Probability.avg (fun b : β => Probability.avg fun a : α => f a b) := by
  classical
  calc
    Probability.avg (fun a : α => Probability.avg fun b : β => f a b) =
        Probability.avg (fun sample : α × β => f sample.1 sample.2) := by
          exact (avg_prod_eq_avg_avg
            (α := α) (β := β) (fun sample : α × β => f sample.1 sample.2)).symm
    _ = Probability.avg (fun sample : β × α => f sample.2 sample.1) := by
          exact avg_equiv (Equiv.prodComm β α) _
    _ = Probability.avg (fun b : β => Probability.avg fun a : α => f a b) := by
          exact avg_prod_eq_avg_avg
            (α := β) (β := α) (fun sample : β × α => f sample.2 sample.1)

/-- A real-valued function on a nonempty finite type has a maximizer. -/
theorem exists_finite_maximizer {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, ∀ b : α, f b ≤ f a := by
  classical
  let s : Finset ℝ := (Finset.univ : Finset α).image f
  have hs : s.Nonempty := by
    rcases (inferInstance : Nonempty α) with ⟨a⟩
    exact ⟨f a, by simp [s]⟩
  let m : ℝ := s.max' hs
  have hm_mem : m ∈ s := Finset.max'_mem s hs
  rcases Finset.mem_image.mp hm_mem with ⟨a, _ha, ha⟩
  refine ⟨a, ?_⟩
  intro b
  have hfb : f b ∈ s := by simp [s]
  have hle : f b ≤ m := Finset.le_max' s (f b) hfb
  simpa [m, ha] using hle

/--
The regular rooted tree shape from Section 17.

The paper assumes that every node at level `i` has the same number of children
`k_i`.  We model this faithfully by giving a finite branch type for each level;
nodes are prefixes of branch sequences and leaves are full branch sequences.
-/
structure RegularTreeShape where
  depth : ℕ
  Branch : Fin depth → Type
  branchFintype : ∀ h : Fin depth, Fintype (Branch h)
  branchNonempty : ∀ h : Fin depth, Nonempty (Branch h)

namespace RegularTreeShape

/-- Nodes at depth `h` are prefixes of length `h`. -/
def Prefix (S : RegularTreeShape) (h : Fin (S.depth + 1)) : Type :=
  (j : Fin h.1) →
    S.Branch ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ h.2)⟩

noncomputable instance prefixFintype (S : RegularTreeShape) (h : Fin (S.depth + 1)) :
    Fintype (S.Prefix h) := by
  classical
  dsimp [Prefix]
  letI : ∀ j : Fin h.1,
      Fintype (S.Branch ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ h.2)⟩) :=
    fun j => S.branchFintype ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ h.2)⟩
  infer_instance

noncomputable instance prefixNonempty (S : RegularTreeShape) (h : Fin (S.depth + 1)) :
    Nonempty (S.Prefix h) := by
  classical
  dsimp [Prefix]
  let : ∀ j : Fin h.1,
      Nonempty (S.Branch ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ h.2)⟩) :=
    fun j => S.branchNonempty ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ h.2)⟩
  infer_instance

/-- Leaves are full root-to-leaf branch sequences. -/
abbrev Leaf (S : RegularTreeShape) : Type :=
  S.Prefix ⟨S.depth, Nat.lt_succ_self S.depth⟩

/-- Nodes are prefixes tagged by their depth. -/
abbrev Node (S : RegularTreeShape) : Type :=
  Σ h : Fin (S.depth + 1), S.Prefix h

noncomputable instance leafFintype (S : RegularTreeShape) : Fintype S.Leaf :=
  S.prefixFintype ⟨S.depth, Nat.lt_succ_self S.depth⟩

noncomputable instance leafNonempty (S : RegularTreeShape) : Nonempty S.Leaf :=
  S.prefixNonempty ⟨S.depth, Nat.lt_succ_self S.depth⟩

/-- The node on a leaf path at depth `h`, i.e. the prefix of length `h`. -/
def nodeAt (S : RegularTreeShape) (leaf : S.Leaf) (h : Fin (S.depth + 1)) : S.Node :=
  ⟨h, fun j =>
    leaf ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ h.2)⟩⟩

/-- A canonical full leaf passing through a given node: at depths below the node's
depth it reads the node's prefix branches; at depths at/above the node's depth it
reads an arbitrary (classically chosen, branches are `Nonempty`) continuation. -/
noncomputable def nodeCanonicalLeaf (S : RegularTreeShape) (node : S.Node) : S.Leaf := by
  classical
  intro j
  by_cases hlt : j.1 < node.1.1
  · exact node.2 ⟨j.1, hlt⟩
  · let : Nonempty (S.Branch ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_refl _)⟩) :=
      S.branchNonempty _
    exact Classical.arbitrary _

/-- The canonical leaf through `node` indeed passes through `node`: its node at the
node's own depth is `node`. -/
theorem nodeAt_nodeCanonicalLeaf (S : RegularTreeShape) (node : S.Node) :
    S.nodeAt (S.nodeCanonicalLeaf node) node.1 = node := by
  classical
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  funext j
  show S.nodeCanonicalLeaf node ⟨j.1, _⟩ = node.2 j
  unfold nodeCanonicalLeaf
  split
  · rfl
  · exact absurd j.2 (by assumption)

/-- The tree obtained by deleting the last level. -/
def truncateLast (S : RegularTreeShape) : RegularTreeShape where
  depth := S.depth - 1
  Branch h := S.Branch ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.sub_le S.depth 1)⟩
  branchFintype h :=
    S.branchFintype ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.sub_le S.depth 1)⟩
  branchNonempty h :=
    S.branchNonempty ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.sub_le S.depth 1)⟩

/-- A depth index in the truncated tree, viewed as a depth index in the original tree. -/
def truncLevelToOriginal (S : RegularTreeShape) (hpos : 0 < S.depth)
    (h : Fin ((S.depth - 1) + 1)) : Fin (S.depth + 1) :=
  ⟨h.1, Nat.lt_succ_of_lt (by simpa [Nat.sub_add_cancel hpos] using h.2)⟩

/-- An original non-leaf depth index, viewed as a depth index in the truncated tree. -/
def originalLevelToTrunc (S : RegularTreeShape) (hpos : 0 < S.depth)
    (h : Fin (S.depth + 1)) (hlt : h.1 < S.depth) :
    Fin ((S.depth - 1) + 1) :=
  ⟨h.1, by simpa [Nat.sub_add_cancel hpos] using hlt⟩

theorem truncLevelToOriginal_originalLevelToTrunc (S : RegularTreeShape)
    (hpos : 0 < S.depth) (h : Fin (S.depth + 1)) (hlt : h.1 < S.depth) :
    S.truncLevelToOriginal hpos (S.originalLevelToTrunc hpos h hlt) = h := by
  ext
  rfl

theorem originalLevelToTrunc_truncLevelToOriginal (S : RegularTreeShape)
    (hpos : 0 < S.depth) (h : Fin ((S.depth - 1) + 1)) :
    S.originalLevelToTrunc hpos (S.truncLevelToOriginal hpos h)
        (by simpa [truncLevelToOriginal, Nat.sub_add_cancel hpos] using h.2) =
      h := by
  ext
  rfl

/-- A truncated prefix, viewed as a prefix in the original tree. -/
def truncPrefixToOriginal (S : RegularTreeShape) (hpos : 0 < S.depth)
    (h : Fin ((S.depth - 1) + 1))
    (p : (S.truncateLast).Prefix h) :
    S.Prefix (S.truncLevelToOriginal hpos h) := by
  intro j
  exact p j

/-- An original non-leaf prefix, viewed as a prefix in the truncated tree. -/
def originalPrefixToTrunc (S : RegularTreeShape) (hpos : 0 < S.depth)
    (h : Fin (S.depth + 1)) (hlt : h.1 < S.depth)
    (p : S.Prefix h) :
    (S.truncateLast).Prefix (S.originalLevelToTrunc hpos h hlt) := by
  intro j
  exact p j

/-- A node of the truncated tree, viewed as a node of the original tree. -/
def truncNodeToOriginal (S : RegularTreeShape) (hpos : 0 < S.depth)
    (node : S.truncateLast.Node) : S.Node :=
  ⟨S.truncLevelToOriginal hpos node.1,
    S.truncPrefixToOriginal hpos node.1 node.2⟩

/-- An original non-leaf node, viewed as a node of the truncated tree. -/
def originalNodeToTrunc (S : RegularTreeShape) (hpos : 0 < S.depth)
    (node : S.Node) (hlt : node.1.1 < S.depth) : S.truncateLast.Node :=
  ⟨S.originalLevelToTrunc hpos node.1 hlt,
    S.originalPrefixToTrunc hpos node.1 hlt node.2⟩

/-- The parent leaf obtained by deleting the last branch from a full leaf. -/
def parentLeaf (S : RegularTreeShape) (_hpos : 0 < S.depth)
    (leaf : S.Leaf) : S.truncateLast.Leaf := by
  intro j
  exact leaf ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le S.depth 1)⟩

/-- The final branch of a full leaf. -/
def lastBranch (S : RegularTreeShape) (hpos : 0 < S.depth)
    (leaf : S.Leaf) :
    S.Branch ⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩ :=
  leaf ⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩

/-- Extend a parent leaf by one final branch. -/
def extendParentLeaf (S : RegularTreeShape) (hpos : 0 < S.depth)
    (parent : S.truncateLast.Leaf)
    (child : S.Branch ⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩) :
    S.Leaf := by
  intro j
  by_cases hlast : j.1 = S.depth - 1
  · have hjfin :
        (⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩ :
          Fin S.depth) = ⟨j.1, j.2⟩ := by
      ext
      exact hlast.symm
    simpa [hjfin] using child
  · have hj : j.1 < S.depth - 1 := by omega
    exact parent ⟨j.1, hj⟩

theorem parentLeaf_extendParentLeaf (S : RegularTreeShape) (hpos : 0 < S.depth)
    (parent : S.truncateLast.Leaf)
    (child : S.Branch ⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩) :
    S.parentLeaf hpos (S.extendParentLeaf hpos parent child) = parent := by
  funext j
  unfold parentLeaf extendParentLeaf
  have hnotlast : ¬ j.1 = S.depth - 1 := ne_of_lt j.2
  simp [hnotlast]

theorem lastBranch_extendParentLeaf (S : RegularTreeShape) (hpos : 0 < S.depth)
    (parent : S.truncateLast.Leaf)
    (child : S.Branch ⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩) :
    S.lastBranch hpos (S.extendParentLeaf hpos parent child) = child := by
  unfold lastBranch extendParentLeaf
  simp

theorem extendParentLeaf_parentLeaf_lastBranch (S : RegularTreeShape)
    (hpos : 0 < S.depth) (leaf : S.Leaf) :
    S.extendParentLeaf hpos (S.parentLeaf hpos leaf) (S.lastBranch hpos leaf) = leaf := by
  funext j
  unfold extendParentLeaf parentLeaf lastBranch
  by_cases hlast : j.1 = S.depth - 1
  · have hjeq :
        j = ⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩ := by
      ext
      exact hlast
    subst j
    simp
  · have hj : j.1 < S.depth - 1 := by omega
    simp [hlast]

/-- A full leaf is equivalently a parent leaf plus one final branch. -/
def leafParentChildEquiv (S : RegularTreeShape) (hpos : 0 < S.depth) :
    (S.truncateLast.Leaf ×
      S.Branch ⟨S.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩) ≃
      S.Leaf where
  toFun p := S.extendParentLeaf hpos p.1 p.2
  invFun leaf := (S.parentLeaf hpos leaf, S.lastBranch hpos leaf)
  left_inv p := by
    ext
    · exact S.parentLeaf_extendParentLeaf hpos p.1 p.2
    · exact S.lastBranch_extendParentLeaf hpos p.1 p.2
  right_inv leaf := S.extendParentLeaf_parentLeaf_lastBranch hpos leaf

end RegularTreeShape

/-! ## Tree-satisfiability (`TreeConsistent`, paper Definition 7.5)

This depends only on `RegularTreeShape`; it is used by the Definition 7.5(1) reader law
`FnAlphabetM1.FnAlphabetReader.sat_treeSat_iff`. -/

/-- Definition 7.5, tree-satisfiability: a per-leaf codeword-evaluation table
`leafEval ξ h = Q_ξ(P_{a,ξ}(h))` (the value, at the depth-`h` ancestor point, of the
Reed–Muller codeword `Q_ξ` of `σ_a(ξ)`) is tree-consistent iff there is a single inner-node
`F`-assignment `nodeVal` agreeing with every leaf's opinion on every ancestor:
`leafEval ξ h = nodeVal (nodeAt ξ h)` for all leaves ξ and depths h. -/
def TreeConsistent {F : Type*} (S : RegularTreeShape)
    (leafEval : S.Leaf → Fin S.depth → F) : Prop :=
  ∃ nodeVal : S.Node → F,
    ∀ (ξ : S.Leaf) (h : Fin S.depth),
      leafEval ξ h = nodeVal (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)

/-- The witnessing node assignment of a tree-consistent table. -/
def TreeConsistent.nodeVal {F : Type*} {S : RegularTreeShape}
    {leafEval : S.Leaf → Fin S.depth → F} (hc : TreeConsistent S leafEval) :
    S.Node → F :=
  hc.choose

theorem TreeConsistent.nodeVal_spec {F : Type*} {S : RegularTreeShape}
    {leafEval : S.Leaf → Fin S.depth → F} (hc : TreeConsistent S leafEval)
    (ξ : S.Leaf) (h : Fin S.depth) :
    leafEval ξ h = hc.nodeVal (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩) :=
  hc.choose_spec ξ h

/-- **⟸** : a node assignment whose evaluations agree with every leaf witnesses
tree-consistency (the "all leaves agree" direction of Definition 7.5). -/
theorem treeConsistent_of_nodeVal {F : Type*} {S : RegularTreeShape}
    {leafEval : S.Leaf → Fin S.depth → F} (nodeVal : S.Node → F)
    (hagree : ∀ (ξ : S.Leaf) (h : Fin S.depth),
      leafEval ξ h = nodeVal (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)) :
    TreeConsistent S leafEval :=
  ⟨nodeVal, hagree⟩

/-- **⟹** : a tree-consistent table yields a node assignment agreeing with every leaf. -/
theorem nodeVal_of_treeConsistent {F : Type*} {S : RegularTreeShape}
    {leafEval : S.Leaf → Fin S.depth → F} (hc : TreeConsistent S leafEval) :
    ∃ nodeVal : S.Node → F,
      ∀ (ξ : S.Leaf) (h : Fin S.depth),
        leafEval ξ h = nodeVal (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩) :=
  hc

/-- Depth-1 tree-consistency means all leaves agree on the root.  In a depth-1
tree every leaf path through a depth-`h` node (`h < 1`, so `h = 0`) is the empty
root prefix, the same node for all leaves.  Hence a tree-consistent table has all
leaves agreeing at the unique depth.  (Paper Definition 7.6: "all the leaves agree on the
assignment to the root".) -/
theorem TreeConsistent.depth_one_all_agree {F : Type*} {S : RegularTreeShape}
    (hd : S.depth = 1) {leafEval : S.Leaf → Fin S.depth → F}
    (hc : TreeConsistent S leafEval) (ξ ξ' : S.Leaf) (h : Fin S.depth) :
    leafEval ξ h = leafEval ξ' h := by
  obtain ⟨nodeVal, hagree⟩ := hc
  rw [hagree ξ h, hagree ξ' h]
  congr 1
  have hh : h.1 = 0 := by omega
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext j
    exact absurd j.2 (by simp [RegularTreeShape.nodeAt, hh])

/-- **Converse for depth-1 trees.**  If all leaves agree at the unique depth, the
table is tree-consistent: the root node value is read off any fixed leaf.  This is
the backward "all leaves agree on the root ⟹ satisfiable" direction of paper Def
7.5(1)/7.6 specialized to a depth-1 satisfiability tree. -/
theorem treeConsistent_of_depth_one_all_agree {F : Type*} {S : RegularTreeShape}
    (hd : S.depth = 1) {leafEval : S.Leaf → Fin S.depth → F} [Nonempty S.Leaf]
    (hagree : ∀ (ξ ξ' : S.Leaf) (h : Fin S.depth), leafEval ξ h = leafEval ξ' h) :
    TreeConsistent S leafEval := by
  classical
  have hpos : 0 < S.depth := by omega
  let ξ₀ : S.Leaf := Classical.arbitrary _
  refine ⟨fun _node => leafEval ξ₀ ⟨0, hpos⟩, fun ξ h => ?_⟩
  have hh : h = (⟨0, hpos⟩ : Fin S.depth) := Fin.ext (by omega)
  rw [hagree ξ ξ₀ h, hh]

/-- The data of a Section 17 Tree-Path game: a regular rooted tree `shape`, a nonempty finite
set of codeword positions `Position`, a finite set of node values `Range`, and an encoding
`encode : Range → Position → Symbol` with relative distance at least `1 - ε`: two distinct
values have equal encodings on at most an `ε` fraction of positions, where `0 < ε < 1`. -/
structure TreePathGame where
  shape : RegularTreeShape
  Position : Type
  Symbol : Type
  Range : Type
  positionFintype : Fintype Position
  positionNonempty : Nonempty Position
  rangeFintype : Fintype Range
  encode : Range → Position → Symbol
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_lt_one : epsilon < 1
  relativeDistance :
    ∀ r s : Range, r ≠ s →
      @Probability.eventProb Position positionFintype
        (fun i : Position => encode r i = encode s i) ≤ epsilon

namespace TreePathGame

/-- The depth of the underlying regular rooted tree. -/
abbrev depth (G : TreePathGame) : ℕ :=
  G.shape.depth

/-- The leaves of the underlying regular rooted tree. -/
abbrev Leaf (G : TreePathGame) : Type :=
  G.shape.Leaf

/-- The nodes of the underlying regular rooted tree. -/
abbrev Node (G : TreePathGame) : Type :=
  G.shape.Node

noncomputable instance leafFintype (G : TreePathGame) : Fintype G.Leaf :=
  G.shape.leafFintype

noncomputable instance leafNonempty (G : TreePathGame) : Nonempty G.Leaf :=
  G.shape.leafNonempty

noncomputable instance positionFintypeInst (G : TreePathGame) : Fintype G.Position :=
  G.positionFintype

instance positionNonemptyInst (G : TreePathGame) : Nonempty G.Position :=
  G.positionNonempty

noncomputable instance rangeFintypeInst (G : TreePathGame) : Fintype G.Range :=
  G.rangeFintype

/-- The canonical node on a leaf path at a given depth. -/
def nodeAt (G : TreePathGame) (leaf : G.Leaf) (h : Fin (G.depth + 1)) : G.Node :=
  G.shape.nodeAt leaf h

/-- The Tree-Path game on the tree obtained by deleting the last level. -/
def truncateLast (G : TreePathGame) (_hpos : 0 < G.depth) : TreePathGame where
  shape := G.shape.truncateLast
  Position := G.Position
  Symbol := G.Symbol
  Range := G.Range
  positionFintype := G.positionFintype
  positionNonempty := G.positionNonempty
  rangeFintype := G.rangeFintype
  encode := G.encode
  epsilon := G.epsilon
  epsilon_pos := G.epsilon_pos
  epsilon_lt_one := G.epsilon_lt_one
  relativeDistance := G.relativeDistance

@[simp]
theorem truncateLast_epsilon (G : TreePathGame) (hpos : 0 < G.depth) :
    (G.truncateLast hpos).epsilon = G.epsilon := rfl

/-- The final branch type over each parent leaf in a positive-depth Tree-Path game. -/
abbrev LastBranch (G : TreePathGame) (hpos : 0 < G.depth) : Type :=
  G.shape.Branch ⟨G.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩

noncomputable instance lastBranchFintype (G : TreePathGame) (hpos : 0 < G.depth) :
    Fintype (G.LastBranch hpos) :=
  G.shape.branchFintype
    ⟨G.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩

noncomputable instance lastBranchNonempty (G : TreePathGame) (hpos : 0 < G.depth) :
    Nonempty (G.LastBranch hpos) :=
  G.shape.branchNonempty
    ⟨G.depth - 1, Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hpos)⟩

/-- A truncated-game node, viewed as an original-game node. -/
def truncatedNodeToOriginal (G : TreePathGame) (hpos : 0 < G.depth)
    (node : (G.truncateLast hpos).Node) : G.Node :=
  G.shape.truncNodeToOriginal hpos node

/-- An original non-leaf node, viewed as a truncated-game node. -/
def originalNodeToTruncated (G : TreePathGame) (hpos : 0 < G.depth)
    (node : G.Node) (hlt : node.1.1 < G.depth) : (G.truncateLast hpos).Node :=
  G.shape.originalNodeToTrunc hpos node hlt

/-- A full original leaf, viewed as a leaf of the truncated game. -/
def parentLeaf (G : TreePathGame) (hpos : 0 < G.depth)
    (leaf : G.Leaf) : (G.truncateLast hpos).Leaf :=
  G.shape.parentLeaf hpos leaf

/-- The final branch of a full original leaf. -/
def lastBranch (G : TreePathGame) (hpos : 0 < G.depth)
    (leaf : G.Leaf) : G.LastBranch hpos :=
  G.shape.lastBranch hpos leaf

/-- Extend a truncated-game leaf by a final branch to obtain an original leaf. -/
def extendParentLeaf (G : TreePathGame) (hpos : 0 < G.depth)
    (parent : (G.truncateLast hpos).Leaf) (child : G.LastBranch hpos) : G.Leaf :=
  G.shape.extendParentLeaf hpos parent child

/-- Full leaves are equivalent to parent leaves paired with final branches. -/
def leafParentChildEquiv (G : TreePathGame) (hpos : 0 < G.depth) :
    ((G.truncateLast hpos).Leaf × G.LastBranch hpos) ≃ G.Leaf :=
  G.shape.leafParentChildEquiv hpos

/-- Leaf averages can be rewritten as averages over parent leaves and final branches. -/
theorem avg_leaf_eq_avg_parent_child (G : TreePathGame) (hpos : 0 < G.depth)
    (f : G.Leaf → ℝ) :
    Probability.avg f =
      Probability.avg (fun sample : (G.truncateLast hpos).Leaf × G.LastBranch hpos =>
        f (G.extendParentLeaf hpos sample.1 sample.2)) :=
  avg_equiv (G.leafParentChildEquiv hpos) f

/-- The tree prover is queried by an encoding position and answers on every node. -/
abbrev TreeStrategy (G : TreePathGame) :=
  G.Position → G.Node → G.Symbol

/-- The path prover is queried by a leaf and answers along that root-to-leaf path. -/
abbrev PathStrategy (G : TreePathGame) :=
  G.Leaf → Fin (G.depth + 1) → G.Range

/-- A global assignment to the tree nodes. -/
abbrev NodeAssignment (G : TreePathGame) :=
  G.Node → G.Range

/-- The tree strategy induced on the truncated game by ignoring the deleted level. -/
def inducedTreeStrategy (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) : (G.truncateLast hpos).TreeStrategy :=
  fun i node => T i (G.truncatedNodeToOriginal hpos node)

/-- A final-level node, viewed as a full leaf. -/
def finalNodeAsLeaf (G : TreePathGame) (node : G.Node)
    (hlast : node.1.1 = G.depth) : G.Leaf := by
  cases node with
  | mk h p =>
    have hfin : h = ⟨G.depth, Nat.lt_succ_self G.depth⟩ := by
      ext
      exact hlast
    cases hfin
    exact p

@[simp]
theorem finalNodeAsLeaf_nodeAt_last (G : TreePathGame) (leaf : G.Leaf) :
    G.finalNodeAsLeaf (G.nodeAt leaf ⟨G.depth, Nat.lt_succ_self G.depth⟩) rfl =
      leaf := by
  rfl

/-- A path answer for the truncated game, i.e. a labeling of depths `0, ..., d-1`. -/
abbrev TruncatedPathAnswer (G : TreePathGame) (_hpos : 0 < G.depth) :=
  Fin ((G.depth - 1) + 1) → G.Range

noncomputable instance truncatedPathAnswerFintype
    (G : TreePathGame) (hpos : 0 < G.depth) :
    Fintype (G.TruncatedPathAnswer hpos) := by
  classical
  letI : Fintype G.Range := G.rangeFintype
  infer_instance

/-- Restrict a full path answer to the truncated tree. -/
def restrictPathAnswer (G : TreePathGame) (hpos : 0 < G.depth)
    (answer : Fin (G.depth + 1) → G.Range) :
    G.TruncatedPathAnswer hpos :=
  fun h => answer (G.shape.truncLevelToOriginal hpos h)

/--
The paper's indicator `ln_{P,u_d}(p)`: the child leaf's path answer induces
the truncated answer `p`.
-/
def childAnswerMatches (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (parent : (G.truncateLast hpos).Leaf)
    (child : G.LastBranch hpos) (answer : G.TruncatedPathAnswer hpos) : Prop :=
  G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child)) = answer

/--
The child average
`E_{u_d : u_{d-1} -> u_d}[ln_{P,u_d}(p) * w(u_d)]`
from the induction step in Proposition 17.1.
-/
def childAnswerWeight (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    ℝ := by
  classical
  exact Probability.avg fun child : G.LastBranch hpos =>
    Probability.propIndicator (G.childAnswerMatches hpos P parent child answer) *
      w (G.extendParentLeaf hpos parent child)

theorem childAnswerWeight_nonneg (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    0 ≤ G.childAnswerWeight hpos P w parent answer := by
  classical
  unfold childAnswerWeight
  exact Probability.avg_nonneg fun child => by
    by_cases hmatch : G.childAnswerMatches hpos P parent child answer
    · exact mul_nonneg (by simp [Probability.propIndicator, hmatch])
        (hw (G.extendParentLeaf hpos parent child)).1
    · simp [Probability.propIndicator, hmatch]

theorem childAnswerWeight_le_one (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    G.childAnswerWeight hpos P w parent answer ≤ 1 := by
  classical
  unfold childAnswerWeight
  apply avg_le_const
  intro child
  by_cases hmatch : G.childAnswerMatches hpos P parent child answer
  · simpa [Probability.propIndicator, hmatch] using (hw (G.extendParentLeaf hpos parent child)).2
  · simp [Probability.propIndicator, hmatch]

theorem childAnswerWeight_mem_unitInterval (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    0 ≤ G.childAnswerWeight hpos P w parent answer ∧
      G.childAnswerWeight hpos P w parent answer ≤ 1 :=
  ⟨G.childAnswerWeight_nonneg hpos P w hw parent answer,
    G.childAnswerWeight_le_one hpos P w hw parent answer⟩

/--
For a fixed parent, the weights of all possible induced path answers sum to at
most one.  This is the formal version of the paper's
`Σ_p E_child[ln_{P,u_d}(p) * w(u_d)] ≤ 1`.
-/
theorem childAnswerWeight_sum_le_one (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) :
    (∑ answer : G.TruncatedPathAnswer hpos,
        G.childAnswerWeight hpos P w parent answer) ≤ 1 := by
  classical
  unfold childAnswerWeight
  rw [sum_avg_eq_avg_sum]
  apply avg_le_const
  intro child
  let target : G.TruncatedPathAnswer hpos :=
    G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))
  have hsum :
      (∑ answer : G.TruncatedPathAnswer hpos,
          Probability.propIndicator (G.childAnswerMatches hpos P parent child answer) *
            w (G.extendParentLeaf hpos parent child)) =
        w (G.extendParentLeaf hpos parent child) := by
    rw [Finset.sum_eq_single target]
    · simp [target, childAnswerMatches, Probability.propIndicator]
    · intro answer _hanswer hne
      have hnot : ¬ G.childAnswerMatches hpos P parent child answer := by
        intro hmatch
        exact hne (by simpa [target, childAnswerMatches] using hmatch.symm)
      simp [Probability.propIndicator, hnot]
    · intro hnot
      simp at hnot
  rw [hsum]
  exact (hw (G.extendParentLeaf hpos parent child)).2

/-- Expanding `childAnswerWeight(p)^2` over two independent last-level children. -/
theorem childAnswerWeight_sq_eq_avg_child_pair
    (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    G.childAnswerWeight hpos P w parent answer ^ (2 : ℕ) =
      Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.1 answer) *
            w (G.extendParentLeaf hpos parent pair.1)) *
          (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.2 answer) *
            w (G.extendParentLeaf hpos parent pair.2))) := by
  classical
  unfold childAnswerWeight
  rw [pow_two]
  exact avg_mul_avg_eq_avg_prod _ _

/-- The predicate `TP^{T',p}(i,u_{d-1})` from the induction step. -/
def truncatedAnswerAccepts (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (parent : (G.truncateLast hpos).Leaf)
    (answer : G.TruncatedPathAnswer hpos) (i : G.Position) : Prop :=
  ∀ h : Fin ((G.depth - 1) + 1),
    G.inducedTreeStrategy hpos T i ((G.truncateLast hpos).nodeAt parent h) =
      G.encode (answer h) i

/-- The average over positions of `TP^{T',p}(i,u_{d-1})`. -/
def truncatedAnswerAcceptanceAverage (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (parent : (G.truncateLast hpos).Leaf)
    (answer : G.TruncatedPathAnswer hpos) : ℝ := by
  classical
  letI : Fintype G.Position := G.positionFintype
  exact Probability.avg fun i : G.Position =>
    Probability.propIndicator (G.truncatedAnswerAccepts hpos T parent answer i)

theorem truncatedAnswerAcceptanceAverage_nonneg (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    0 ≤ G.truncatedAnswerAcceptanceAverage hpos T parent answer := by
  classical
  unfold truncatedAnswerAcceptanceAverage
  exact Probability.avg_nonneg fun i => by
    by_cases hacc : G.truncatedAnswerAccepts hpos T parent answer i
    · simp [Probability.propIndicator, hacc]
    · simp [Probability.propIndicator, hacc]

theorem truncatedAnswerAcceptanceAverage_le_one (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    G.truncatedAnswerAcceptanceAverage hpos T parent answer ≤ 1 := by
  classical
  unfold truncatedAnswerAcceptanceAverage
  apply avg_le_const
  intro i
  by_cases hacc : G.truncatedAnswerAccepts hpos T parent answer i
  · simp [Probability.propIndicator, hacc]
  · simp [Probability.propIndicator, hacc]

theorem truncatedAnswerAcceptanceAverage_mem_unitInterval (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    0 ≤ G.truncatedAnswerAcceptanceAverage hpos T parent answer ∧
      G.truncatedAnswerAcceptanceAverage hpos T parent answer ≤ 1 :=
  ⟨G.truncatedAnswerAcceptanceAverage_nonneg hpos T parent answer,
    G.truncatedAnswerAcceptanceAverage_le_one hpos T parent answer⟩

/--
The product maximized when defining the induced path prover `P'` in the proof
of Proposition 17.1.
-/
def parentAnswerScore (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    ℝ :=
  G.truncatedAnswerAcceptanceAverage hpos T parent answer *
    G.childAnswerWeight hpos P w parent answer

theorem parentAnswerScore_nonneg (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) (answer : G.TruncatedPathAnswer hpos) :
    0 ≤ G.parentAnswerScore hpos T P w parent answer := by
  exact mul_nonneg
    (G.truncatedAnswerAcceptanceAverage_nonneg hpos T parent answer)
    (G.childAnswerWeight_nonneg hpos P w hw parent answer)

theorem exists_parentAnswerScore_maximizer (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy) (P : G.PathStrategy)
    (w : G.Leaf → ℝ) (parent : (G.truncateLast hpos).Leaf) :
    ∃ answer : G.TruncatedPathAnswer hpos,
      ∀ candidate : G.TruncatedPathAnswer hpos,
        G.parentAnswerScore hpos T P w parent candidate ≤
          G.parentAnswerScore hpos T P w parent answer := by
  classical
  let : Nonempty (G.TruncatedPathAnswer hpos) := by
    rcases (inferInstance : Nonempty (G.LastBranch hpos)) with ⟨child⟩
    exact ⟨G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))⟩
  exact exists_finite_maximizer fun answer : G.TruncatedPathAnswer hpos =>
    G.parentAnswerScore hpos T P w parent answer

/-- The maximizing answer `P'(u_{d-1})` used in the induction step. -/
def bestTruncatedPathAnswer (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) : G.TruncatedPathAnswer hpos :=
  Classical.choose (G.exists_parentAnswerScore_maximizer hpos T P w parent)

theorem bestTruncatedPathAnswer_spec (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy) (P : G.PathStrategy)
    (w : G.Leaf → ℝ) (parent : (G.truncateLast hpos).Leaf)
    (candidate : G.TruncatedPathAnswer hpos) :
    G.parentAnswerScore hpos T P w parent candidate ≤
      G.parentAnswerScore hpos T P w parent
        (G.bestTruncatedPathAnswer hpos T P w parent) :=
  Classical.choose_spec (G.exists_parentAnswerScore_maximizer hpos T P w parent) candidate

/--
The grouped same-answer contribution
`Σ_p Pr_i[TP^{T',p}(i,u)] * childWeight(p)^2`.
-/
def sameAnswerPairScoreSum (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) : ℝ := by
  classical
  exact ∑ answer : G.TruncatedPathAnswer hpos,
    G.truncatedAnswerAcceptanceAverage hpos T parent answer *
      G.childAnswerWeight hpos P w parent answer ^ (2 : ℕ)

theorem sameAnswerPairScoreSum_le_bestParentScore
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) :
    G.sameAnswerPairScoreSum hpos T P w parent ≤
      G.parentAnswerScore hpos T P w parent
        (G.bestTruncatedPathAnswer hpos T P w parent) := by
  classical
  let M :=
    G.parentAnswerScore hpos T P w parent
      (G.bestTruncatedPathAnswer hpos T P w parent)
  have hM_nonneg : 0 ≤ M := by
    exact G.parentAnswerScore_nonneg hpos T P w hw parent
      (G.bestTruncatedPathAnswer hpos T P w parent)
  unfold sameAnswerPairScoreSum
  calc
    (∑ answer : G.TruncatedPathAnswer hpos,
        G.truncatedAnswerAcceptanceAverage hpos T parent answer *
          G.childAnswerWeight hpos P w parent answer ^ (2 : ℕ))
        ≤
      ∑ answer : G.TruncatedPathAnswer hpos,
        M * G.childAnswerWeight hpos P w parent answer := by
          apply Finset.sum_le_sum
          intro answer _hanswer
          have hb_nonneg :
              0 ≤ G.childAnswerWeight hpos P w parent answer :=
            G.childAnswerWeight_nonneg hpos P w hw parent answer
          have hbest :
              G.truncatedAnswerAcceptanceAverage hpos T parent answer *
                  G.childAnswerWeight hpos P w parent answer ≤
                M := by
            simpa [M, parentAnswerScore] using
              G.bestTruncatedPathAnswer_spec hpos T P w parent answer
          calc
            G.truncatedAnswerAcceptanceAverage hpos T parent answer *
                G.childAnswerWeight hpos P w parent answer ^ (2 : ℕ)
                =
              (G.truncatedAnswerAcceptanceAverage hpos T parent answer *
                  G.childAnswerWeight hpos P w parent answer) *
                G.childAnswerWeight hpos P w parent answer := by
                  ring
            _ ≤ M * G.childAnswerWeight hpos P w parent answer := by
                  exact mul_le_mul_of_nonneg_right hbest hb_nonneg
    _ = M * (∑ answer : G.TruncatedPathAnswer hpos,
        G.childAnswerWeight hpos P w parent answer) := by
          rw [Finset.mul_sum]
    _ ≤ M * 1 := by
          exact mul_le_mul_of_nonneg_left
            (G.childAnswerWeight_sum_le_one hpos P w hw parent) hM_nonneg
    _ = M := by
          ring

/--
The grouped same-answer score written as a child-pair average with an explicit
sum over restricted path answers.
-/
theorem sameAnswerPairScoreSum_eq_avg_child_pair_sum
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) :
    G.sameAnswerPairScoreSum hpos T P w parent =
      Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        ∑ answer : G.TruncatedPathAnswer hpos,
          G.truncatedAnswerAcceptanceAverage hpos T parent answer *
            ((Probability.propIndicator (G.childAnswerMatches hpos P parent pair.1 answer) *
                w (G.extendParentLeaf hpos parent pair.1)) *
              (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.2 answer) *
                w (G.extendParentLeaf hpos parent pair.2)))) := by
  classical
  unfold sameAnswerPairScoreSum
  calc
    (∑ answer : G.TruncatedPathAnswer hpos,
        G.truncatedAnswerAcceptanceAverage hpos T parent answer *
          G.childAnswerWeight hpos P w parent answer ^ (2 : ℕ))
        =
      ∑ answer : G.TruncatedPathAnswer hpos,
        G.truncatedAnswerAcceptanceAverage hpos T parent answer *
          Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
            (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.1 answer) *
                w (G.extendParentLeaf hpos parent pair.1)) *
              (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.2 answer) *
                w (G.extendParentLeaf hpos parent pair.2))) := by
          apply Finset.sum_congr rfl
          intro answer _hanswer
          rw [G.childAnswerWeight_sq_eq_avg_child_pair hpos P w parent answer]
    _ =
      ∑ answer : G.TruncatedPathAnswer hpos,
        Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
          G.truncatedAnswerAcceptanceAverage hpos T parent answer *
            ((Probability.propIndicator (G.childAnswerMatches hpos P parent pair.1 answer) *
                w (G.extendParentLeaf hpos parent pair.1)) *
              (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.2 answer) *
                w (G.extendParentLeaf hpos parent pair.2)))) := by
          apply Finset.sum_congr rfl
          intro answer _hanswer
          rw [avg_const_mul]
    _ =
      Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        ∑ answer : G.TruncatedPathAnswer hpos,
          G.truncatedAnswerAcceptanceAverage hpos T parent answer *
            ((Probability.propIndicator (G.childAnswerMatches hpos P parent pair.1 answer) *
                w (G.extendParentLeaf hpos parent pair.1)) *
              (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.2 answer) *
                w (G.extendParentLeaf hpos parent pair.2)))) := by
          exact sum_avg_eq_avg_sum
            (fun answer : G.TruncatedPathAnswer hpos =>
              fun pair : G.LastBranch hpos × G.LastBranch hpos =>
                G.truncatedAnswerAcceptanceAverage hpos T parent answer *
                  ((Probability.propIndicator (G.childAnswerMatches hpos P parent pair.1 answer) *
                      w (G.extendParentLeaf hpos parent pair.1)) *
                    (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.2 answer) *
                      w (G.extendParentLeaf hpos parent pair.2))))

theorem sameAnswerPairScoreSum_integrand_eq_of_agree
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) (child child' : G.LastBranch hpos)
    (hagree :
      G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child)) =
        G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child'))) :
    (∑ answer : G.TruncatedPathAnswer hpos,
      G.truncatedAnswerAcceptanceAverage hpos T parent answer *
        ((Probability.propIndicator (G.childAnswerMatches hpos P parent child answer) *
            w (G.extendParentLeaf hpos parent child)) *
          (Probability.propIndicator (G.childAnswerMatches hpos P parent child' answer) *
            w (G.extendParentLeaf hpos parent child')))) =
      G.truncatedAnswerAcceptanceAverage hpos T parent
          (G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))) *
        (w (G.extendParentLeaf hpos parent child) *
          w (G.extendParentLeaf hpos parent child')) := by
  classical
  let answer0 :=
    G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))
  have hmatch :
      G.childAnswerMatches hpos P parent child answer0 := by
    simp [childAnswerMatches, answer0]
  have hmatch' :
      G.childAnswerMatches hpos P parent child' answer0 := by
    simpa [childAnswerMatches, answer0] using hagree.symm
  rw [Finset.sum_eq_single answer0]
  · have hindicator :
        Probability.propIndicator (G.childAnswerMatches hpos P parent child answer0) = 1 := by
      simp [Probability.propIndicator, hmatch]
    have hindicator' :
        Probability.propIndicator (G.childAnswerMatches hpos P parent child' answer0) = 1 := by
      simp [Probability.propIndicator, hmatch']
    rw [hindicator, hindicator']
    simp [answer0]
  · intro answer _hanswer hne
    have hnot : ¬ G.childAnswerMatches hpos P parent child answer := by
      intro hchild
      have hanswer : answer0 = answer := by
        simpa [childAnswerMatches, answer0] using hchild
      exact hne hanswer.symm
    simp [Probability.propIndicator, hnot]
  · intro hnot
    simp at hnot

theorem sameAnswerPairScoreSum_integrand_eq_zero_of_disagree
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) (child child' : G.LastBranch hpos)
    (hdisagree :
      G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child)) ≠
        G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child'))) :
    (∑ answer : G.TruncatedPathAnswer hpos,
      G.truncatedAnswerAcceptanceAverage hpos T parent answer *
        ((Probability.propIndicator (G.childAnswerMatches hpos P parent child answer) *
            w (G.extendParentLeaf hpos parent child)) *
          (Probability.propIndicator (G.childAnswerMatches hpos P parent child' answer) *
            w (G.extendParentLeaf hpos parent child')))) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro answer _hanswer
  by_cases hmatch : G.childAnswerMatches hpos P parent child answer
  · have hnot' : ¬ G.childAnswerMatches hpos P parent child' answer := by
      intro hmatch'
      apply hdisagree
      unfold childAnswerMatches at hmatch hmatch'
      exact hmatch.trans hmatch'.symm
    simp [Probability.propIndicator, hnot']
  · simp [Probability.propIndicator, hmatch]

/-- The path prover `P'` on the truncated tree from the induction step. -/
def inducedTruncatedPathStrategy (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ) :
    (G.truncateLast hpos).PathStrategy :=
  fun parent => G.bestTruncatedPathAnswer hpos T P w parent

/-- The truncated weight induced by an arbitrary parent-path prover. -/
def truncatedWeightForPathStrategy (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (P' : (G.truncateLast hpos).PathStrategy)
    (parent : (G.truncateLast hpos).Leaf) : ℝ :=
  G.childAnswerWeight hpos P w parent (P' parent)

theorem truncatedWeightForPathStrategy_mem_unitInterval
    (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (P' : (G.truncateLast hpos).PathStrategy) :
    ∀ parent : (G.truncateLast hpos).Leaf,
      0 ≤ G.truncatedWeightForPathStrategy hpos P w P' parent ∧
        G.truncatedWeightForPathStrategy hpos P w P' parent ≤ 1 := by
  intro parent
  exact G.childAnswerWeight_mem_unitInterval hpos P w hw parent (P' parent)

/-- The induced leaf weight `w'` on the truncated tree from the induction step. -/
def inducedTruncatedWeight (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf) : ℝ :=
  G.truncatedWeightForPathStrategy hpos P w
    (G.inducedTruncatedPathStrategy hpos T P w) parent

@[simp]
theorem inducedTruncatedWeight_eq (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ) :
    G.inducedTruncatedWeight hpos T P w =
      G.truncatedWeightForPathStrategy hpos P w
        (G.inducedTruncatedPathStrategy hpos T P w) := rfl

theorem inducedTruncatedWeight_mem_unitInterval (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy) (P : G.PathStrategy)
    (w : G.Leaf → ℝ) (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1) :
    ∀ parent : (G.truncateLast hpos).Leaf,
      0 ≤ G.inducedTruncatedWeight hpos T P w parent ∧
        G.inducedTruncatedWeight hpos T P w parent ≤ 1 := by
  intro parent
  exact G.childAnswerWeight_mem_unitInterval hpos P w hw parent
    (G.bestTruncatedPathAnswer hpos T P w parent)

/--
Node-at commutes with deleting the last level: a non-final node on a full leaf
path is the original version of the corresponding node on the parent leaf path.
-/
theorem nodeAt_parentLeaf_eq_originalNodeToTruncated
    (G : TreePathGame) (hpos : 0 < G.depth) (leaf : G.Leaf)
    (h : Fin (G.depth + 1)) (hlt : h.1 < G.depth) :
    (G.truncateLast hpos).nodeAt (G.parentLeaf hpos leaf)
        (G.shape.originalLevelToTrunc hpos h hlt) =
      G.originalNodeToTruncated hpos (G.nodeAt leaf h) hlt := by
  rfl

theorem truncatedNodeAt_parentLeaf_eq_nodeAt_truncLevel
    (G : TreePathGame) (hpos : 0 < G.depth) (leaf : G.Leaf)
    (h : Fin ((G.depth - 1) + 1)) :
    G.truncatedNodeToOriginal hpos
        ((G.truncateLast hpos).nodeAt (G.parentLeaf hpos leaf) h) =
      G.nodeAt leaf (G.shape.truncLevelToOriginal hpos h) := by
  rfl

theorem nodeAt_extendParentLeaf_truncLevel_eq_truncatedNodeAt
    (G : TreePathGame) (hpos : 0 < G.depth)
    (parent : (G.truncateLast hpos).Leaf) (child : G.LastBranch hpos)
    (h : Fin ((G.depth - 1) + 1)) :
    G.nodeAt (G.extendParentLeaf hpos parent child)
        (G.shape.truncLevelToOriginal hpos h) =
      G.truncatedNodeToOriginal hpos ((G.truncateLast hpos).nodeAt parent h) := by
  have hbase :=
    (G.truncatedNodeAt_parentLeaf_eq_nodeAt_truncLevel hpos
      (G.extendParentLeaf hpos parent child) h).symm
  have hparent_leaf : G.parentLeaf hpos (G.extendParentLeaf hpos parent child) = parent :=
    G.shape.parentLeaf_extendParentLeaf hpos parent child
  simpa [hparent_leaf] using hbase

/--
Extend a truncated assignment to the original tree, with final-level values
specified separately.
-/
def extendTruncatedAssignment (G : TreePathGame) (hpos : 0 < G.depth)
    (sigma : (G.truncateLast hpos).NodeAssignment)
    (finalValue : G.Leaf → G.Range) : G.NodeAssignment :=
  fun node =>
    if hlt : node.1.1 < G.depth then
      sigma (G.originalNodeToTruncated hpos node hlt)
    else
      finalValue (G.finalNodeAsLeaf node (by
        have hle : node.1.1 ≤ G.depth := Nat.le_of_lt_succ node.1.2
        omega))

theorem extendTruncatedAssignment_of_nonleaf (G : TreePathGame)
    (hpos : 0 < G.depth)
    (sigma : (G.truncateLast hpos).NodeAssignment) (finalValue : G.Leaf → G.Range)
    (node : G.Node) (hlt : node.1.1 < G.depth) :
    G.extendTruncatedAssignment hpos sigma finalValue node =
      sigma (G.originalNodeToTruncated hpos node hlt) := by
  unfold extendTruncatedAssignment
  simp [hlt]
  rfl

theorem extendTruncatedAssignment_of_final (G : TreePathGame)
    (hpos : 0 < G.depth)
    (sigma : (G.truncateLast hpos).NodeAssignment) (finalValue : G.Leaf → G.Range)
    (node : G.Node) (hlast : node.1.1 = G.depth) :
    G.extendTruncatedAssignment hpos sigma finalValue node =
      finalValue (G.finalNodeAsLeaf node hlast) := by
  unfold extendTruncatedAssignment
  have hnot : ¬ node.1.1 < G.depth := by omega
  simp [hnot]

/-- Extend a truncated assignment by using the path prover's final answer on leaves. -/
def extendAssignmentFromPath (G : TreePathGame) (hpos : 0 < G.depth)
    (sigma : (G.truncateLast hpos).NodeAssignment) (P : G.PathStrategy) :
    G.NodeAssignment :=
  G.extendTruncatedAssignment hpos sigma
    (fun leaf => P leaf ⟨G.depth, Nat.lt_succ_self G.depth⟩)

/-- The verifier predicate `TP^{T,P}(i,u_d) = 1` from Section 17. -/
def accepts (G : TreePathGame) (T : TreeStrategy G) (P : PathStrategy G)
    (i : G.Position) (leaf : G.Leaf) : Prop :=
  ∀ h : Fin (G.depth + 1),
    T i (G.nodeAt leaf h) = G.encode (P leaf h) i

/--
A full accepting Tree-Path query also accepts in the truncated game against the
restricted parent-path answer.
-/
theorem accepts_implies_truncatedAnswerAccepts (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy) (P : G.PathStrategy)
    (i : G.Position) (leaf : G.Leaf)
    (hacc : G.accepts T P i leaf) :
    G.truncatedAnswerAccepts hpos T (G.parentLeaf hpos leaf)
      (G.restrictPathAnswer hpos (P leaf)) i := by
  intro h
  have hfull := hacc (G.shape.truncLevelToOriginal hpos h)
  change
    T i (G.nodeAt leaf (G.shape.truncLevelToOriginal hpos h)) =
      G.encode (P leaf (G.shape.truncLevelToOriginal hpos h)) i
  exact hfull

/--
If two sibling leaves induce different truncated path answers, then by the code
distance they can both be accepted on at most an `epsilon` fraction of positions.
-/
theorem siblingPair_accepts_disagree_le_epsilon (G : TreePathGame)
    (hpos : 0 < G.depth) (T : G.TreeStrategy) (P : G.PathStrategy)
    (parent : (G.truncateLast hpos).Leaf)
    (child child' : G.LastBranch hpos)
    (hdisagree :
      G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child)) ≠
        G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child'))) :
    Probability.eventProb (fun i : G.Position =>
      G.accepts T P i (G.extendParentLeaf hpos parent child) ∧
        G.accepts T P i (G.extendParentLeaf hpos parent child')) ≤ G.epsilon := by
  classical
  have hcoord :
      ∃ h : Fin ((G.depth - 1) + 1),
        G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child)) h ≠
          G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child')) h := by
    by_contra hnone
    apply hdisagree
    funext h
    by_contra hneq
    exact hnone ⟨h, hneq⟩
  rcases hcoord with ⟨h, hneq⟩
  let leaf := G.extendParentLeaf hpos parent child
  let leaf' := G.extendParentLeaf hpos parent child'
  let r := G.restrictPathAnswer hpos (P leaf) h
  let s := G.restrictPathAnswer hpos (P leaf') h
  have hrs : r ≠ s := by
    simpa [leaf, leaf', r, s] using hneq
  refine (Probability.eventProb_mono ?_).trans (G.relativeDistance r s hrs)
  intro i hboth
  rcases hboth with ⟨hacc, hacc'⟩
  have hacc_h := hacc (G.shape.truncLevelToOriginal hpos h)
  have hacc'_h := hacc' (G.shape.truncLevelToOriginal hpos h)
  rw [G.nodeAt_extendParentLeaf_truncLevel_eq_truncatedNodeAt hpos parent child h] at hacc_h
  rw [G.nodeAt_extendParentLeaf_truncLevel_eq_truncatedNodeAt hpos parent child' h] at hacc'_h
  change G.encode (P leaf (G.shape.truncLevelToOriginal hpos h)) i =
    G.encode (P leaf' (G.shape.truncLevelToOriginal hpos h)) i
  exact hacc_h.symm.trans hacc'_h

/-- The predicate `con_P(u_d, σ) = 1` from Section 17. -/
def pathConsistent (G : TreePathGame) (P : PathStrategy G)
    (leaf : G.Leaf) (sigma : NodeAssignment G) : Prop :=
  ∀ h : Fin (G.depth + 1), sigma (G.nodeAt leaf h) = P leaf h

/--
If the truncated assignment explains the chosen parent-path answer and that
answer is the restriction of the full child answer, then the extended assignment
explains the full child path.
-/
theorem pathConsistent_extendAssignmentFromPath (G : TreePathGame)
    (hpos : 0 < G.depth) (sigma : (G.truncateLast hpos).NodeAssignment)
    (P : G.PathStrategy) (P' : (G.truncateLast hpos).PathStrategy)
    (leaf : G.Leaf)
    (hparent :
      (G.truncateLast hpos).pathConsistent P' (G.parentLeaf hpos leaf) sigma)
    (hmatch :
      P' (G.parentLeaf hpos leaf) = G.restrictPathAnswer hpos (P leaf)) :
    G.pathConsistent P leaf (G.extendAssignmentFromPath hpos sigma P) := by
  intro h
  by_cases hlt : h.1 < G.depth
  · rw [extendAssignmentFromPath, extendTruncatedAssignment_of_nonleaf]
    have hparent_at :=
      hparent (G.shape.originalLevelToTrunc hpos h hlt)
    rw [hmatch] at hparent_at
    rw [G.nodeAt_parentLeaf_eq_originalNodeToTruncated hpos leaf h hlt] at hparent_at
    change (sigma (G.originalNodeToTruncated hpos (G.nodeAt leaf h) hlt) :
        (G.truncateLast hpos).Range) = P leaf h
    simpa [restrictPathAnswer,
      G.shape.truncLevelToOriginal_originalLevelToTrunc hpos h hlt] using hparent_at
  · have hlast : h.1 = G.depth := by
      have hle : h.1 ≤ G.depth := Nat.le_of_lt_succ h.2
      omega
    rw [extendAssignmentFromPath]
    rw [G.extendTruncatedAssignment_of_final hpos sigma
      (fun leaf => P leaf ⟨G.depth, Nat.lt_succ_self G.depth⟩)
      (G.nodeAt leaf h) (by simpa [nodeAt, RegularTreeShape.nodeAt] using hlast)]
    have hfin : h = ⟨G.depth, Nat.lt_succ_self G.depth⟩ := by
      ext
      exact hlast
    subst h
    simp

/--
Child-level form of `pathConsistent_extendAssignmentFromPath`, matching the
indicator `ln_{P,u_d}(p)` in the proof.
-/
theorem pathConsistent_extendAssignmentFromPath_of_childAnswerMatches
    (G : TreePathGame) (hpos : 0 < G.depth)
    (sigma : (G.truncateLast hpos).NodeAssignment)
    (P : G.PathStrategy) (P' : (G.truncateLast hpos).PathStrategy)
    (parent : (G.truncateLast hpos).Leaf) (child : G.LastBranch hpos)
    (hparent : (G.truncateLast hpos).pathConsistent P' parent sigma)
    (hmatch : G.childAnswerMatches hpos P parent child (P' parent)) :
    G.pathConsistent P (G.extendParentLeaf hpos parent child)
      (G.extendAssignmentFromPath hpos sigma P) := by
  let leaf := G.extendParentLeaf hpos parent child
  have hparent_leaf : G.parentLeaf hpos leaf = parent := by
    exact G.shape.parentLeaf_extendParentLeaf hpos parent child
  refine G.pathConsistent_extendAssignmentFromPath hpos sigma P P' leaf ?_ ?_
  · simpa [leaf, hparent_leaf] using hparent
  · unfold childAnswerMatches at hmatch
    rw [hparent_leaf]
    change P' parent =
      G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))
    exact hmatch.symm

/-- A path answer is explained by a list if it is consistent with one list assignment. -/
def explainedBy (G : TreePathGame) (P : PathStrategy G)
    (assignments : List (NodeAssignment G)) (leaf : G.Leaf) : Prop :=
  ∃ sigma ∈ assignments, G.pathConsistent P leaf sigma

/-- A path answer is still unexplained by the current list of assignments. -/
def unexplainedBy (G : TreePathGame) (P : PathStrategy G)
    (assignments : List (NodeAssignment G)) (leaf : G.Leaf) : Prop :=
  ∀ sigma ∈ assignments, ¬ G.pathConsistent P leaf sigma

/-- The 0/1 weight used in the iterative proof of Proposition 17.2. -/
def unexplainedWeight (G : TreePathGame) (P : PathStrategy G)
    (assignments : List (NodeAssignment G)) (leaf : G.Leaf) : ℝ :=
  Probability.propIndicator (G.unexplainedBy P assignments leaf)

/-- Weighted success average in Proposition 17.1. -/
def weightedAcceptAverage (G : TreePathGame) (T : TreeStrategy G) (P : PathStrategy G)
    (w : G.Leaf → ℝ) : ℝ := by
  classical
  letI : Fintype G.Position := G.positionFintype
  letI : Fintype G.Leaf := G.leafFintype
  exact Probability.avg fun sample : G.Position × G.Leaf =>
    Probability.propIndicator (G.accepts T P sample.1 sample.2) * w sample.2

theorem weightedAcceptAverage_nonneg (G : TreePathGame)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1) :
    0 ≤ G.weightedAcceptAverage T P w := by
  classical
  unfold weightedAcceptAverage
  exact Probability.avg_nonneg fun sample => by
    by_cases hacc : G.accepts T P sample.1 sample.2
    · exact mul_nonneg (by simp [Probability.propIndicator, hacc]) (hw sample.2).1
    · simp [Probability.propIndicator, hacc]

theorem weightedAcceptAverage_le_one (G : TreePathGame)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1) :
    G.weightedAcceptAverage T P w ≤ 1 := by
  classical
  unfold weightedAcceptAverage
  apply avg_le_const
  intro sample
  by_cases hacc : G.accepts T P sample.1 sample.2
  · simpa [Probability.propIndicator, hacc] using (hw sample.2).2
  · simp [Probability.propIndicator, hacc]

theorem weightedAcceptAverage_mem_unitInterval (G : TreePathGame)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1) :
    0 ≤ G.weightedAcceptAverage T P w ∧ G.weightedAcceptAverage T P w ≤ 1 :=
  ⟨G.weightedAcceptAverage_nonneg T P w hw,
    G.weightedAcceptAverage_le_one T P w hw⟩

/-- Weighted acceptance is bounded by the average leaf weight. -/
theorem weightedAcceptAverage_le_leafWeightAverage (G : TreePathGame)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1) :
    G.weightedAcceptAverage T P w ≤ Probability.avg w := by
  classical
  unfold weightedAcceptAverage
  calc
    Probability.avg (fun sample : G.Position × G.Leaf =>
        Probability.propIndicator (G.accepts T P sample.1 sample.2) * w sample.2)
        =
      Probability.avg (fun sample : G.Leaf × G.Position =>
        Probability.propIndicator (G.accepts T P sample.2 sample.1) * w sample.1) := by
          exact avg_equiv (Equiv.prodComm G.Leaf G.Position) _
    _ =
      Probability.avg (fun leaf : G.Leaf =>
        Probability.avg fun i : G.Position =>
          Probability.propIndicator (G.accepts T P i leaf) * w leaf) := by
          exact avg_prod_eq_avg_avg _
    _ ≤ Probability.avg w := by
          apply avg_le_avg
          intro leaf
          apply avg_le_const
          intro i
          by_cases hacc : G.accepts T P i leaf
          · simp [Probability.propIndicator, hacc]
          · simpa [Probability.propIndicator, hacc] using (hw leaf).1

/-- The weighted accepting contribution of one exposed last-level child. -/
def lastLevelAcceptTerm (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (i : G.Position) (parent : (G.truncateLast hpos).Leaf)
    (child : G.LastBranch hpos) : ℝ :=
  Probability.propIndicator (G.accepts T P i (G.extendParentLeaf hpos parent child)) *
    w (G.extendParentLeaf hpos parent child)

/-- The child average in the last-level expansion of weighted acceptance. -/
def lastLevelAcceptChildAverage (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (i : G.Position) (parent : (G.truncateLast hpos).Leaf) : ℝ := by
  classical
  exact Probability.avg fun child : G.LastBranch hpos =>
    G.lastLevelAcceptTerm hpos T P w i parent child

/-- The parent average in the last-level expansion of weighted acceptance. -/
def lastLevelAcceptParentAverage (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (i : G.Position) : ℝ := by
  classical
  exact Probability.avg fun parent : (G.truncateLast hpos).Leaf =>
    G.lastLevelAcceptChildAverage hpos T P w i parent

/-- The position average for a fixed parent and two last-level children. -/
def lastLevelAcceptPairPositionAverage (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (parent : (G.truncateLast hpos).Leaf)
    (pair : G.LastBranch hpos × G.LastBranch hpos) : ℝ := by
  classical
  exact Probability.avg fun i : G.Position =>
    G.lastLevelAcceptTerm hpos T P w i parent pair.1 *
      G.lastLevelAcceptTerm hpos T P w i parent pair.2

theorem lastLevelAcceptTerm_nonneg (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (i : G.Position) (parent : (G.truncateLast hpos).Leaf)
    (child : G.LastBranch hpos) :
    0 ≤ G.lastLevelAcceptTerm hpos T P w i parent child := by
  by_cases hacc : G.accepts T P i (G.extendParentLeaf hpos parent child)
  · exact mul_nonneg (by simp [Probability.propIndicator, hacc])
      (hw (G.extendParentLeaf hpos parent child)).1
  · simp [lastLevelAcceptTerm, Probability.propIndicator, hacc]

theorem lastLevelAcceptTerm_le_one (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (i : G.Position) (parent : (G.truncateLast hpos).Leaf)
    (child : G.LastBranch hpos) :
    G.lastLevelAcceptTerm hpos T P w i parent child ≤ 1 := by
  by_cases hacc : G.accepts T P i (G.extendParentLeaf hpos parent child)
  · simpa [lastLevelAcceptTerm, Probability.propIndicator, hacc] using
      (hw (G.extendParentLeaf hpos parent child)).2
  · simp [lastLevelAcceptTerm, Probability.propIndicator, hacc]

theorem lastLevelAcceptTerm_mul_le_pairAcceptIndicator
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (i : G.Position) (parent : (G.truncateLast hpos).Leaf)
    (child child' : G.LastBranch hpos) :
    G.lastLevelAcceptTerm hpos T P w i parent child *
        G.lastLevelAcceptTerm hpos T P w i parent child' ≤
      Probability.propIndicator
        (G.accepts T P i (G.extendParentLeaf hpos parent child) ∧
          G.accepts T P i (G.extendParentLeaf hpos parent child')) := by
  let leaf := G.extendParentLeaf hpos parent child
  let leaf' := G.extendParentLeaf hpos parent child'
  by_cases hacc : G.accepts T P i leaf
  · by_cases hacc' : G.accepts T P i leaf'
    · have hw_mul : w leaf * w leaf' ≤ 1 := by
        have hw0 := (hw leaf).1
        have hw1 := (hw leaf).2
        have hw0' := (hw leaf').1
        have hw1' := (hw leaf').2
        nlinarith
      simpa [lastLevelAcceptTerm, Probability.propIndicator, leaf, leaf', hacc, hacc'] using hw_mul
    · simp [lastLevelAcceptTerm, Probability.propIndicator, leaf, leaf', hacc, hacc']
  · simp [lastLevelAcceptTerm, Probability.propIndicator, leaf, hacc]

theorem avg_position_lastLevelAcceptTerm_mul_le_epsilon_of_disagree
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) (child child' : G.LastBranch hpos)
    (hdisagree :
      G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child)) ≠
        G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child'))) :
    Probability.avg (fun i : G.Position =>
        G.lastLevelAcceptTerm hpos T P w i parent child *
          G.lastLevelAcceptTerm hpos T P w i parent child') ≤
      G.epsilon := by
  classical
  calc
    Probability.avg (fun i : G.Position =>
        G.lastLevelAcceptTerm hpos T P w i parent child *
          G.lastLevelAcceptTerm hpos T P w i parent child')
        ≤
      Probability.avg (fun i : G.Position =>
        Probability.propIndicator
          (G.accepts T P i (G.extendParentLeaf hpos parent child) ∧
            G.accepts T P i (G.extendParentLeaf hpos parent child'))) := by
          apply avg_le_avg
          intro i
          exact G.lastLevelAcceptTerm_mul_le_pairAcceptIndicator hpos T P w hw i parent
            child child'
    _ =
      Probability.eventProb (fun i : G.Position =>
        G.accepts T P i (G.extendParentLeaf hpos parent child) ∧
          G.accepts T P i (G.extendParentLeaf hpos parent child')) := by
          rfl
    _ ≤ G.epsilon :=
      G.siblingPair_accepts_disagree_le_epsilon hpos T P parent child child' hdisagree

theorem lastLevelAcceptTerm_mul_le_truncatedIndicator_mul_weights
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (i : G.Position) (parent : (G.truncateLast hpos).Leaf)
    (child child' : G.LastBranch hpos) :
    G.lastLevelAcceptTerm hpos T P w i parent child *
        G.lastLevelAcceptTerm hpos T P w i parent child' ≤
      Probability.propIndicator
          (G.truncatedAnswerAccepts hpos T parent
            (G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))) i) *
        (w (G.extendParentLeaf hpos parent child) *
          w (G.extendParentLeaf hpos parent child')) := by
  let leaf := G.extendParentLeaf hpos parent child
  let leaf' := G.extendParentLeaf hpos parent child'
  let answer := G.restrictPathAnswer hpos (P leaf)
  have hweights_nonneg : 0 ≤ w leaf * w leaf' :=
    mul_nonneg (hw leaf).1 (hw leaf').1
  by_cases hacc : G.accepts T P i leaf
  · by_cases hacc' : G.accepts T P i leaf'
    · have htrunc :
          G.truncatedAnswerAccepts hpos T parent answer i := by
        have hparent : G.parentLeaf hpos leaf = parent := by
          exact G.shape.parentLeaf_extendParentLeaf hpos parent child
        simpa [answer, leaf, hparent] using
          G.accepts_implies_truncatedAnswerAccepts hpos T P i leaf hacc
      simp [lastLevelAcceptTerm, Probability.propIndicator, leaf, leaf', answer, hacc, hacc',
        htrunc]
    · simp [lastLevelAcceptTerm, Probability.propIndicator, leaf, leaf', hacc, hacc']
      by_cases htrunc : G.truncatedAnswerAccepts hpos T parent answer i
      · simpa [leaf, leaf', answer, htrunc] using hweights_nonneg
      · simp [leaf, answer, htrunc]
  · simp [lastLevelAcceptTerm, Probability.propIndicator, leaf, hacc]
    by_cases htrunc : G.truncatedAnswerAccepts hpos T parent answer i
    · simpa [leaf, leaf', answer, htrunc] using hweights_nonneg
    · simp [leaf, answer, htrunc]

theorem avg_position_lastLevelAcceptTerm_mul_le_truncatedAcceptance_mul_weights
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) (child child' : G.LastBranch hpos) :
    Probability.avg (fun i : G.Position =>
        G.lastLevelAcceptTerm hpos T P w i parent child *
          G.lastLevelAcceptTerm hpos T P w i parent child') ≤
      G.truncatedAnswerAcceptanceAverage hpos T parent
          (G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))) *
        (w (G.extendParentLeaf hpos parent child) *
          w (G.extendParentLeaf hpos parent child')) := by
  classical
  let answer :=
    G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))
  calc
    Probability.avg (fun i : G.Position =>
        G.lastLevelAcceptTerm hpos T P w i parent child *
          G.lastLevelAcceptTerm hpos T P w i parent child')
        ≤
      Probability.avg (fun i : G.Position =>
        Probability.propIndicator (G.truncatedAnswerAccepts hpos T parent answer i) *
          (w (G.extendParentLeaf hpos parent child) *
            w (G.extendParentLeaf hpos parent child'))) := by
          apply avg_le_avg
          intro i
          simpa [answer] using
            G.lastLevelAcceptTerm_mul_le_truncatedIndicator_mul_weights
              hpos T P w hw i parent child child'
    _ =
      G.truncatedAnswerAcceptanceAverage hpos T parent answer *
        (w (G.extendParentLeaf hpos parent child) *
          w (G.extendParentLeaf hpos parent child')) := by
          unfold truncatedAnswerAcceptanceAverage
          rw [avg_mul_const]

theorem lastLevelAcceptPairPositionAverage_le_sameAnswerIntegrand_add_epsilon
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) (child child' : G.LastBranch hpos) :
    G.lastLevelAcceptPairPositionAverage hpos T P w parent (child, child') ≤
      (∑ answer : G.TruncatedPathAnswer hpos,
        G.truncatedAnswerAcceptanceAverage hpos T parent answer *
          ((Probability.propIndicator (G.childAnswerMatches hpos P parent child answer) *
              w (G.extendParentLeaf hpos parent child)) *
            (Probability.propIndicator (G.childAnswerMatches hpos P parent child' answer) *
              w (G.extendParentLeaf hpos parent child')))) +
        G.epsilon := by
  classical
  by_cases hagree :
      G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child)) =
        G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child'))
  · have hpair :
        G.lastLevelAcceptPairPositionAverage hpos T P w parent (child, child') ≤
          G.truncatedAnswerAcceptanceAverage hpos T parent
              (G.restrictPathAnswer hpos (P (G.extendParentLeaf hpos parent child))) *
            (w (G.extendParentLeaf hpos parent child) *
              w (G.extendParentLeaf hpos parent child')) := by
      simpa [lastLevelAcceptPairPositionAverage] using
        G.avg_position_lastLevelAcceptTerm_mul_le_truncatedAcceptance_mul_weights
          hpos T P w hw parent child child'
    have hsum :=
      G.sameAnswerPairScoreSum_integrand_eq_of_agree hpos T P w parent child child' hagree
    have heps_nonneg : 0 ≤ G.epsilon := le_of_lt G.epsilon_pos
    linarith
  · have hpair :
        G.lastLevelAcceptPairPositionAverage hpos T P w parent (child, child') ≤
          G.epsilon := by
      simpa [lastLevelAcceptPairPositionAverage] using
        G.avg_position_lastLevelAcceptTerm_mul_le_epsilon_of_disagree
          hpos T P w hw parent child child' hagree
    have hsum :=
      G.sameAnswerPairScoreSum_integrand_eq_zero_of_disagree
        hpos T P w parent child child' hagree
    linarith

theorem avg_child_pair_lastLevelAcceptPairPositionAverage_le_sameAnswerPairScoreSum_add_epsilon
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) :
    Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        G.lastLevelAcceptPairPositionAverage hpos T P w parent pair) ≤
      G.sameAnswerPairScoreSum hpos T P w parent + G.epsilon := by
  classical
  let S : G.LastBranch hpos × G.LastBranch hpos → ℝ :=
    fun pair =>
      ∑ answer : G.TruncatedPathAnswer hpos,
        G.truncatedAnswerAcceptanceAverage hpos T parent answer *
          ((Probability.propIndicator (G.childAnswerMatches hpos P parent pair.1 answer) *
              w (G.extendParentLeaf hpos parent pair.1)) *
            (Probability.propIndicator (G.childAnswerMatches hpos P parent pair.2 answer) *
              w (G.extendParentLeaf hpos parent pair.2)))
  calc
    Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        G.lastLevelAcceptPairPositionAverage hpos T P w parent pair)
        ≤
      Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos => S pair + G.epsilon) := by
          apply avg_le_avg
          intro pair
          rcases pair with ⟨child, child'⟩
          exact G.lastLevelAcceptPairPositionAverage_le_sameAnswerIntegrand_add_epsilon
            hpos T P w hw parent child child'
    _ = Probability.avg S + G.epsilon := by
          exact avg_add_const S G.epsilon
    _ = G.sameAnswerPairScoreSum hpos T P w parent + G.epsilon := by
          rw [G.sameAnswerPairScoreSum_eq_avg_child_pair_sum hpos T P w parent]

theorem avg_child_pair_lastLevelAcceptPairPositionAverage_le_bestParentScore_add_epsilon
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (parent : (G.truncateLast hpos).Leaf) :
    Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        G.lastLevelAcceptPairPositionAverage hpos T P w parent pair) ≤
      G.parentAnswerScore hpos T P w parent
          (G.bestTruncatedPathAnswer hpos T P w parent) +
        G.epsilon := by
  calc
    Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        G.lastLevelAcceptPairPositionAverage hpos T P w parent pair)
        ≤ G.sameAnswerPairScoreSum hpos T P w parent + G.epsilon :=
          G.avg_child_pair_lastLevelAcceptPairPositionAverage_le_sameAnswerPairScoreSum_add_epsilon
            hpos T P w hw parent
    _ ≤
      G.parentAnswerScore hpos T P w parent
          (G.bestTruncatedPathAnswer hpos T P w parent) +
        G.epsilon := by
          have hbest :=
            G.sameAnswerPairScoreSum_le_bestParentScore hpos T P w hw parent
          linarith

/--
The full weighted acceptance average, with the final tree level exposed as a
parent leaf and a last branch.
-/
theorem weightedAcceptAverage_eq_avg_position_parent_child
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ) :
    G.weightedAcceptAverage T P w =
      Probability.avg fun i : G.Position =>
        G.lastLevelAcceptParentAverage hpos T P w i := by
  classical
  let Parent := (G.truncateLast hpos).Leaf
  let Child := G.LastBranch hpos
  let F : G.Position → G.Leaf → ℝ :=
    fun i leaf => Probability.propIndicator (G.accepts T P i leaf) * w leaf
  calc
    G.weightedAcceptAverage T P w =
        Probability.avg (fun sample : G.Position × G.Leaf => F sample.1 sample.2) := by
          rfl
    _ = Probability.avg (fun i : G.Position => Probability.avg fun leaf : G.Leaf => F i leaf) := by
          exact avg_prod_eq_avg_avg _
    _ =
        Probability.avg (fun i : G.Position =>
          Probability.avg (fun sample : Parent × Child =>
            F i (G.extendParentLeaf hpos sample.1 sample.2))) := by
          apply Probability.avg_eq_of_const
          intro i
          exact G.avg_leaf_eq_avg_parent_child hpos (fun leaf : G.Leaf => F i leaf)
    _ =
        Probability.avg (fun i : G.Position =>
          Probability.avg (fun parent : Parent =>
            Probability.avg fun child : Child => F i (G.extendParentLeaf hpos parent child))) := by
          apply Probability.avg_eq_of_const
          intro i
          exact avg_prod_eq_avg_avg _
    _ = Probability.avg (fun i : G.Position =>
        G.lastLevelAcceptParentAverage hpos T P w i) := by
          rfl

/--
The Cauchy/Jensen square step after exposing the last tree level in the proof
of Proposition 17.1.
-/
theorem weightedAcceptAverage_sq_le_avg_lastLevelAcceptChildAverage_sq
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ) :
    G.weightedAcceptAverage T P w ^ (2 : ℕ) ≤
      Probability.avg (fun i : G.Position =>
        Probability.avg fun parent : (G.truncateLast hpos).Leaf =>
          G.lastLevelAcceptChildAverage hpos T P w i parent ^ (2 : ℕ)) := by
  classical
  rw [G.weightedAcceptAverage_eq_avg_position_parent_child hpos T P w]
  calc
    Probability.avg (fun i : G.Position => G.lastLevelAcceptParentAverage hpos T P w i) ^
        (2 : ℕ)
        ≤
      Probability.avg (fun i : G.Position =>
        G.lastLevelAcceptParentAverage hpos T P w i ^ (2 : ℕ)) := by
          exact avg_sq_le_avg_square _
    _ ≤
      Probability.avg (fun i : G.Position =>
        Probability.avg fun parent : (G.truncateLast hpos).Leaf =>
          G.lastLevelAcceptChildAverage hpos T P w i parent ^ (2 : ℕ)) := by
          apply avg_le_avg
          intro i
          simpa [lastLevelAcceptParentAverage] using
            (avg_sq_le_avg_square
              (fun parent : (G.truncateLast hpos).Leaf =>
                G.lastLevelAcceptChildAverage hpos T P w i parent))

/-- Expanding the squared child average as an average over two sibling children. -/
theorem lastLevelAcceptChildAverage_sq_eq_avg_child_pair
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (i : G.Position) (parent : (G.truncateLast hpos).Leaf) :
    G.lastLevelAcceptChildAverage hpos T P w i parent ^ (2 : ℕ) =
      Probability.avg (fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        G.lastLevelAcceptTerm hpos T P w i parent pair.1 *
          G.lastLevelAcceptTerm hpos T P w i parent pair.2) := by
  classical
  unfold lastLevelAcceptChildAverage
  rw [pow_two]
  exact avg_mul_avg_eq_avg_prod _ _

/--
The squared full acceptance is bounded by the average over a position, a
parent leaf, and two independently sampled last-level children.
-/
theorem weightedAcceptAverage_sq_le_avg_position_parent_child_pair
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ) :
    G.weightedAcceptAverage T P w ^ (2 : ℕ) ≤
      Probability.avg (fun i : G.Position =>
        Probability.avg (fun parent : (G.truncateLast hpos).Leaf =>
          Probability.avg fun pair : G.LastBranch hpos × G.LastBranch hpos =>
            G.lastLevelAcceptTerm hpos T P w i parent pair.1 *
              G.lastLevelAcceptTerm hpos T P w i parent pair.2)) := by
  classical
  calc
    G.weightedAcceptAverage T P w ^ (2 : ℕ)
        ≤
      Probability.avg (fun i : G.Position =>
        Probability.avg fun parent : (G.truncateLast hpos).Leaf =>
          G.lastLevelAcceptChildAverage hpos T P w i parent ^ (2 : ℕ)) :=
          G.weightedAcceptAverage_sq_le_avg_lastLevelAcceptChildAverage_sq hpos T P w
    _ =
      Probability.avg (fun i : G.Position =>
        Probability.avg (fun parent : (G.truncateLast hpos).Leaf =>
          Probability.avg fun pair : G.LastBranch hpos × G.LastBranch hpos =>
            G.lastLevelAcceptTerm hpos T P w i parent pair.1 *
              G.lastLevelAcceptTerm hpos T P w i parent pair.2)) := by
          apply Probability.avg_eq_of_const
          intro i
          apply Probability.avg_eq_of_const
          intro parent
          exact G.lastLevelAcceptChildAverage_sq_eq_avg_child_pair hpos T P w i parent

/--
The sibling-pair square bound with the position average moved inside fixed
parent/pair fibers.
-/
theorem weightedAcceptAverage_sq_le_avg_parent_child_pair_position
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ) :
    G.weightedAcceptAverage T P w ^ (2 : ℕ) ≤
      Probability.avg (fun parent : (G.truncateLast hpos).Leaf =>
        Probability.avg fun pair : G.LastBranch hpos × G.LastBranch hpos =>
          G.lastLevelAcceptPairPositionAverage hpos T P w parent pair) := by
  classical
  let Parent := (G.truncateLast hpos).Leaf
  let Pair := G.LastBranch hpos × G.LastBranch hpos
  let F : G.Position → Parent → Pair → ℝ :=
    fun i parent pair =>
      G.lastLevelAcceptTerm hpos T P w i parent pair.1 *
        G.lastLevelAcceptTerm hpos T P w i parent pair.2
  calc
    G.weightedAcceptAverage T P w ^ (2 : ℕ)
        ≤
      Probability.avg (fun i : G.Position =>
        Probability.avg (fun parent : Parent => Probability.avg fun pair : Pair => F i parent pair)) :=
          G.weightedAcceptAverage_sq_le_avg_position_parent_child_pair hpos T P w
    _ = Probability.avg (fun parent : Parent =>
        Probability.avg fun pair : Pair => G.lastLevelAcceptPairPositionAverage hpos T P w parent pair) := by
          calc
            Probability.avg (fun i : G.Position =>
                Probability.avg (fun parent : Parent => Probability.avg fun pair : Pair => F i parent pair))
                =
              Probability.avg (fun parent : Parent =>
                Probability.avg fun i : G.Position => Probability.avg fun pair : Pair => F i parent pair) := by
                  exact avg_avg_comm
                    (fun i : G.Position => fun parent : Parent =>
                      Probability.avg fun pair : Pair => F i parent pair)
            _ = Probability.avg (fun parent : Parent =>
                Probability.avg fun pair : Pair =>
                  G.lastLevelAcceptPairPositionAverage hpos T P w parent pair) := by
                  apply Probability.avg_eq_of_const
                  intro parent
                  calc
                    Probability.avg (fun i : G.Position => Probability.avg fun pair : Pair => F i parent pair)
                        =
                      Probability.avg (fun pair : Pair => Probability.avg fun i : G.Position => F i parent pair) := by
                        exact avg_avg_comm (fun i : G.Position => fun pair : Pair => F i parent pair)
                    _ =
                      Probability.avg (fun pair : Pair =>
                        G.lastLevelAcceptPairPositionAverage hpos T P w parent pair) := by
                        rfl

/--
For the induced truncated prover and weight, the truncated game's weighted
acceptance is the average over parents of the selected parent score.
-/
theorem weightedAcceptAverage_inducedTruncated_eq_avg_parentAnswerScore
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ) :
    (G.truncateLast hpos).weightedAcceptAverage (G.inducedTreeStrategy hpos T)
        (G.inducedTruncatedPathStrategy hpos T P w)
        (G.inducedTruncatedWeight hpos T P w) =
      Probability.avg fun parent : (G.truncateLast hpos).Leaf =>
        G.parentAnswerScore hpos T P w parent
          (G.bestTruncatedPathAnswer hpos T P w parent) := by
  classical
  unfold weightedAcceptAverage parentAnswerScore truncatedAnswerAcceptanceAverage
    inducedTruncatedWeight truncatedWeightForPathStrategy inducedTruncatedPathStrategy
  let Parent := (G.truncateLast hpos).Leaf
  calc
    Probability.avg (fun sample : G.Position × Parent =>
        Probability.propIndicator
            ((G.truncateLast hpos).accepts (G.inducedTreeStrategy hpos T)
              (fun parent => G.bestTruncatedPathAnswer hpos T P w parent)
              sample.1 sample.2) *
          G.childAnswerWeight hpos P w sample.2
            (G.bestTruncatedPathAnswer hpos T P w sample.2))
        =
      Probability.avg (fun sample : Parent × G.Position =>
        Probability.propIndicator
            ((G.truncateLast hpos).accepts (G.inducedTreeStrategy hpos T)
              (fun parent => G.bestTruncatedPathAnswer hpos T P w parent)
              sample.2 sample.1) *
          G.childAnswerWeight hpos P w sample.1
            (G.bestTruncatedPathAnswer hpos T P w sample.1)) := by
          exact avg_equiv (Equiv.prodComm Parent G.Position) _
    _ = Probability.avg (fun parent : Parent =>
        Probability.avg (fun i : G.Position =>
          Probability.propIndicator
              ((G.truncateLast hpos).accepts (G.inducedTreeStrategy hpos T)
                (fun parent => G.bestTruncatedPathAnswer hpos T P w parent)
                i parent) *
            G.childAnswerWeight hpos P w parent
              (G.bestTruncatedPathAnswer hpos T P w parent))) := by
          exact avg_prod_eq_avg_avg _
    _ = Probability.avg (fun parent : Parent =>
        Probability.avg (fun i : G.Position =>
          Probability.propIndicator
            (G.truncatedAnswerAccepts hpos T parent
              (G.bestTruncatedPathAnswer hpos T P w parent) i)) *
          G.childAnswerWeight hpos P w parent
            (G.bestTruncatedPathAnswer hpos T P w parent)) := by
          apply Probability.avg_eq_of_const
          intro parent
          rw [avg_mul_const]
          apply congrArg (fun x : ℝ =>
            x * G.childAnswerWeight hpos P w parent
              (G.bestTruncatedPathAnswer hpos T P w parent))
          apply Probability.avg_eq_of_const
          intro i
          rfl

/--
Paper inequality (3) in Proposition 17.1: the induced truncated strategy has
weighted acceptance at least the square of the original weighted acceptance,
up to the code-distance error `ε`.
-/
theorem weightedAcceptAverage_inducedTruncated_ge_sq_sub_epsilon
    (G : TreePathGame) (hpos : 0 < G.depth)
    (T : G.TreeStrategy) (P : G.PathStrategy) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1) :
    (G.truncateLast hpos).weightedAcceptAverage (G.inducedTreeStrategy hpos T)
        (G.inducedTruncatedPathStrategy hpos T P w)
        (G.inducedTruncatedWeight hpos T P w) ≥
      G.weightedAcceptAverage T P w ^ (2 : ℕ) - G.epsilon := by
  classical
  let Parent := (G.truncateLast hpos).Leaf
  let pairAverage : Parent → ℝ :=
    fun parent =>
      Probability.avg fun pair : G.LastBranch hpos × G.LastBranch hpos =>
        G.lastLevelAcceptPairPositionAverage hpos T P w parent pair
  let bestScore : Parent → ℝ :=
    fun parent =>
      G.parentAnswerScore hpos T P w parent
        (G.bestTruncatedPathAnswer hpos T P w parent)
  have hsq :
      G.weightedAcceptAverage T P w ^ (2 : ℕ) ≤ Probability.avg pairAverage :=
    G.weightedAcceptAverage_sq_le_avg_parent_child_pair_position hpos T P w
  have hparent :
      Probability.avg pairAverage ≤ Probability.avg bestScore + G.epsilon := by
    calc
      Probability.avg pairAverage
          ≤ Probability.avg (fun parent : Parent => bestScore parent + G.epsilon) := by
            apply avg_le_avg
            intro parent
            exact G.avg_child_pair_lastLevelAcceptPairPositionAverage_le_bestParentScore_add_epsilon
              hpos T P w hw parent
      _ = Probability.avg bestScore + G.epsilon := by
            exact avg_add_const bestScore G.epsilon
  have hinduced :
      (G.truncateLast hpos).weightedAcceptAverage (G.inducedTreeStrategy hpos T)
          (G.inducedTruncatedPathStrategy hpos T P w)
          (G.inducedTruncatedWeight hpos T P w) =
        Probability.avg bestScore := by
    exact G.weightedAcceptAverage_inducedTruncated_eq_avg_parentAnswerScore hpos T P w
  linarith

/-- Weighted consistency average in Proposition 17.1. -/
def weightedConsistencyAverage (G : TreePathGame) (P : PathStrategy G)
    (w : G.Leaf → ℝ) (sigma : NodeAssignment G) : ℝ := by
  classical
  letI : Fintype G.Leaf := G.leafFintype
  exact Probability.avg fun leaf : G.Leaf =>
    Probability.propIndicator (G.pathConsistent P leaf sigma) * w leaf

/--
Paper inequality (5) in Proposition 17.1: extending a truncated assignment by
the full path prover's last-level answers loses no weighted consistency mass.
-/
theorem weightedConsistencyAverage_extendAssignment_ge_truncated
    (G : TreePathGame) (hpos : 0 < G.depth)
    (P : G.PathStrategy) (P' : (G.truncateLast hpos).PathStrategy)
    (w : G.Leaf → ℝ) (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (sigma : (G.truncateLast hpos).NodeAssignment) :
    (G.truncateLast hpos).weightedConsistencyAverage P'
        (G.truncatedWeightForPathStrategy hpos P w P') sigma ≤
      G.weightedConsistencyAverage P w (G.extendAssignmentFromPath hpos sigma P) := by
  classical
  unfold weightedConsistencyAverage truncatedWeightForPathStrategy childAnswerWeight
  rw [G.avg_leaf_eq_avg_parent_child hpos]
  rw [avg_prod_eq_avg_avg]
  apply avg_le_avg
  intro parent
  by_cases hparent : (G.truncateLast hpos).pathConsistent P' parent sigma
  · simp [Probability.propIndicator, hparent]
    apply avg_le_avg
    intro child
    by_cases hmatch : G.childAnswerMatches hpos P parent child (P' parent)
    · have hfull :=
        G.pathConsistent_extendAssignmentFromPath_of_childAnswerMatches
          hpos sigma P P' parent child hparent hmatch
      simp [hmatch, hfull]
    · by_cases hfull :
        G.pathConsistent P (G.extendParentLeaf hpos parent child)
          (G.extendAssignmentFromPath hpos sigma P)
      · simp [hmatch, hfull,
          (hw (G.extendParentLeaf hpos parent child)).1]
      · simp [hmatch, hfull]
  · simp [Probability.propIndicator, hparent]
    exact Probability.avg_nonneg fun child => by
      by_cases hfull :
        G.pathConsistent P (G.extendParentLeaf hpos parent child)
          (G.extendAssignmentFromPath hpos sigma P)
      · simpa [Probability.propIndicator, hfull] using
          (hw (G.extendParentLeaf hpos parent child)).1
      · simp [hfull]

/--
Linear error absorption for powers in the Proposition 17.1 induction.  If
`x ≥ t - ε` and both `x` and `t` are probabilities, then raising to any
positive power loses at most one more `ε` per factor.
-/
theorem pow_sub_linear_error_le_pow_of_step
    {t x ε : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 ≤ ε)
    (hstep : t - ε ≤ x) :
    ∀ D : ℕ, 1 ≤ D → t ^ D - (D : ℝ) * ε ≤ x ^ D
  | 0, hD => by omega
  | n + 1, _hD => by
      by_cases hn0 : n = 0
      · subst n
        simpa using hstep
      · have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn0)
        have ih : t ^ n - (n : ℝ) * ε ≤ x ^ n :=
          pow_sub_linear_error_le_pow_of_step ht0 ht1 hx0 hx1 hε0 hstep n hn
        have htail : (n : ℝ) * ε * (t - 1) ≤ 0 := by
          have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hcoef : 0 ≤ (n : ℝ) * ε := mul_nonneg hnnonneg hε0
          have htminus : t - 1 ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos hcoef htminus
        have hdecomp :
            t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * ε =
              t * (t ^ n - (n : ℝ) * ε) - ε + (n : ℝ) * ε * (t - 1) := by
          rw [pow_succ]
          norm_num
          ring
        have h1 :
            t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * ε ≤
              t * (t ^ n - (n : ℝ) * ε) - ε := by
          rw [hdecomp]
          linarith
        have h2 :
            t * (t ^ n - (n : ℝ) * ε) - ε ≤ t * x ^ n - ε := by
          exact sub_le_sub_right (mul_le_mul_of_nonneg_left ih ht0) ε
        have ht_le_xeps : t ≤ x + ε := by linarith
        have hxpow_nonneg : 0 ≤ x ^ n := pow_nonneg hx0 n
        have h3 : t * x ^ n - ε ≤ (x + ε) * x ^ n - ε := by
          exact sub_le_sub_right (mul_le_mul_of_nonneg_right ht_le_xeps hxpow_nonneg) ε
        have hxpow_le_one : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
        have h4 : (x + ε) * x ^ n - ε ≤ x ^ (n + 1) := by
          rw [pow_succ]
          have hεpow : ε * x ^ n ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left hxpow_le_one hε0
          nlinarith
        exact le_trans h1 (le_trans h2 (le_trans h3 h4))

theorem pow_sq_sub_linear_error_le_pow_of_step
    {y x ε : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 ≤ ε)
    (hstep : y ^ (2 : ℕ) - ε ≤ x)
    {D : ℕ} (hD : 1 ≤ D) :
    y ^ (2 * D) - (D : ℝ) * ε ≤ x ^ D := by
  have ht1 : y ^ (2 : ℕ) ≤ 1 := by nlinarith [sq_nonneg y]
  have hmain :=
    pow_sub_linear_error_le_pow_of_step (t := y ^ (2 : ℕ)) (x := x) (ε := ε)
      (sq_nonneg y) ht1 hx0 hx1 hε0 hstep D hD
  simpa [pow_mul] using hmain

/-- The threshold `δ_min = 2 * ε^(1/2^d)` from Proposition 17.2. -/
def deltaMin (G : TreePathGame) : ℝ :=
  2 * Real.rpow G.epsilon (1 / ((2 ^ G.depth : ℕ) : ℝ))

/-- The Tree-Path lower threshold `δ_min` is positive. -/
theorem deltaMin_pos (G : TreePathGame) : 0 < G.deltaMin := by
  have hpow :
      0 < Real.rpow G.epsilon (1 / ((2 ^ G.depth : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos G.epsilon_pos _
  unfold deltaMin
  positivity

/-- The list-size function `l_max(δ) = 2 / δ^(2^d)` from Proposition 17.2. -/
def listMax (G : TreePathGame) (delta : ℝ) : ℝ :=
  2 / delta ^ (2 ^ G.depth : ℕ)

/-- The leaf mass removed by each successful greedy extraction step. -/
def extractionMass (G : TreePathGame) (delta : ℝ) : ℝ :=
  delta ^ (2 ^ G.depth : ℕ) / 2

/-- For `δ ≥ δ_min`, the extraction mass is positive. -/
theorem extractionMass_pos (G : TreePathGame) {δ : ℝ}
    (hδmin : G.deltaMin ≤ δ) :
    0 < G.extractionMass δ := by
  have hδpos : 0 < δ := lt_of_lt_of_le G.deltaMin_pos hδmin
  unfold extractionMass
  positivity

/-- For `δ ≥ δ_min`, the list bound is nonnegative. -/
theorem listMax_nonneg (G : TreePathGame) {δ : ℝ}
    (hδmin : G.deltaMin ≤ δ) :
    0 ≤ G.listMax δ := by
  have hδpos : 0 < δ := lt_of_lt_of_le G.deltaMin_pos hδmin
  unfold listMax
  positivity

/-- `l_max(δ)` is the reciprocal of the per-step extraction mass. -/
theorem listMax_mul_extractionMass_eq_one
    (G : TreePathGame) {δ : ℝ} (hδmin : G.deltaMin ≤ δ) :
    G.listMax δ * G.extractionMass δ = 1 := by
  have hδpos : 0 < δ := lt_of_lt_of_le G.deltaMin_pos hδmin
  have hpow_ne : δ ^ (2 ^ G.depth : ℕ) ≠ 0 := pow_ne_zero _ hδpos.ne'
  unfold listMax extractionMass
  field_simp [hpow_ne]

/--
The threshold condition `δ ≥ 2 * ε^(1/2^d)` implies
`ε ≤ (δ / 2)^(2^d)`.
-/
theorem epsilon_le_half_delta_pow_of_deltaMin_le
    (G : TreePathGame) {δ : ℝ} (hδmin : G.deltaMin ≤ δ) :
    G.epsilon ≤ (δ / 2) ^ (2 ^ G.depth : ℕ) := by
  let D : ℕ := 2 ^ G.depth
  have hDne : D ≠ 0 := by positivity
  have hroot_nonneg : 0 ≤ Real.rpow G.epsilon (1 / (D : ℝ)) := by
    exact le_of_lt (Real.rpow_pos_of_pos G.epsilon_pos _)
  have hroot_le : Real.rpow G.epsilon (1 / (D : ℝ)) ≤ δ / 2 := by
    have hδmin' : 2 * Real.rpow G.epsilon (1 / (D : ℝ)) ≤ δ := by
      simpa [deltaMin, D] using hδmin
    nlinarith
  have hpow := pow_le_pow_left₀ hroot_nonneg hroot_le D
  have hrootpow : (Real.rpow G.epsilon (1 / (D : ℝ))) ^ D = G.epsilon := by
    simpa [one_div] using Real.rpow_inv_natCast_pow
      (x := G.epsilon) (n := D) (le_of_lt G.epsilon_pos) hDne
  rw [hrootpow] at hpow
  simpa [D] using hpow

/--
Numerical absorption used in Proposition 17.2: once the remaining acceptance
is at least `δ ≥ δ_min`, the lower bound from Proposition 17.1 is at least
`δ^(2^d) / 2`.
-/
theorem half_delta_pow_le_success_pow_sub_error
    (G : TreePathGame) {δ success : ℝ}
    (hδmin : G.deltaMin ≤ δ) (hsuccess : δ ≤ success) :
    G.extractionMass δ ≤
      success ^ (2 ^ G.depth : ℕ) -
        (((2 ^ G.depth : ℕ) : ℝ) - 1) * G.epsilon := by
  let D : ℕ := 2 ^ G.depth
  have hDne : D ≠ 0 := by positivity
  have hDone : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hDne
  have hδpos : 0 < δ := lt_of_lt_of_le G.deltaMin_pos hδmin
  have hδnonneg : 0 ≤ δ := le_of_lt hδpos
  have heps_le : G.epsilon ≤ (δ / 2) ^ D := by
    simpa [D] using G.epsilon_le_half_delta_pow_of_deltaMin_le hδmin
  have hfactor_bound : (((D : ℝ) - 1) * (δ / 2) ^ D) ≤ δ ^ D / 2 := by
    have hnat : 2 * (D - 1) ≤ 2 ^ D := by
      calc
        2 * (D - 1) ≤ 2 * D := Nat.mul_le_mul_left 2 (Nat.sub_le D 1)
        _ ≤ 2 ^ D := Nat.mul_le_pow (by decide : 2 ≠ 1) D
    have hfactor : (2 : ℝ) * ((D : ℝ) - 1) ≤ (2 : ℝ) ^ D := by
      have hcast : ((2 * (D - 1) : ℕ) : ℝ) ≤ ((2 ^ D : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hDone] at hcast
      simpa using hcast
    have hδpow : 0 ≤ δ ^ D := pow_nonneg hδnonneg D
    have hpowtwo_pos : 0 < (2 : ℝ) ^ D := pow_pos (by norm_num) D
    have hmul := mul_le_mul_of_nonneg_right hfactor hδpow
    have hdivpow : (δ / 2) ^ D = δ ^ D / (2 : ℝ) ^ D := by
      rw [div_pow]
    rw [hdivpow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hpowtwo_pos.ne']
    nlinarith
  have hcoef_nonneg : 0 ≤ ((D : ℝ) - 1) := by
    exact sub_nonneg.mpr (by exact_mod_cast hDone)
  have herror : (((D : ℝ) - 1) * G.epsilon) ≤ δ ^ D / 2 := by
    have hmul := mul_le_mul_of_nonneg_left heps_le hcoef_nonneg
    exact le_trans hmul hfactor_bound
  have hsuccess_pow : δ ^ D ≤ success ^ D := pow_le_pow_left₀ hδnonneg hsuccess D
  simpa [extractionMass, D] using
    (by nlinarith : δ ^ D / 2 ≤ success ^ D - ((D : ℝ) - 1) * G.epsilon)

/-- The accepted-but-unexplained probability in Proposition 17.2. -/
def unexplainedAcceptProbability (G : TreePathGame)
    (T : TreeStrategy G) (P : PathStrategy G)
    (assignments : List (NodeAssignment G)) : ℝ := by
  classical
  letI : Fintype G.Position := G.positionFintype
  letI : Fintype G.Leaf := G.leafFintype
  exact Probability.eventProb fun sample : G.Position × G.Leaf =>
    G.accepts T P sample.1 sample.2 ∧ G.unexplainedBy P assignments sample.2

/-- The leaf mass that is still unexplained by the current assignment list. -/
def unexplainedLeafProbability (G : TreePathGame) (P : PathStrategy G)
    (assignments : List (NodeAssignment G)) : ℝ := by
  classical
  letI : Fintype G.Leaf := G.leafFintype
  exact Probability.eventProb fun leaf : G.Leaf =>
    G.unexplainedBy P assignments leaf

theorem unexplainedBy_cons_iff (G : TreePathGame) (P : PathStrategy G)
    (assignments : List G.NodeAssignment) (sigma : G.NodeAssignment)
    (leaf : G.Leaf) :
    G.unexplainedBy P (sigma :: assignments) leaf ↔
      ¬ G.pathConsistent P leaf sigma ∧ G.unexplainedBy P assignments leaf := by
  constructor
  · intro h
    constructor
    · exact h sigma (by simp)
    · intro tau htau
      exact h tau (by simp [htau])
  · intro h tau htau
    rcases List.mem_cons.mp htau with rfl | htau
    · exact h.1
    · exact h.2 tau htau

/--
Adding one assignment partitions the previously unexplained leaves into those
explained by the new assignment and those still unexplained.
-/
theorem unexplainedLeafProbability_cons_add_explained
    (G : TreePathGame) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) (sigma : G.NodeAssignment) :
    G.unexplainedLeafProbability P (sigma :: assignments) +
        Probability.eventProb (fun leaf : G.Leaf =>
          G.pathConsistent P leaf sigma ∧ G.unexplainedBy P assignments leaf) =
      G.unexplainedLeafProbability P assignments := by
  classical
  unfold unexplainedLeafProbability Probability.eventProb Probability.avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro leaf _hleaf
  by_cases hU : G.unexplainedBy P assignments leaf
  · by_cases hC : G.pathConsistent P leaf sigma
    · simp [G.unexplainedBy_cons_iff P assignments sigma leaf, hU, hC]
    · simp [G.unexplainedBy_cons_iff P assignments sigma leaf, hU, hC]
  · by_cases hC : G.pathConsistent P leaf sigma
    · simp [G.unexplainedBy_cons_iff P assignments sigma leaf, hU, hC]
    · simp [G.unexplainedBy_cons_iff P assignments sigma leaf, hU, hC]

/-- Unexplained leaf mass is nonnegative. -/
theorem unexplainedLeafProbability_nonneg
    (G : TreePathGame) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) :
    0 ≤ G.unexplainedLeafProbability P assignments := by
  classical
  unfold unexplainedLeafProbability Probability.eventProb Probability.avg
  exact div_nonneg
    (Finset.sum_nonneg fun leaf _hleaf => by
      by_cases hU : G.unexplainedBy P assignments leaf <;> simp [hU])
    (Nat.cast_nonneg _)

/-- Unexplained leaf mass is at most one. -/
theorem unexplainedLeafProbability_le_one
    (G : TreePathGame) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) :
    G.unexplainedLeafProbability P assignments ≤ 1 := by
  classical
  unfold unexplainedLeafProbability Probability.eventProb Probability.avg
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  refine le_trans
    (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _leaf : G.Leaf => (1 : ℝ)) (fun leaf _hleaf => ?_)) ?_
  · by_cases hU : G.unexplainedBy P assignments leaf <;> simp [hU]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- If a new assignment explains mass at least `α`, unexplained mass drops by `α`. -/
theorem unexplainedLeafProbability_cons_le_sub
    (G : TreePathGame) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) (sigma : G.NodeAssignment) {α : ℝ}
    (hexplains :
      Probability.eventProb (fun leaf : G.Leaf =>
        G.pathConsistent P leaf sigma ∧ G.unexplainedBy P assignments leaf) ≥ α) :
    G.unexplainedLeafProbability P (sigma :: assignments) ≤
      G.unexplainedLeafProbability P assignments - α := by
  have hpartition :=
    G.unexplainedLeafProbability_cons_add_explained P assignments sigma
  linarith

/-- The unexplained-list weight is always in the range required by Proposition 17.1. -/
theorem unexplainedWeight_mem_unitInterval (G : TreePathGame) (P : PathStrategy G)
    (assignments : List (NodeAssignment G)) :
    ∀ leaf : G.Leaf,
      0 ≤ G.unexplainedWeight P assignments leaf ∧
        G.unexplainedWeight P assignments leaf ≤ 1 := by
  intro leaf
  by_cases h : G.unexplainedBy P assignments leaf
  · simp [unexplainedWeight, Probability.propIndicator, h]
  · simp [unexplainedWeight, Probability.propIndicator, h]

/--
For the 0/1 unexplained weight, the weighted Tree-Path acceptance average is
exactly the accepted-but-unexplained probability in Proposition 17.2.
-/
theorem weightedAcceptAverage_unexplainedWeight
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) :
    G.weightedAcceptAverage T P (G.unexplainedWeight P assignments) =
      G.unexplainedAcceptProbability T P assignments := by
  classical
  unfold weightedAcceptAverage unexplainedAcceptProbability unexplainedWeight
    Probability.eventProb Probability.avg Probability.propIndicator
  congr 1
  apply Finset.sum_congr rfl
  intro sample _hsample
  by_cases hA : G.accepts T P sample.1 sample.2
  · by_cases hU : G.unexplainedBy P assignments sample.2
    · simp [hA, hU]
    · simp [hA, hU]
  · by_cases hU : G.unexplainedBy P assignments sample.2
    · simp [hA, hU]
    · simp [hA, hU]

/--
For the 0/1 unexplained weight, weighted consistency is the probability that a
leaf is still unexplained and is consistent with the chosen assignment.
-/
theorem weightedConsistencyAverage_unexplainedWeight
    (G : TreePathGame) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) (sigma : G.NodeAssignment) :
    G.weightedConsistencyAverage P (G.unexplainedWeight P assignments) sigma =
      Probability.eventProb fun leaf : G.Leaf =>
        G.pathConsistent P leaf sigma ∧ G.unexplainedBy P assignments leaf := by
  classical
  unfold weightedConsistencyAverage unexplainedWeight Probability.eventProb Probability.avg Probability.propIndicator
  congr 1
  apply Finset.sum_congr rfl
  intro leaf _hleaf
  by_cases hC : G.pathConsistent P leaf sigma
  · by_cases hU : G.unexplainedBy P assignments leaf
    · simp [hC, hU]
    · simp [hC, hU]
  · by_cases hU : G.unexplainedBy P assignments leaf
    · simp [hC, hU]
    · simp [hC, hU]

end TreePathGame

/--
Proposition 17.1 of Moshkovitz–Raz.  For every leaf weight `w` with values in `[0, 1]` and all
Tree-Path strategies `T`, `P`, there is a global tree assignment `σ` with

`weightedConsistencyAverage P w σ ≥ (weightedAcceptAverage T P w)^(2^d) - (2^d - 1) ε`.

The proof is by induction on the depth, deleting the last tree level.
-/
theorem proposition171_treePath_weighted_assignment
    (G : TreePathGame) (w : G.Leaf → ℝ)
    (hw : ∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1)
    (T : G.TreeStrategy) (P : G.PathStrategy) :
    ∃ sigma : G.NodeAssignment,
      G.weightedConsistencyAverage P w sigma ≥
        (G.weightedAcceptAverage T P w) ^ (2 ^ G.depth : ℕ) -
          (((2 ^ G.depth : ℕ) : ℝ) - 1) * G.epsilon := by
  classical
  let Claim : ℕ → Prop := fun n =>
    ∀ (G : TreePathGame), G.depth = n →
      ∀ (w : G.Leaf → ℝ),
        (∀ leaf : G.Leaf, 0 ≤ w leaf ∧ w leaf ≤ 1) →
          ∀ (T : G.TreeStrategy) (P : G.PathStrategy),
            ∃ sigma : G.NodeAssignment,
              G.weightedConsistencyAverage P w sigma ≥
                (G.weightedAcceptAverage T P w) ^ (2 ^ G.depth : ℕ) -
                  (((2 ^ G.depth : ℕ) : ℝ) - 1) * G.epsilon
  have hClaim : ∀ n : ℕ, Claim n := by
    intro n
    induction n with
    | zero =>
        intro G hGdepth w hw T P
        let sigma : G.NodeAssignment := fun node =>
          have hlast : node.1.1 = G.depth := by
            have hle : node.1.1 ≤ G.depth := Nat.le_of_lt_succ node.1.2
            omega
          P (G.finalNodeAsLeaf node hlast) node.1
        have hconsistent : ∀ leaf : G.Leaf, G.pathConsistent P leaf sigma := by
          intro leaf h
          have hlast : h.1 = G.depth := by
            have hle : h.1 ≤ G.depth := Nat.le_of_lt_succ h.2
            omega
          have hfin : h = ⟨G.depth, Nat.lt_succ_self G.depth⟩ := by
            ext
            exact hlast
          subst h
          change
            P (G.finalNodeAsLeaf (G.nodeAt leaf ⟨G.depth, Nat.lt_succ_self G.depth⟩) _)
                ⟨G.depth, Nat.lt_succ_self G.depth⟩ =
              P leaf ⟨G.depth, Nat.lt_succ_self G.depth⟩
          rw [G.finalNodeAsLeaf_nodeAt_last leaf]
        refine ⟨sigma, ?_⟩
        have hcons_eq : G.weightedConsistencyAverage P w sigma = Probability.avg w := by
          unfold TreePathGame.weightedConsistencyAverage
          apply Probability.avg_eq_of_const
          intro leaf
          simp [Probability.propIndicator, hconsistent leaf]
        have haccept_le := G.weightedAcceptAverage_le_leafWeightAverage T P w hw
        rw [hcons_eq]
        simpa [hGdepth] using haccept_le
    | succ n ih =>
        intro G hGdepth w hw T P
        have hpos : 0 < G.depth := by omega
        let G' : TreePathGame := G.truncateLast hpos
        let T' : G'.TreeStrategy := G.inducedTreeStrategy hpos T
        let P' : G'.PathStrategy := G.inducedTruncatedPathStrategy hpos T P w
        let w' : G'.Leaf → ℝ := G.inducedTruncatedWeight hpos T P w
        have hdepth' : G'.depth = n := by
          simp [G', TreePathGame.truncateLast, TreePathGame.depth,
            RegularTreeShape.truncateLast, hGdepth]
        have hw' : ∀ leaf : G'.Leaf, 0 ≤ w' leaf ∧ w' leaf ≤ 1 := by
          simpa [G', w'] using G.inducedTruncatedWeight_mem_unitInterval hpos T P w hw
        rcases ih G' hdepth' w' hw' T' P' with ⟨sigma', hsigma'⟩
        let sigma : G.NodeAssignment := G.extendAssignmentFromPath hpos sigma' P
        refine ⟨sigma, ?_⟩
        have hlift :
            G'.weightedConsistencyAverage P' w' sigma' ≤
              G.weightedConsistencyAverage P w sigma := by
          simpa [G', P', w', sigma] using
            G.weightedConsistencyAverage_extendAssignment_ge_truncated hpos P P' w hw sigma'
        let A : ℝ := G.weightedAcceptAverage T P w
        let A' : ℝ := G'.weightedAcceptAverage T' P' w'
        let D : ℕ := 2 ^ n
        have hD : 1 ≤ D := by
          exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))
        have hA0 : 0 ≤ A := by
          simpa [A] using (G.weightedAcceptAverage_nonneg T P w hw)
        have hA1 : A ≤ 1 := by
          simpa [A] using (G.weightedAcceptAverage_le_one T P w hw)
        have hA'0 : 0 ≤ A' := by
          simpa [A'] using (G'.weightedAcceptAverage_nonneg T' P' w' hw')
        have hA'1 : A' ≤ 1 := by
          simpa [A'] using (G'.weightedAcceptAverage_le_one T' P' w' hw')
        have hstep : A ^ (2 : ℕ) - G.epsilon ≤ A' := by
          simpa [G', T', P', w', A, A'] using
            G.weightedAcceptAverage_inducedTruncated_ge_sq_sub_epsilon hpos T P w hw
        have hpowerr : A ^ (2 * D) - (D : ℝ) * G.epsilon ≤ A' ^ D := by
          exact TreePathGame.pow_sq_sub_linear_error_le_pow_of_step hA0 hA1 hA'0 hA'1
            (le_of_lt G.epsilon_pos) hstep hD
        have hsigmaD :
            G'.weightedConsistencyAverage P' w' sigma' ≥
              A' ^ D - (((D : ℝ) - 1) * G.epsilon) := by
          simpa [G', T', P', w', A', D, hdepth'] using hsigma'
        have htargetD :
            G.weightedConsistencyAverage P w sigma ≥
              A ^ (2 * D) - (((2 * D : ℕ) : ℝ) - 1) * G.epsilon := by
          have hcast : (((2 * D : ℕ) : ℝ) - 1) = 2 * (D : ℝ) - 1 := by
            norm_num [Nat.cast_mul]
          have hnumeric :
              A' ^ D - (((D : ℝ) - 1) * G.epsilon) ≥
                A ^ (2 * D) - (((2 * D : ℕ) : ℝ) - 1) * G.epsilon := by
            rw [hcast]
            nlinarith
          linarith
        have hpowDepth : (2 ^ G.depth : ℕ) = 2 * D := by
          simp [D, hGdepth, pow_succ, Nat.mul_comm]
        simpa [A, D, hpowDepth] using htargetD
  exact hClaim G.depth G rfl w hw T P

/--
One greedy extraction step in Proposition 17.2.  If `η` is at most
`(unexplainedAcceptProbability T P assignments)^(2^d) - (2^d - 1) ε`, then some global
assignment `σ` is consistent with a set of still-unexplained leaves of mass at least `η`.  This
is Proposition 17.1 applied to the 0/1 weight of currently unexplained leaves.
-/
theorem treePath_unexplained_extraction_step_of_lowerBound
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) {η : ℝ}
    (hlower :
      η ≤ (G.unexplainedAcceptProbability T P assignments) ^ (2 ^ G.depth : ℕ) -
        (((2 ^ G.depth : ℕ) : ℝ) - 1) * G.epsilon) :
    ∃ sigma : G.NodeAssignment,
      Probability.eventProb (fun leaf : G.Leaf =>
        G.pathConsistent P leaf sigma ∧ G.unexplainedBy P assignments leaf) ≥ η := by
  classical
  rcases proposition171_treePath_weighted_assignment
      G (G.unexplainedWeight P assignments)
      (G.unexplainedWeight_mem_unitInterval P assignments) T P with
    ⟨sigma, hsigma⟩
  rw [G.weightedConsistencyAverage_unexplainedWeight P assignments sigma] at hsigma
  rw [G.weightedAcceptAverage_unexplainedWeight T P assignments] at hsigma
  exact ⟨sigma, le_trans hlower hsigma⟩

/--
The paper's Step 3(a) in Proposition 17.2: if the currently unexplained
acceptance probability is at least `δ ≥ δ_min`, then some global assignment is consistent with
a set of still-unexplained leaves of mass at least `δ^(2^d) / 2`.
-/
theorem treePath_unexplained_extraction_step
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (assignments : List G.NodeAssignment) {δ : ℝ}
    (hδmin : G.deltaMin ≤ δ)
    (haccept : δ ≤ G.unexplainedAcceptProbability T P assignments) :
    ∃ sigma : G.NodeAssignment,
      Probability.eventProb (fun leaf : G.Leaf =>
        G.pathConsistent P leaf sigma ∧ G.unexplainedBy P assignments leaf) ≥
          δ ^ (2 ^ G.depth : ℕ) / 2 := by
  exact treePath_unexplained_extraction_step_of_lowerBound G T P assignments
    (G.half_delta_pow_le_success_pow_sub_error hδmin haccept)

/-- One step of the greedy list extraction in Proposition 17.2. -/
def treePathGreedyStep
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (δ : ℝ) (hδmin : G.deltaMin ≤ δ)
    (assignments : List G.NodeAssignment) : List G.NodeAssignment :=
  if haccept : δ ≤ G.unexplainedAcceptProbability T P assignments then
    Classical.choose
      (treePath_unexplained_extraction_step G T P assignments hδmin haccept) ::
        assignments
  else
    assignments

/-- The list built by the greedy extraction process after a fixed number of steps. -/
def treePathGreedyAssignments
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (δ : ℝ) (hδmin : G.deltaMin ≤ δ) : ℕ → List G.NodeAssignment
  | 0 => []
  | n + 1 =>
      treePathGreedyStep G T P δ hδmin
        (treePathGreedyAssignments G T P δ hδmin n)

theorem treePathGreedyStep_length_le_succ
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (δ : ℝ) (hδmin : G.deltaMin ≤ δ)
    (assignments : List G.NodeAssignment) :
    (treePathGreedyStep G T P δ hδmin assignments).length ≤
      assignments.length + 1 := by
  unfold treePathGreedyStep
  by_cases haccept : δ ≤ G.unexplainedAcceptProbability T P assignments
  · simp [haccept]
  · simp [haccept]

/-- The greedy process adds at most one assignment per step. -/
theorem treePathGreedyAssignments_length_le
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (δ : ℝ) (hδmin : G.deltaMin ≤ δ) :
    ∀ n : ℕ,
      (treePathGreedyAssignments G T P δ hδmin n).length ≤ n
  | 0 => by simp [treePathGreedyAssignments]
  | n + 1 => by
      calc
        (treePathGreedyAssignments G T P δ hδmin (n + 1)).length
            ≤ (treePathGreedyAssignments G T P δ hδmin n).length + 1 := by
              exact treePathGreedyStep_length_le_succ G T P δ hδmin
                (treePathGreedyAssignments G T P δ hδmin n)
        _ ≤ n + 1 := Nat.add_le_add_right
          (treePathGreedyAssignments_length_le G T P δ hδmin n) 1

/--
If the greedy list is still active after `n` steps, the unexplained leaf mass
has dropped by at least `n * δ^(2^d)/2`.
-/
theorem treePathGreedyAssignments_active_mass_bound
    (G : TreePathGame) (T : G.TreeStrategy) (P : G.PathStrategy)
    (δ : ℝ) (hδmin : G.deltaMin ≤ δ) :
    ∀ n : ℕ,
      δ ≤ G.unexplainedAcceptProbability T P
          (treePathGreedyAssignments G T P δ hδmin n) →
      G.unexplainedLeafProbability P
          (treePathGreedyAssignments G T P δ hδmin n) ≤
        1 - (n : ℝ) * G.extractionMass δ
  | 0, _hactive => by
      simpa using
        (G.unexplainedLeafProbability_le_one P
          (treePathGreedyAssignments G T P δ hδmin 0))
  | n + 1, hactive => by
      let L := treePathGreedyAssignments G T P δ hδmin n
      by_cases hprev : δ ≤ G.unexplainedAcceptProbability T P L
      · have hprev_mass :=
          treePathGreedyAssignments_active_mass_bound G T P δ hδmin n hprev
        let sigma : G.NodeAssignment :=
          Classical.choose
            (treePath_unexplained_extraction_step G T P L hδmin hprev)
        have hsigma :
            Probability.eventProb (fun leaf : G.Leaf =>
              G.pathConsistent P leaf sigma ∧ G.unexplainedBy P L leaf) ≥
              G.extractionMass δ := by
          have hchoose :=
            Classical.choose_spec
              (treePath_unexplained_extraction_step G T P L hδmin hprev)
          simpa [TreePathGame.extractionMass, sigma] using hchoose
        have hstep :
            treePathGreedyAssignments G T P δ hδmin (n + 1) =
              sigma :: L := by
          simp [treePathGreedyAssignments, treePathGreedyStep, hprev, L, sigma]
        have hdrop :
            G.unexplainedLeafProbability P (sigma :: L) ≤
              G.unexplainedLeafProbability P L - G.extractionMass δ :=
          G.unexplainedLeafProbability_cons_le_sub P L sigma hsigma
        rw [hstep]
        calc
          G.unexplainedLeafProbability P (sigma :: L)
              ≤ G.unexplainedLeafProbability P L - G.extractionMass δ := hdrop
          _ ≤ (1 - (n : ℝ) * G.extractionMass δ) - G.extractionMass δ := by
              linarith
          _ = 1 - ((n + 1 : ℕ) : ℝ) * G.extractionMass δ := by
              rw [Nat.cast_add, Nat.cast_one]
              ring
      · have hstep :
            treePathGreedyAssignments G T P δ hδmin (n + 1) = L := by
          simp [treePathGreedyAssignments, treePathGreedyStep, hprev, L]
        rw [hstep] at hactive
        exact (hprev hactive).elim

/--
Proposition 17.2 of Moshkovitz–Raz.  For every `δ` with `2 * ε^(1/2^d) ≤ δ < 1`, every
pair of Tree-Path prover strategies has a list of at most `2 / δ^(2^d)`
assignments such that the probability of an accepted path answer explained by none of them is
less than `δ`.
-/
theorem proposition172_treePath_list_extraction
    (G : TreePathGame) {delta : ℝ}
    (hdelta : G.deltaMin ≤ delta) (_hdelta_lt_one : delta < 1)
    (T : G.TreeStrategy) (P : G.PathStrategy) :
    ∃ assignments : List G.NodeAssignment,
      (assignments.length : ℝ) ≤ G.listMax delta ∧
        G.unexplainedAcceptProbability T P assignments < delta := by
  classical
  let N : ℕ := Nat.floor (G.listMax delta)
  let assignments := treePathGreedyAssignments G T P delta hdelta N
  refine ⟨assignments, ?_, ?_⟩
  · have hlen_nat :
        assignments.length ≤ N := by
      simpa [assignments] using
        treePathGreedyAssignments_length_le G T P delta hdelta N
    have hfloor_le : (N : ℝ) ≤ G.listMax delta := by
      simpa [N] using Nat.floor_le (G.listMax_nonneg hdelta)
    exact le_trans (by exact_mod_cast hlen_nat) hfloor_le
  · by_contra hnot
    have hactive :
        delta ≤ G.unexplainedAcceptProbability T P assignments :=
      le_of_not_gt hnot
    have hmassN :
        G.unexplainedLeafProbability P assignments ≤
          1 - (N : ℝ) * G.extractionMass delta := by
      simpa [assignments] using
        treePathGreedyAssignments_active_mass_bound G T P delta hdelta N hactive
    let sigma : G.NodeAssignment :=
      Classical.choose
        (treePath_unexplained_extraction_step G T P assignments hdelta hactive)
    have hsigma :
        Probability.eventProb (fun leaf : G.Leaf =>
          G.pathConsistent P leaf sigma ∧ G.unexplainedBy P assignments leaf) ≥
          G.extractionMass delta := by
      have hchoose :=
        Classical.choose_spec
          (treePath_unexplained_extraction_step G T P assignments hdelta hactive)
      simpa [TreePathGame.extractionMass, sigma] using hchoose
    have hnext_nonneg :
        0 ≤ G.unexplainedLeafProbability P (sigma :: assignments) :=
      G.unexplainedLeafProbability_nonneg P (sigma :: assignments)
    have hdrop :
        G.unexplainedLeafProbability P (sigma :: assignments) ≤
          G.unexplainedLeafProbability P assignments - G.extractionMass delta :=
      G.unexplainedLeafProbability_cons_le_sub P assignments sigma hsigma
    have hnext_bound :
        G.unexplainedLeafProbability P (sigma :: assignments) ≤
          1 - ((N : ℝ) + 1) * G.extractionMass delta := by
      calc
        G.unexplainedLeafProbability P (sigma :: assignments)
            ≤ G.unexplainedLeafProbability P assignments -
                G.extractionMass delta := hdrop
        _ ≤ (1 - (N : ℝ) * G.extractionMass delta) -
              G.extractionMass delta := by
            linarith
        _ = 1 - ((N : ℝ) + 1) * G.extractionMass delta := by
            ring
    have hfloor_lt : G.listMax delta < (N : ℝ) + 1 := by
      simpa [N] using Nat.lt_floor_add_one (G.listMax delta)
    have hmass_pos : 0 < G.extractionMass delta :=
      G.extractionMass_pos hdelta
    have htoo_many : 1 < ((N : ℝ) + 1) * G.extractionMass delta := by
      have hmul := mul_lt_mul_of_pos_right hfloor_lt hmass_pos
      rw [G.listMax_mul_extractionMass_eq_one hdelta] at hmul
      exact hmul
    nlinarith

end

end
end PCP.MRTwoQuery
