import Hardness.FourToOne.Outer.TripledSet
import Probability.FDist.Pi.Coordinatewise

/-!
# The block decomposition of `𝓔(H,k)`, `Thin_β` and `𝒥_out` (Remark 4.17)

Remark 4.17 of Fei, Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness*
(ECCC TR26-179), asserts that `Game1a[H,k,q₁,q₂,r,β]` is the `k`-fold parallel repetition of
`Game1a[H,1,q₁,q₂,r,β]`.  The two games do not have *equal* question and answer spaces: the
`k`-fold game lives over the ambient `𝔽₂^{[k] × 𝒱(H)}` while the repetition of the one-copy game
lives over `Fin k → 𝔽₂^{[1] × 𝒱(H)}`.  So the statement is a relabelling
(`Games.Game.relabel`) along the four equivalences defined here, together with the
statement that the question *distribution* factorizes.

This file provides the block dictionary and the factorization of each of the three layers of
Definition 4.5:

* `blockVecEquiv`, `blockSetEquiv`, `blockEdgeEquiv`, `blockAdviceEquiv`: the equivalences;
* `pi_thin_eq`: `Thin_β(E)` is the product over the triples of the one-triple thinnings;
* `pi_uniformCoord_eq`: a uniform vector of `𝔽₂^{E'}` is the product over the copies of uniform
  vectors of the `𝔽₂^{E' ∩ ([c] × 𝒱(H))}`;
* `pi_iid_uniformCoord_eq`: the same for a tuple of `q` such vectors.

Everything here is stated in the ambient-space convention of Remark 4.6: a subset is a `Finset` of
the ambient index type and restriction is `coordProj`.
-/

namespace Hardness.FourToOne.Outer

open scoped BigOperators
open Probability

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The block dictionary -/

/-- The fibre of a subset of `[k] × 𝒱(H)` over the `c`-th copy, transported to `[1] × 𝒱(H)`. -/
def blockFinset {k : ℕ} (S : Finset (VertexIndex V k)) (c : Fin k) :
    Finset (VertexIndex V 1) :=
  (S.filter (fun z => z.1 = c)).image (fun z => ((0 : Fin 1), z.2))

@[simp] theorem mem_blockFinset {k : ℕ} (S : Finset (VertexIndex V k)) (c : Fin k)
    (p : VertexIndex V 1) : p ∈ blockFinset S c ↔ (c, p.2) ∈ S := by
  classical
  unfold blockFinset
  constructor
  · intro h
    obtain ⟨z, hz, hzp⟩ := Finset.mem_image.1 h
    obtain ⟨hzS, hz1⟩ := Finset.mem_filter.1 hz
    have h2 : z.2 = p.2 := congrArg Prod.snd hzp
    have : (c, p.2) = z := by
      refine Prod.ext ?_ ?_
      · exact hz1.symm
      · exact h2.symm
    rw [this]
    exact hzS
  · intro h
    refine Finset.mem_image.2 ⟨(c, p.2), Finset.mem_filter.2 ⟨h, rfl⟩, ?_⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl

/-- Reassembling the fibres of a subset of `[k] × 𝒱(H)`. -/
def unblockFinset {k : ℕ} (F : Fin k → Finset (VertexIndex V 1)) :
    Finset (VertexIndex V k) :=
  Finset.univ.biUnion fun c => (F c).image fun p => (c, p.2)

@[simp] theorem mem_unblockFinset {k : ℕ} (F : Fin k → Finset (VertexIndex V 1))
    (z : VertexIndex V k) : z ∈ unblockFinset F ↔ ((0 : Fin 1), z.2) ∈ F z.1 := by
  classical
  unfold unblockFinset
  constructor
  · intro h
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 h
    obtain ⟨p, hp, hpz⟩ := Finset.mem_image.1 hc
    have h1 : c = z.1 := congrArg Prod.fst hpz
    have h2 : p.2 = z.2 := congrArg Prod.snd hpz
    subst h1
    have : ((0 : Fin 1), z.2) = p := Prod.ext (Subsingleton.elim _ _) h2.symm
    rw [this]
    exact hp
  · intro h
    refine Finset.mem_biUnion.2 ⟨z.1, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.2 ⟨((0 : Fin 1), z.2), h, rfl⟩

/-- **The block dictionary for subsets.**  A subset of `[k] × 𝒱(H)` is exactly a `k`-tuple of
subsets of `[1] × 𝒱(H)`. -/
def blockSetEquiv (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Finset (VertexIndex V k) ≃ (Fin k → Finset (VertexIndex V 1)) where
  toFun := blockFinset
  invFun := unblockFinset
  left_inv S := by
    ext z
    rw [mem_unblockFinset, mem_blockFinset]
  right_inv F := by
    funext c
    ext p
    rw [mem_blockFinset, mem_unblockFinset]
    have : ((0 : Fin 1), p.2) = p := Prod.ext (Subsingleton.elim _ _) rfl
    rw [this]

@[simp] theorem blockSetEquiv_apply {k : ℕ} (S : Finset (VertexIndex V k)) (c : Fin k) :
    blockSetEquiv V k S c = blockFinset S c := rfl

/-- **The block dictionary for vectors.**  `𝔽₂^{[k] × 𝒱(H)}` is a `k`-fold product of
`𝔽₂^{[1] × 𝒱(H)}`. -/
def blockVecEquiv (V : Type*) [Fintype V] (k : ℕ) :
    F2Vec (VertexIndex V k) ≃ (Fin k → F2Vec (VertexIndex V 1)) where
  toFun x := fun c p => x (c, p.2)
  invFun f := fun z => f z.1 ((0 : Fin 1), z.2)
  left_inv x := rfl
  right_inv f := by
    funext c p
    have hp : ((0 : Fin 1), p.2) = p := Prod.ext (Subsingleton.elim _ _) rfl
    show f c ((0 : Fin 1), p.2) = f c p
    rw [hp]

@[simp] theorem blockVecEquiv_apply (k : ℕ) (x : F2Vec (VertexIndex V k)) (c : Fin k)
    (p : VertexIndex V 1) : blockVecEquiv V k x c p = x (c, p.2) := rfl

/-- The block dictionary for an advice tuple: `q` ambient vectors are a `k`-tuple of `q`
vectors, one tuple per copy. -/
def blockAdviceEquiv (V : Type*) [Fintype V] (k q : ℕ) :
    (Fin q → F2Vec (VertexIndex V k)) ≃ (Fin k → Fin q → F2Vec (VertexIndex V 1)) where
  toFun a := fun c t => blockVecEquiv V k (a t) c
  invFun f := fun t => (blockVecEquiv V k).symm fun c => f c t
  left_inv a := by
    funext t
    exact (blockVecEquiv V k).symm_apply_apply (a t)
  right_inv f := by
    funext c t
    exact congrFun ((blockVecEquiv V k).apply_symm_apply fun c' => f c' t) c

@[simp] theorem blockAdviceEquiv_apply (k q : ℕ) (a : Fin q → F2Vec (VertexIndex V k))
    (c : Fin k) (t : Fin q) :
    blockAdviceEquiv V k q a c t = blockVecEquiv V k (a t) c := rfl

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- The block dictionary for `𝓔(H,k)` (Definition 4.2): a choice of one edge from each of the `k`
copies *is* a `k`-tuple of choices from one copy. -/
def blockEdgeEquiv (H : Hypergraph3 W) (k : ℕ) :
    EdgeChoice H k ≃ (Fin k → EdgeChoice H 1) where
  toFun E := fun c _ => E c
  invFun F := fun c => F c 0
  left_inv E := rfl
  right_inv F := by
    funext c i
    have hi : (0 : Fin 1) = i := Subsingleton.elim _ _
    show F c 0 = F c i
    rw [hi]

@[simp] theorem blockEdgeEquiv_apply (H : Hypergraph3 W) (k : ℕ) (E : EdgeChoice H k)
    (c : Fin k) (i : Fin 1) : blockEdgeEquiv H k E c i = E c := rfl

/-! ## The block decomposition of the coordinate projection -/

theorem blockVecEquiv_coordProj {k : ℕ} (S : Finset (VertexIndex V k))
    (x : F2Vec (VertexIndex V k)) (c : Fin k) :
    blockVecEquiv V k (coordProj S x) c = coordProj (blockFinset S c) (blockVecEquiv V k x c) := by
  classical
  funext p
  rw [blockVecEquiv_apply, coordProj_apply, coordProj_apply]
  by_cases h : (c, p.2) ∈ S
  · rw [if_pos h, if_pos ((mem_blockFinset S c p).2 h), blockVecEquiv_apply]
  · rw [if_neg h, if_neg (fun hh => h ((mem_blockFinset S c p).1 hh))]

/-! ## The block decomposition of `Thin_β` (Definition 4.4) -/

section Thin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indices of a triple kept by a single thinning choice (Definition 4.4):
all three when the choice is `none`, and just `j` when it is `some j`. -/
def keptIdx (o : Option (Fin 3)) : Finset (Fin 3) :=
  match o with
  | none => Finset.univ
  | some j => {j}

theorem thinSet_eq_biUnion_image (E : Tripled ι) (f : Fin E.numTriples → Option (Fin 3)) :
    thinSet E f = Finset.univ.biUnion fun i => (keptIdx (f i)).image (E.vert i) := by
  classical
  refine Finset.biUnion_congr rfl ?_
  intro i _
  cases hf : f i with
  | none => simp [hf, keptIdx, Tripled.triple]
  | some j => simp [hf, keptIdx]

theorem mem_thinSet_iff (E : Tripled ι) (f : Fin E.numTriples → Option (Fin 3)) (v : ι) :
    v ∈ thinSet E f ↔ ∃ i, ∃ j ∈ keptIdx (f i), E.vert i j = v := by
  classical
  rw [thinSet_eq_biUnion_image]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

end Thin

/-- **The block decomposition of a thinning (Definition 4.4).**  The fibre over the `c`-th copy of
the set kept by the choices `f` is exactly the set kept inside the `c`-th triple. -/
theorem blockFinset_thinSet {H : Hypergraph3 W} {k : ℕ} (E : EdgeChoice H k)
    (f : Fin (tripledOf E).numTriples → Option (Fin 3)) (c : Fin k) :
    blockFinset (thinSet (tripledOf E) f) c
      = thinSet (tripledOf (blockEdgeEquiv H k E c)) (fun _ => f c) := by
  classical
  have hone : (0 : ℕ) < (tripledOf (blockEdgeEquiv H k E c)).numTriples := Nat.zero_lt_one
  set i0 : Fin (tripledOf (blockEdgeEquiv H k E c)).numTriples := ⟨0, hone⟩ with hi0
  ext p
  rw [mem_blockFinset, mem_thinSet_iff, mem_thinSet_iff]
  constructor
  · rintro ⟨i, j, hj, hij⟩
    have hi : i = c := congrArg Prod.fst hij
    subst hi
    have hp2 : tripleEnum (E i).1 (H.card_eq_three _ (E i).2) j = p.2 := congrArg Prod.snd hij
    refine ⟨i0, j, hj, ?_⟩
    refine Prod.ext ?_ ?_
    · exact Subsingleton.elim _ _
    · exact hp2
  · rintro ⟨i, j, hj, hij⟩
    have hp2 : tripleEnum (E c).1 (H.card_eq_three _ (E c).2) j = p.2 := congrArg Prod.snd hij
    exact ⟨c, j, hj, Prod.ext rfl hp2⟩

/-! ## The block decomposition of the outer distributions (Definitions 4.4 and 4.5) -/

/-- **Remark 4.17, thinning layer.**  `Thin_β(E)` for `E ∈ 𝓔(H,k)` is the product over the `k`
copies of the one-triple thinnings. -/
theorem pi_thin_eq {H : Hypergraph3 W} {k : ℕ} (β : NNReal) (hβ : β ≤ 1) (E : EdgeChoice H k) :
    FDist.pi (fun c : Fin k => thin β hβ (tripledOf (blockEdgeEquiv H k E c)))
      = (thin β hβ (tripledOf E)).map (blockSetEquiv W k) := by
  classical
  have hone : ∀ c : Fin k,
      thin β hβ (tripledOf (blockEdgeEquiv H k E c))
        = (thinChoice β hβ).map
            (fun o => thinSet (tripledOf (blockEdgeEquiv H k E c)) (fun _ => o)) := by
    intro c
    have h : thin β hβ (tripledOf (blockEdgeEquiv H k E c))
        = (FDist.iid (thinChoice β hβ) 1).map
            (fun g : Fin 1 → Option (Fin 3) =>
              thinSet (tripledOf (blockEdgeEquiv H k E c)) g) := rfl
    rw [h, FDist.iid_one, FDist.map_map]
    rfl
  have hk : thin β hβ (tripledOf E)
      = (FDist.iid (thinChoice β hβ) k).map
          (fun f : Fin k → Option (Fin 3) => thinSet (tripledOf E) f) := rfl
  calc FDist.pi (fun c : Fin k => thin β hβ (tripledOf (blockEdgeEquiv H k E c)))
      = FDist.pi (fun c : Fin k => (thinChoice β hβ).map
          (fun o => thinSet (tripledOf (blockEdgeEquiv H k E c)) (fun _ => o))) :=
        congrArg FDist.pi (funext hone)
    _ = (FDist.pi (fun _ : Fin k => thinChoice β hβ)).map
          (fun f c => thinSet (tripledOf (blockEdgeEquiv H k E c)) (fun _ => f c)) :=
        (FDist.pi_map_pi _ _).symm
    _ = (FDist.iid (thinChoice β hβ) k).map
          (fun f c => thinSet (tripledOf (blockEdgeEquiv H k E c)) (fun _ => f c)) := by
        rw [FDist.iid_eq_pi]
    _ = ((FDist.iid (thinChoice β hβ) k).map
          (fun f : Fin k → Option (Fin 3) => thinSet (tripledOf E) f)).map
          (blockSetEquiv W k) := by
        rw [FDist.map_map]
        congr 1
        funext f
        funext c
        exact (blockFinset_thinSet E f c).symm
    _ = (thin β hβ (tripledOf E)).map (blockSetEquiv W k) := by rw [hk]

/-- **Remark 4.17, single-vector layer.**  A uniform vector of `𝔽₂^{E'}` inside the ambient
`𝔽₂^{[k] × 𝒱(H)}` is the product over the `k` copies of uniform vectors of the fibres. -/
theorem pi_uniformCoord_eq {k : ℕ} (S : Finset (VertexIndex V k)) :
    FDist.pi (fun c : Fin k => uniformCoord (blockFinset S c))
      = (uniformCoord S).map (blockVecEquiv V k) := by
  classical
  have huni : (FDist.uniform (F2Vec (VertexIndex V k))).map (blockVecEquiv V k)
      = FDist.pi (fun _ : Fin k => FDist.uniform (F2Vec (VertexIndex V 1))) := by
    rw [FDist.pi_uniform]
    exact FDist.uniform_map_equiv (blockVecEquiv V k)
  calc FDist.pi (fun c : Fin k => uniformCoord (blockFinset S c))
      = FDist.pi (fun c : Fin k =>
          (FDist.uniform (F2Vec (VertexIndex V 1))).map (coordProj (blockFinset S c))) := rfl
    _ = (FDist.pi (fun _ : Fin k => FDist.uniform (F2Vec (VertexIndex V 1)))).map
          (fun y c => coordProj (blockFinset S c) (y c)) := (FDist.pi_map_pi _ _).symm
    _ = ((FDist.uniform (F2Vec (VertexIndex V k))).map (blockVecEquiv V k)).map
          (fun y c => coordProj (blockFinset S c) (y c)) := by rw [huni]
    _ = (FDist.uniform (F2Vec (VertexIndex V k))).map
          (fun x c => coordProj (blockFinset S c) (blockVecEquiv V k x c)) :=
        FDist.map_map _ _ _
    _ = (FDist.uniform (F2Vec (VertexIndex V k))).map
          (fun x => blockVecEquiv V k (coordProj S x)) := by
        congr 1
        funext x
        funext c
        exact (blockVecEquiv_coordProj S x c).symm
    _ = (uniformCoord S).map (blockVecEquiv V k) := (FDist.map_map _ _ _).symm

/-- **Remark 4.17, advice layer.**  A tuple of `q` independent uniform vectors of `𝔽₂^{E'}` is the
product over the `k` copies of the corresponding tuples for the fibres. -/
theorem pi_iid_uniformCoord_eq {k : ℕ} (q : ℕ) (S : Finset (VertexIndex V k)) :
    FDist.pi (fun c : Fin k => FDist.iid (uniformCoord (blockFinset S c)) q)
      = (FDist.iid (uniformCoord S) q).map (blockAdviceEquiv V k q) := by
  classical
  set swapF : (Fin k → Fin q → F2Vec (VertexIndex V 1))
      → (Fin q → Fin k → F2Vec (VertexIndex V 1)) := fun f t c => f c t with hswapF
  set swapB : (Fin q → Fin k → F2Vec (VertexIndex V 1))
      → (Fin k → Fin q → F2Vec (VertexIndex V 1)) := fun g c t => g t c with hswapB
  have hleft : FDist.pi (fun c : Fin k => FDist.iid (uniformCoord (blockFinset S c)) q)
      = FDist.pi (fun c : Fin k =>
          FDist.pi (fun _ : Fin q => uniformCoord (blockFinset S c))) :=
    congrArg FDist.pi (funext fun c => FDist.iid_eq_pi _ _)
  have hswap := FDist.pi_swap (ι := Fin k) (ι' := Fin q)
    (fun (c : Fin k) (_ : Fin q) => uniformCoord (blockFinset S c))
  have hright : FDist.pi (fun _ : Fin q =>
        FDist.pi (fun c : Fin k => uniformCoord (blockFinset S c)))
      = (FDist.iid (uniformCoord S) q).map
          (fun (g : Fin q → F2Vec (VertexIndex V k)) (t : Fin q) =>
            blockVecEquiv V k (g t)) := by
    rw [congrArg FDist.pi (funext fun _ : Fin q => pi_uniformCoord_eq S),
      ← FDist.pi_map_pi (fun _ : Fin q => uniformCoord S)
        (fun _ : Fin q => (blockVecEquiv V k : F2Vec (VertexIndex V k) → _)),
      FDist.iid_eq_pi]
  have key : (FDist.pi (fun c : Fin k => FDist.iid (uniformCoord (blockFinset S c)) q)).map swapF
      = (FDist.iid (uniformCoord S) q).map
          (fun (g : Fin q → F2Vec (VertexIndex V k)) (t : Fin q) =>
            blockVecEquiv V k (g t)) := by
    rw [hleft, hswapF, hswap, hright]
  refine (FDist.map_eq_of_map_left_inv _ _ swapF swapB (fun _ => rfl) key).trans ?_
  rw [FDist.map_map]
  rfl

end

end Hardness.FourToOne.Outer
