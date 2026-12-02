import PCP.HarshaSudan.GapPCS.PolynomialEvolution

/-!
# Finite-set interpolation and binary coordinate reindexing

This file provides the interpolation and reindexing needed to run Harsha--Sudan's Lemma 4
reduction over a set injection instead of a subfield embedding.  Appendix B transports the routing
field into the evaluation field as a subfield.  Here `j : H ↪ F` is only an injection of finite
sets.  A source coordinate is unfolded into binary basis coordinates, a characteristic-two linear
map can act on those coordinates, and the result is folded back to the injected grid.  At no point
is `j` used as a ring map.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

noncomputable section

namespace SetInjectionReindex

/-! ## Interpolation on the image of a finite-set injection -/

section ImageGrid

variable {H F : Type*} [Fintype H] [Field F] [DecidableEq F]

/-- The image grid of a finite-set injection. -/
def imageGrid (j : H ↪ F) : Finset F :=
  Finset.image j Finset.univ

theorem mem_imageGrid (j : H ↪ F) (a : H) : j a ∈ imageGrid j := by
  simp [imageGrid]

@[simp] theorem card_imageGrid (j : H ↪ F) : (imageGrid j).card = Fintype.card H := by
  rw [imageGrid, Finset.card_image_of_injective _ j.injective, Finset.card_univ]

/-- The source type is equivalent to its injected image grid. -/
def imageGridEquiv (j : H ↪ F) : H ≃ {x // x ∈ imageGrid j} :=
  Equiv.ofBijective (fun a => ⟨j a, mem_imageGrid j a⟩)
    ⟨fun a b h => j.injective (Subtype.ext_iff.mp h), fun x => by
      rcases x with ⟨x, hx⟩
      simp only [imageGrid, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a, rfl⟩⟩

@[simp] theorem imageGridEquiv_apply (j : H ↪ F) (a : H) :
    ((imageGridEquiv j a : {x // x ∈ imageGrid j}) : F) = j a := rfl

/-- Lagrange extension from the grid `j(H)^m`, requiring no algebraic structure on `j`. -/
def imageGridExtend {m : ℕ} (j : H ↪ F) (f : (Fin m → H) → F) :
    MvPolynomial (Fin m) F :=
  DHK.ReedMuller.LDE.gridInterpolation (imageGrid j)
    (fun x : DHK.ReedMuller.LDE.GridPoint (imageGrid j) m =>
      f (fun i => (imageGridEquiv j).symm (x i)))

@[simp] theorem eval_imageGridExtend {m : ℕ} (j : H ↪ F)
    (f : (Fin m → H) → F) (y : Fin m → H) :
    MvPolynomial.eval (fun i => j (y i)) (imageGridExtend j f) = f y := by
  let y' : DHK.ReedMuller.LDE.GridPoint (imageGrid j) m :=
    fun i => ⟨j (y i), mem_imageGrid j (y i)⟩
  have hy : (fun i => j (y i)) = y'.val := rfl
  rw [imageGridExtend, hy, DHK.ReedMuller.LDE.eval_gridInterpolation]
  congr 1
  funext i
  exact (imageGridEquiv j).symm_apply_apply (y i)

theorem totalDegree_imageGridExtend_le {m : ℕ} (j : H ↪ F)
    (f : (Fin m → H) → F) :
    (imageGridExtend j f).totalDegree ≤ m * (Fintype.card H - 1) := by
  change (DHK.ReedMuller.LDE.gridInterpolation (imageGrid j)
      (fun x : DHK.ReedMuller.LDE.GridPoint (imageGrid j) m =>
        f (fun i => (imageGridEquiv j).symm (x i)))).totalDegree ≤ _
  rw [← card_imageGrid j]
  exact DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le _ _

end ImageGrid

/-! ## Substitution of a reusable binary workspace -/

section Workspace

variable {F : Type*} [Field F] {σ : Type*} [DecidableEq σ] {e : ℕ}

/-- Substitute one variable by a constant, for an arbitrary finite variable type. -/
def substVar (i : σ) (c : F) (p : MvPolynomial σ F) : MvPolynomial σ F :=
  MvPolynomial.bind₁ (Function.update MvPolynomial.X i (MvPolynomial.C c)) p

@[simp] theorem eval_substVar (i : σ) (c : F) (p : MvPolynomial σ F) (x : σ → F) :
    MvPolynomial.eval x (substVar i c p) = MvPolynomial.eval (Function.update x i c) p := by
  have hfun : (fun j => MvPolynomial.eval x
      (Function.update (MvPolynomial.X : σ → MvPolynomial σ F) i (MvPolynomial.C c) j)) =
      Function.update x i c := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [substVar, eval_bind₁', hfun]

theorem totalDegree_substVar_le (i : σ) (c : F) (p : MvPolynomial σ F) :
    (substVar i c p).totalDegree ≤ p.totalDegree := by
  classical
  have hcoord : ∀ j : σ,
      (Function.update (MvPolynomial.X : σ → MvPolynomial σ F) i
        (MvPolynomial.C c) j).totalDegree ≤ 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [Function.update_of_ne hj]
      rw [MvPolynomial.X]
      simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : F)
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := σ) (τ := σ)
    (Function.update (MvPolynomial.X : σ → MvPolynomial σ F) i (MvPolynomial.C c))
    (D := 1) hcoord p
  rw [MvPolynomial.aeval_eq_bind₁] at h
  simpa [substVar] using h

/-- Set every coordinate in the right-hand binary workspace to the supplied constants. -/
def substRight (v : Fin e → F) (p : MvPolynomial (σ ⊕ Fin e) F) :
    MvPolynomial (σ ⊕ Fin e) F :=
  MvPolynomial.bind₁
    (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
      (fun k => MvPolynomial.C (v k))) p

theorem eval_substRight (v : Fin e → F) (p : MvPolynomial (σ ⊕ Fin e) F)
    (x : σ ⊕ Fin e → F) :
    MvPolynomial.eval x (substRight v p) =
      MvPolynomial.eval (Sum.elim (fun i => x (Sum.inl i)) v) p := by
  rw [substRight, eval_bind₁']
  have hfun :
      (fun i => MvPolynomial.eval x
        (Sum.elim (fun j => MvPolynomial.X (Sum.inl j))
          (fun k => MvPolynomial.C (v k)) i)) =
        Sum.elim (fun i => x (Sum.inl i)) v := by
    funext i
    cases i <;> simp
  rw [hfun]

theorem totalDegree_substRight_le (v : Fin e → F) (p : MvPolynomial (σ ⊕ Fin e) F) :
    (substRight v p).totalDegree ≤ p.totalDegree := by
  classical
  let f : σ ⊕ Fin e → MvPolynomial (σ ⊕ Fin e) F :=
    Sum.elim (fun j => MvPolynomial.X (Sum.inl j))
      (fun k => MvPolynomial.C (v k))
  have hcoord : ∀ i : σ ⊕ Fin e,
      (f i).totalDegree ≤ 1 := by
    intro i
    cases i with
    | inl j => simp [f]
    | inr k => simp [f]
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := σ ⊕ Fin e) (τ := σ ⊕ Fin e)
    f (D := 1) hcoord p
  rw [MvPolynomial.aeval_eq_bind₁] at h
  simpa [substRight, f] using h

theorem sumElim_update_inl (x : σ → F) (v w : Fin e → F) (i : σ) (c : F) :
    Sum.elim
        (fun k => Function.update (Sum.elim x v) (Sum.inl i) c (Sum.inl k)) w =
      Sum.elim (Function.update x i c) w := by
  funext k
  cases k with
  | inl k => simp [Function.update]
  | inr k => simp

theorem sumElim_left (x : σ → F) (v w : Fin e → F) :
    Sum.elim (fun k => Sum.elim x v (Sum.inl k)) w = Sum.elim x w := by
  funext k
  cases k <;> rfl

end Workspace

/-! ## One-coordinate binary unfolding and folding -/

section UnfoldFold

variable {H F : Type*} [Fintype H] [Field F] [DecidableEq F]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {e : ℕ}

variable (j : H ↪ F) (κ : ZMod 2 →+* F) (bits : H ≃ (Fin e → ZMod 2))

/-- The Boolean-grid point representing a source element. -/
def bitGridPoint (a : H) :
    DHK.ReedMuller.LDE.GridPoint (gridOf κ) e :=
  fun i => ⟨κ (bits a i), mem_gridOf κ (bits a i)⟩

/-- The tensor-product Boolean Lagrange indicator for one source element, renamed into the
right-hand workspace. -/
def bitIndicator (a : H) : MvPolynomial (σ ⊕ Fin e) F :=
  MvPolynomial.rename Sum.inr
    (DHK.ReedMuller.LDE.gridPointIndicator (gridOf κ) (bitGridPoint κ bits a))

/-- The one-dimensional injected-grid point representing `a`. -/
def sourceGridPoint (a : H) :
    DHK.ReedMuller.LDE.GridPoint (imageGrid j) 1 :=
  fun _ => ⟨j a, mem_imageGrid j a⟩

/-- The Lagrange indicator of `j a` in one selected source coordinate. -/
def sourceIndicator (i : σ) (a : H) : MvPolynomial (σ ⊕ Fin e) F :=
  MvPolynomial.rename (fun _ : Fin 1 => Sum.inl i)
    (DHK.ReedMuller.LDE.gridPointIndicator (imageGrid j) (sourceGridPoint j a))

theorem bitGridPoint_injective : Function.Injective (bitGridPoint κ bits) := by
  intro a b hab
  apply bits.injective
  funext i
  apply κ.injective
  exact congrArg Subtype.val (congrFun hab i)

theorem eval_bitIndicator_self (a : H) (x : σ → F) :
    MvPolynomial.eval (Sum.elim x (fun i => κ (bits a i))) (bitIndicator κ bits a) = 1 := by
  rw [bitIndicator, MvPolynomial.eval_rename]
  exact DHK.ReedMuller.LDE.eval_gridPointIndicator_self (gridOf κ) (bitGridPoint κ bits a)

theorem eval_bitIndicator_eq_zero_of_ne {a b : H} (hab : b ≠ a) (x : σ → F) :
    MvPolynomial.eval (Sum.elim x (fun i => κ (bits b i))) (bitIndicator κ bits a) = 0 := by
  rw [bitIndicator, MvPolynomial.eval_rename]
  have hne : bitGridPoint κ bits b ≠ bitGridPoint κ bits a :=
    fun h => hab (bitGridPoint_injective κ bits h)
  exact DHK.ReedMuller.LDE.eval_gridPointIndicator_eq_zero_of_ne
    (gridOf κ) (bitGridPoint κ bits a) (bitGridPoint κ bits b) hne

theorem eval_sourceIndicator_self (i : σ) (a : H) (x : σ ⊕ Fin e → F)
    (hx : x (Sum.inl i) = j a) :
    MvPolynomial.eval x (sourceIndicator j i a) = 1 := by
  rw [sourceIndicator, MvPolynomial.eval_rename]
  let a' := sourceGridPoint j a
  have heval : (fun _ : Fin 1 => x (Sum.inl i)) = a'.val := by
    funext k
    fin_cases k
    exact hx
  change MvPolynomial.eval (fun _ : Fin 1 => x (Sum.inl i))
      (DHK.ReedMuller.LDE.gridPointIndicator (imageGrid j) a') = 1
  rw [heval]
  exact DHK.ReedMuller.LDE.eval_gridPointIndicator_self (imageGrid j) a'

theorem eval_sourceIndicator_eq_zero_of_ne (i : σ) {a b : H} (hba : b ≠ a)
    (x : σ ⊕ Fin e → F) (hx : x (Sum.inl i) = j b) :
    MvPolynomial.eval x (sourceIndicator j i a) = 0 := by
  rw [sourceIndicator, MvPolynomial.eval_rename]
  let a' := sourceGridPoint j a
  let b' := sourceGridPoint j b
  have heval : (fun _ : Fin 1 => x (Sum.inl i)) = b'.val := by
    funext k
    fin_cases k
    exact hx
  change MvPolynomial.eval (fun _ : Fin 1 => x (Sum.inl i))
      (DHK.ReedMuller.LDE.gridPointIndicator (imageGrid j) a') = 0
  rw [heval]
  apply DHK.ReedMuller.LDE.eval_gridPointIndicator_eq_zero_of_ne
  intro h
  apply hba
  apply j.injective
  exact congrArg Subtype.val (congrFun h 0)

/-- Unfold source coordinate `i` into its binary coordinates.  The workspace is first fixed
to zero, so the result is determined even for an input polynomial that already depends on the
workspace variables. -/
def unfoldCoord (i : σ) (p : MvPolynomial (σ ⊕ Fin e) F) :
    MvPolynomial (σ ⊕ Fin e) F :=
  ∑ a : H, bitIndicator κ bits a *
    substVar (Sum.inl i) (j a) (substRight 0 p)

/-- Fold the binary workspace back into source coordinate `i`. -/
def foldCoord (i : σ) (p : MvPolynomial (σ ⊕ Fin e) F) :
    MvPolynomial (σ ⊕ Fin e) F :=
  ∑ a : H, sourceIndicator j i a * substRight (fun k => κ (bits a k)) p

theorem eval_unfoldCoord (i : σ) (p : MvPolynomial (σ ⊕ Fin e) F)
    (x : σ → F) (b : H) :
    MvPolynomial.eval (Sum.elim x (fun k => κ (bits b k)))
        (unfoldCoord (j := j) (κ := κ) bits i p) =
      MvPolynomial.eval
        (Sum.elim (Function.update x i (j b)) (0 : Fin e → F)) p := by
  classical
  simp only [unfoldCoord, map_sum, map_mul]
  rw [Finset.sum_eq_single b]
  · rw [eval_bitIndicator_self, one_mul, eval_substVar, eval_substRight]
    rw [sumElim_update_inl]
  · intro a _ha hab
    rw [eval_bitIndicator_eq_zero_of_ne κ bits (Ne.symm hab) x, zero_mul]
  · intro hb
    exact (hb (Finset.mem_univ b)).elim

theorem eval_foldCoord (i : σ) (p : MvPolynomial (σ ⊕ Fin e) F)
    (x : σ → F) (b : H) (u : Fin e → F) :
    MvPolynomial.eval (Sum.elim (Function.update x i (j b)) u)
        (foldCoord (j := j) (κ := κ) bits i p) =
      MvPolynomial.eval
        (Sum.elim (Function.update x i (j b)) (fun k => κ (bits b k))) p := by
  classical
  simp only [foldCoord, map_sum, map_mul]
  rw [Finset.sum_eq_single b]
  · rw [eval_sourceIndicator_self j i b _ (by simp), one_mul, eval_substRight]
    rw [sumElim_left]
  · intro a _ha hab
    rw [eval_sourceIndicator_eq_zero_of_ne j i (Ne.symm hab) _ (by simp), zero_mul]
  · intro hb
    exact (hb (Finset.mem_univ b)).elim

theorem totalDegree_bitIndicator_le (a : H) :
    (bitIndicator (σ := σ) κ bits a).totalDegree ≤ e := by
  refine (MvPolynomial.totalDegree_rename_le Sum.inr _).trans ?_
  simpa using
    DHK.ReedMuller.LDE.totalDegree_gridPointIndicator_le (gridOf κ) (bitGridPoint κ bits a)

theorem totalDegree_sourceIndicator_le (i : σ) (a : H) :
    (sourceIndicator (e := e) j i a).totalDegree ≤ Fintype.card H - 1 := by
  refine (MvPolynomial.totalDegree_rename_le (fun _ : Fin 1 => Sum.inl i) _).trans ?_
  simpa using
    DHK.ReedMuller.LDE.totalDegree_gridPointIndicator_le
      (imageGrid j) (sourceGridPoint j a)

theorem totalDegree_unfoldCoord_le (i : σ) (p : MvPolynomial (σ ⊕ Fin e) F) :
    (unfoldCoord (j := j) (κ := κ) bits i p).totalDegree ≤ e + p.totalDegree := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro a _ha
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hbit := totalDegree_bitIndicator_le (σ := σ) κ bits a
  have hsubst := totalDegree_substVar_le (Sum.inl i) (j a) (substRight 0 p)
  have hright := totalDegree_substRight_le (0 : Fin e → F) p
  omega

theorem totalDegree_foldCoord_le (i : σ) (p : MvPolynomial (σ ⊕ Fin e) F) :
    (foldCoord (j := j) (κ := κ) bits i p).totalDegree ≤
      (Fintype.card H - 1) + p.totalDegree := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro a _ha
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hsource := totalDegree_sourceIndicator_le (e := e) j i a
  have hsubst := totalDegree_substRight_le (fun k => κ (bits a k)) p
  omega

end UnfoldFold

/-! ## A characteristic-two linear map inside the binary workspace -/

section LinearWorkspace

variable {F : Type*} [Field F] [DecidableEq F]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {e : ℕ}

/-- Transport a binary matrix to a linear substitution of the right-hand workspace. -/
def linearWorkspaceSubst (κ : ZMod 2 →+* F) (A : Matrix (Fin e) (Fin e) (ZMod 2)) :
    σ ⊕ Fin e → MvPolynomial (σ ⊕ Fin e) F :=
  Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
    (fun i => ∑ k : Fin e,
      MvPolynomial.C (κ (A i k)) * MvPolynomial.X (Sum.inr k))

/-- Apply a `ZMod 2`-linear coordinate map inside the binary workspace. -/
def linearWorkspaceReindex (κ : ZMod 2 →+* F)
    (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (p : MvPolynomial (σ ⊕ Fin e) F) : MvPolynomial (σ ⊕ Fin e) F :=
  MvPolynomial.bind₁ (linearWorkspaceSubst κ A) p

theorem eval_linearWorkspaceReindex (κ : ZMod 2 →+* F)
    (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (p : MvPolynomial (σ ⊕ Fin e) F) (x : σ ⊕ Fin e → F) :
    MvPolynomial.eval x (linearWorkspaceReindex κ A p) =
      MvPolynomial.eval
        (Sum.elim (fun i => x (Sum.inl i))
          (fun i => ∑ k : Fin e, κ (A i k) * x (Sum.inr k))) p := by
  rw [linearWorkspaceReindex, eval_bind₁']
  have hfun :
      (fun i => MvPolynomial.eval x (linearWorkspaceSubst κ A i)) =
        Sum.elim (fun i => x (Sum.inl i))
          (fun i => ∑ k : Fin e, κ (A i k) * x (Sum.inr k)) := by
    funext i
    cases i with
    | inl i => simp [linearWorkspaceSubst]
    | inr i => simp [linearWorkspaceSubst]
  rw [hfun]

theorem totalDegree_linearWorkspaceSubst_le (κ : ZMod 2 →+* F)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (i : σ ⊕ Fin e) :
    (linearWorkspaceSubst κ A i).totalDegree ≤ 1 := by
  classical
  cases i with
  | inl i => simp [linearWorkspaceSubst]
  | inr i =>
      simp only [linearWorkspaceSubst, Sum.elim_inr]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
      intro k _hk
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp

theorem totalDegree_linearWorkspaceReindex_le (κ : ZMod 2 →+* F)
    (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (p : MvPolynomial (σ ⊕ Fin e) F) :
    (linearWorkspaceReindex κ A p).totalDegree ≤ p.totalDegree := by
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := σ ⊕ Fin e) (τ := σ ⊕ Fin e)
    (linearWorkspaceSubst κ A) (D := 1)
    (totalDegree_linearWorkspaceSubst_le κ A) p
  rw [MvPolynomial.aeval_eq_bind₁] at h
  simpa [linearWorkspaceReindex] using h

theorem map_mulVec (κ : ZMod 2 →+* F) (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (v : Fin e → ZMod 2) (i : Fin e) :
    (∑ k : Fin e, κ (A i k) * κ (v k)) = κ (A.mulVec v i) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

end LinearWorkspace

/-! ## Affine and source-controlled binary workspace maps -/

section ControlledWorkspace

variable {H F : Type*} [Fintype H] [Field F] [DecidableEq F]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {e : ℕ}

variable (j : H ↪ F) (κ : ZMod 2 →+* F) (bits : H ≃ (Fin e → ZMod 2))

/-- An affine binary map transported to the outer field's workspace. -/
def affineWorkspaceSubst (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (v : Fin e → ZMod 2) : σ ⊕ Fin e → MvPolynomial (σ ⊕ Fin e) F :=
  Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
    (fun i => MvPolynomial.C (κ (v i)) +
      ∑ k : Fin e, MvPolynomial.C (κ (A i k)) * MvPolynomial.X (Sum.inr k))

/-- Substitute the affine binary map `u ↦ A u + v` into the workspace variables of `p`, leaving the
source variables unchanged (`eval_affineWorkspaceReindex`). -/
def affineWorkspaceReindex (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (v : Fin e → ZMod 2) (p : MvPolynomial (σ ⊕ Fin e) F) :
    MvPolynomial (σ ⊕ Fin e) F :=
  MvPolynomial.bind₁ (affineWorkspaceSubst κ A v) p

theorem eval_affineWorkspaceReindex (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (v : Fin e → ZMod 2) (p : MvPolynomial (σ ⊕ Fin e) F)
    (x : σ ⊕ Fin e → F) :
    MvPolynomial.eval x (affineWorkspaceReindex κ A v p) =
      MvPolynomial.eval
        (Sum.elim (fun i => x (Sum.inl i))
          (fun i => κ (v i) + ∑ k : Fin e, κ (A i k) * x (Sum.inr k))) p := by
  rw [affineWorkspaceReindex, eval_bind₁']
  have hfun :
      (fun i => MvPolynomial.eval x (affineWorkspaceSubst κ A v i)) =
        Sum.elim (fun i => x (Sum.inl i))
          (fun i => κ (v i) + ∑ k : Fin e, κ (A i k) * x (Sum.inr k)) := by
    funext i
    cases i with
    | inl i => simp [affineWorkspaceSubst]
    | inr i => simp [affineWorkspaceSubst]
  rw [hfun]

theorem totalDegree_affineWorkspaceSubst_le
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (v : Fin e → ZMod 2)
    (i : σ ⊕ Fin e) : (affineWorkspaceSubst κ A v i).totalDegree ≤ 1 := by
  classical
  cases i with
  | inl i => simp [affineWorkspaceSubst]
  | inr i =>
      simp only [affineWorkspaceSubst, Sum.elim_inr]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
        intro k _hk
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp

theorem totalDegree_affineWorkspaceReindex_le
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (v : Fin e → ZMod 2)
    (p : MvPolynomial (σ ⊕ Fin e) F) :
    (affineWorkspaceReindex κ A v p).totalDegree ≤ p.totalDegree := by
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := σ ⊕ Fin e) (τ := σ ⊕ Fin e)
    (affineWorkspaceSubst κ A v) (D := 1)
    (totalDegree_affineWorkspaceSubst_le κ A v) p
  rw [MvPolynomial.aeval_eq_bind₁] at h
  simpa [affineWorkspaceReindex] using h

/-- Select an affine binary workspace map by the value of one injected source coordinate. -/
def controlledWorkspaceReindex (control : σ)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (offset : H → Fin e → ZMod 2)
    (p : MvPolynomial (σ ⊕ Fin e) F) : MvPolynomial (σ ⊕ Fin e) F :=
  ∑ b : H, sourceIndicator j control b * affineWorkspaceReindex κ A (offset b) p

theorem eval_controlledWorkspaceReindex (control : σ)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (offset : H → Fin e → ZMod 2)
    (p : MvPolynomial (σ ⊕ Fin e) F) (x : σ → F) (b : H) (u : Fin e → F)
    (hx : x control = j b) :
    MvPolynomial.eval (Sum.elim x u)
        (controlledWorkspaceReindex j κ control A offset p) =
      MvPolynomial.eval
        (Sum.elim x
          (fun i => κ (offset b i) + ∑ k : Fin e, κ (A i k) * u k)) p := by
  classical
  simp only [controlledWorkspaceReindex, map_sum, map_mul]
  rw [Finset.sum_eq_single b]
  · rw [eval_sourceIndicator_self j control b _ hx, one_mul,
      eval_affineWorkspaceReindex]
    congr 1
  · intro a _ha hab
    rw [eval_sourceIndicator_eq_zero_of_ne j control (Ne.symm hab) _ hx, zero_mul]
  · intro hb
    exact (hb (Finset.mem_univ b)).elim

theorem totalDegree_controlledWorkspaceReindex_le (control : σ)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (offset : H → Fin e → ZMod 2)
    (p : MvPolynomial (σ ⊕ Fin e) F) :
    (controlledWorkspaceReindex j κ control A offset p).totalDegree ≤
      (Fintype.card H - 1) + p.totalDegree := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro b _hb
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hind := totalDegree_sourceIndicator_le (e := e) j control b
  have haffine := totalDegree_affineWorkspaceReindex_le κ A (offset b) p
  omega

end ControlledWorkspace

/-! ## The exact one-coordinate reindex law -/

section LinearUnfoldFold

variable {H F : Type*} [Fintype H] [Field F] [DecidableEq F]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {e : ℕ}

variable (j : H ↪ F) (κ : ZMod 2 →+* F) (bits : H ≃ (Fin e → ZMod 2))

/-- Unfold one source coordinate, apply its binary-linear action, and fold it back. -/
def linearReindexCoord (i : σ) (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (p : MvPolynomial (σ ⊕ Fin e) F) : MvPolynomial (σ ⊕ Fin e) F :=
  foldCoord (j := j) (κ := κ) bits i
    (linearWorkspaceReindex κ A (unfoldCoord (j := j) (κ := κ) bits i p))

/-- Exact evaluation of the set-injection reindex: at a point whose `i`-th coordinate is `j b`,
`linearReindexCoord` evaluates `p` at the point with `i`-th coordinate `j (τ b)` and zero
workspace.  Only values of `p` on the injected grid occur; `j` is never used as a ring map. -/
theorem eval_linearReindexCoord (i : σ) (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (τ : H → H) (hA : ∀ a, A.mulVec (bits a) = bits (τ a))
    (p : MvPolynomial (σ ⊕ Fin e) F) (x : σ → F) (b : H) (u : Fin e → F) :
    MvPolynomial.eval (Sum.elim (Function.update x i (j b)) u)
        (linearReindexCoord j κ bits i A p) =
      MvPolynomial.eval
        (Sum.elim (Function.update x i (j (τ b))) (0 : Fin e → F)) p := by
  rw [linearReindexCoord, eval_foldCoord]
  rw [eval_linearWorkspaceReindex]
  have hright :
      (fun r => ∑ k : Fin e, κ (A r k) * κ (bits b k)) =
        fun r => κ (bits (τ b) r) := by
    funext r
    rw [map_mulVec, hA b]
  have hleft :
      (fun s => Sum.elim (Function.update x i (j b)) (fun k => κ (bits b k)) (Sum.inl s)) =
        Function.update x i (j b) := by
    rfl
  simp only [Sum.elim_inr]
  rw [hleft, hright, eval_unfoldCoord]
  have hpoint :
      Sum.elim (Function.update (Function.update x i (j b)) i (j (τ b)))
          (0 : Fin e → F) =
        Sum.elim (Function.update x i (j (τ b))) (0 : Fin e → F) := by
    funext k
    cases k with
    | inl k => simp [Function.update]
    | inr k => rfl
  rw [hpoint]

theorem totalDegree_linearReindexCoord_le (i : σ)
    (A : Matrix (Fin e) (Fin e) (ZMod 2))
    (p : MvPolynomial (σ ⊕ Fin e) F) :
    (linearReindexCoord j κ bits i A p).totalDegree ≤
      (Fintype.card H - 1) + (e + p.totalDegree) := by
  refine (totalDegree_foldCoord_le j κ bits i _).trans ?_
  exact Nat.add_le_add_left
    ((totalDegree_linearWorkspaceReindex_le κ A _).trans
      (totalDegree_unfoldCoord_le j κ bits i p)) _

end LinearUnfoldFold

/-! ## A controlled two-source shear using one binary workspace -/

section ControlledUnfoldFold

variable {H F : Type*} [Fintype H] [Field F] [DecidableEq F]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {e : ℕ}

variable (j : H ↪ F) (κ : ZMod 2 →+* F) (bits : H ≃ (Fin e → ZMod 2))

/-- Reindex `target` by a binary-linear map whose translation is selected by `control`. -/
def controlledReindexCoord (target control : σ)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (offset : H → Fin e → ZMod 2)
    (p : MvPolynomial (σ ⊕ Fin e) F) : MvPolynomial (σ ⊕ Fin e) F :=
  foldCoord (j := j) (κ := κ) bits target
    (controlledWorkspaceReindex j κ control A offset
      (unfoldCoord (j := j) (κ := κ) bits target p))

/-- Exact evaluation of the controlled reindex: at a point with `target` coordinate `j a` and
`control` coordinate `j b`, `controlledReindexCoord` evaluates `p` with `target` coordinate
`j (τ a b)` and zero workspace. The hypothesis `hroute` says that `τ a b` has binary coordinates
`A (bits a) + offset b`; it is weaker than a ring embedding `H →+* F` and does not produce one. -/
theorem eval_controlledReindexCoord (target control : σ) (htc : target ≠ control)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (offset : H → Fin e → ZMod 2)
    (τ : H → H → H)
    (hroute : ∀ a b, (fun i => (A.mulVec (bits a)) i + offset b i) = bits (τ a b))
    (p : MvPolynomial (σ ⊕ Fin e) F) (x : σ → F) (a b : H) (u : Fin e → F)
    (hxa : x target = j a) (hxb : x control = j b) :
    MvPolynomial.eval (Sum.elim x u)
        (controlledReindexCoord j κ bits target control A offset p) =
      MvPolynomial.eval
        (Sum.elim (Function.update x target (j (τ a b))) (0 : Fin e → F)) p := by
  have hxt : Function.update x target (j a) = x := by
    funext k
    by_cases hk : k = target
    · subst hk
      simp [hxa]
    · simp [Function.update, hk]
  rw [← hxt, controlledReindexCoord, eval_foldCoord]
  have hcontrol : Function.update x target (j a) control = j b := by
    simp [Function.update, Ne.symm htc, hxb]
  rw [eval_controlledWorkspaceReindex j κ control A offset _ _ b _ hcontrol]
  have hright :
      (fun i => κ (offset b i) + ∑ k : Fin e, κ (A i k) * κ (bits a k)) =
        fun i => κ (bits (τ a b) i) := by
    funext i
    rw [map_mulVec]
    rw [← map_add, add_comm, congrFun (hroute a b) i]
  rw [hright, eval_unfoldCoord]

theorem totalDegree_controlledReindexCoord_le (target control : σ)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (offset : H → Fin e → ZMod 2)
    (p : MvPolynomial (σ ⊕ Fin e) F) :
    (controlledReindexCoord j κ bits target control A offset p).totalDegree ≤
      (Fintype.card H - 1) +
        ((Fintype.card H - 1) + (e + p.totalDegree)) := by
  refine (totalDegree_foldCoord_le j κ bits target _).trans ?_
  refine Nat.add_le_add_left
    ((totalDegree_controlledWorkspaceReindex_le j κ control A offset _).trans ?_) _
  exact Nat.add_le_add_left (totalDegree_unfoldCoord_le j κ bits target p) _

end ControlledUnfoldFold

/-! ## Binary matrices supplied by a source-field basis -/

section BasisMatrices

variable {H : Type*} [Field H] [Algebra (ZMod 2) H] {e : ℕ}

/-- Binary coordinates of `H` in a chosen basis. -/
def basisBits (B : Module.Basis (Fin e) (ZMod 2) H) : H ≃ (Fin e → ZMod 2) :=
  B.equivFun.toEquiv

/-- The matrix of a source `ZMod 2`-linear map in the chosen basis. -/
def basisMatrix (B : Module.Basis (Fin e) (ZMod 2) H) (f : H →ₗ[ZMod 2] H) :
    Matrix (Fin e) (Fin e) (ZMod 2) :=
  (LinearMap.toMatrix B B) f

theorem basisMatrix_mulVec_basisBits (B : Module.Basis (Fin e) (ZMod 2) H)
    (f : H →ₗ[ZMod 2] H) (x : H) :
    (basisMatrix B f).mulVec (basisBits B x) = basisBits B (f x) := by
  exact LinearMap.toMatrix_mulVec_repr B B f x

/-- Multiplication by a source-field element, viewed only as a binary-linear map. -/
def mulLinear (c : H) : H →ₗ[ZMod 2] H where
  toFun x := c * x
  map_add' x y := by rw [mul_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, Algebra.smul_def]
    ring

@[simp] theorem mulLinear_apply (c x : H) : mulLinear c x = c * x := rfl

theorem basisBits_add (B : Module.Basis (Fin e) (ZMod 2) H) (x y : H) :
    basisBits B (x + y) = basisBits B x + basisBits B y := by
  exact B.equivFun.map_add x y

end BasisMatrices

end SetInjectionReindex

end

end
end PCP.HarshaSudan
