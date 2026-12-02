import Boolean.Noise.ConditionalExpectation

/-!
# Independent flips for Boolean noise

The coordinatewise noise operator integrates against a product of two-point
flip weights. The partial operator only flips coordinates in its active set.
-/

namespace Boolean.Cube

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Coordinatewise XOR -/

/-- Coordinatewise XOR of two cube points: `x ⊕ z`. -/
def xorPt (x z : Ω ι) : Ω ι := fun i => xor (x i) (z i)

omit [Fintype ι] [DecidableEq ι] in
/-- The all-`false` flip pattern does nothing. -/
@[simp] lemma xorPt_false (x : Ω ι) : xorPt x (fun _ => false) = x := by
  funext i; simp [xorPt]

omit [Fintype ι] in
/-- Flipping coordinate `i` in *both* arguments cancels. -/
lemma xorPt_flipAt (i : ι) (x z : Ω ι) :
    xorPt (flipAt i x) (flipAt i z) = xorPt x z := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [xorPt, flipAt, Function.update_self]
  · simp [xorPt, flipAt, Function.update_of_ne hj]

/-! ## The kernel of the partial noise operator -/

/-- The weight of one coordinate in the kernel of `Tρ_on ρ S`: coordinates inside `S` are flipped
with probability `(1−ρ)/2`, coordinates outside `S` are never flipped. -/
def coordWt (ρ : ℝ) (S : Finset ι) (i : ι) (b : Bool) : ℝ :=
  if i ∈ S then (if b then (1 - ρ) / 2 else (1 + ρ) / 2) else (if b then 0 else 1)

/-- The kernel of `Tρ_on ρ S`: the weight of the flip pattern `z`. -/
def kern (ρ : ℝ) (S : Finset ι) (z : Ω ι) : ℝ := ∏ i, coordWt ρ S i (z i)

/-- The kernel of the full noise operator `T_ρ`: the law of an independent flip pattern where
each coordinate flips with probability `(1−ρ)/2`. -/
def flipKern (ρ : ℝ) (z : Ω ι) : ℝ := ∏ i, (if z i then (1 - ρ) / 2 else (1 + ρ) / 2)

lemma kern_univ (ρ : ℝ) (z : Ω ι) : kern ρ (Finset.univ : Finset ι) z = flipKern ρ z := by
  unfold kern flipKern coordWt
  exact Finset.prod_congr rfl fun i _ => by simp

/-- Split off coordinate `i` from the kernel product. -/
lemma kern_eq_mul_erase (ρ : ℝ) (S : Finset ι) (i : ι) (z : Ω ι) :
    kern ρ S z
      = coordWt ρ S i (z i) * ∏ j ∈ Finset.univ.erase i, coordWt ρ S j (z j) := by
  unfold kern
  exact (Finset.mul_prod_erase Finset.univ (fun j => coordWt ρ S j (z j))
    (Finset.mem_univ i)).symm

/-- The kernel at a flipped pattern, split off coordinate `i`. -/
lemma kern_flipAt_eq_mul_erase (ρ : ℝ) (S : Finset ι) (i : ι) (z : Ω ι) :
    kern ρ S (flipAt i z)
      = coordWt ρ S i (!(z i)) * ∏ j ∈ Finset.univ.erase i, coordWt ρ S j (z j) := by
  rw [kern_eq_mul_erase ρ S i (flipAt i z)]
  have hi : flipAt i z i = !(z i) := by simp [flipAt, Function.update_self]
  rw [hi]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [flipAt, Function.update_of_ne hji]

/-- **The insertion step for the kernel.**  Adding a coordinate to `S` mixes the pattern weight
with the weight of the pattern flipped at that coordinate. -/
lemma kern_insert (ρ : ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) (z : Ω ι) :
    kern ρ (insert i S) z
      = ((1 + ρ) / 2) * kern ρ S z + ((1 - ρ) / 2) * kern ρ S (flipAt i z) := by
  classical
  have hsplit : kern ρ (insert i S) z
      = coordWt ρ (insert i S) i (z i)
        * ∏ j ∈ Finset.univ.erase i, coordWt ρ (insert i S) j (z j) :=
    kern_eq_mul_erase ρ (insert i S) i z
  have hprod : ∏ j ∈ Finset.univ.erase i, coordWt ρ (insert i S) j (z j)
      = ∏ j ∈ Finset.univ.erase i, coordWt ρ S j (z j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    unfold coordWt
    simp [Finset.mem_insert, hji]
  rw [hsplit, hprod, kern_eq_mul_erase ρ S i z, kern_flipAt_eq_mul_erase ρ S i z]
  set P : ℝ := ∏ j ∈ Finset.univ.erase i, coordWt ρ S j (z j) with hP
  unfold coordWt
  simp only [Finset.mem_insert, true_or, ite_true, hi, ite_false]
  cases hz : z i <;> simp

/-! ## The kernel formula -/

/-- Reindexing a sum over flip patterns by a coordinate flip. -/
lemma sum_flipAt_reindex (i : ι) (h : Ω ι → ℝ) :
    ∑ z : Ω ι, h (flipAt i z) = ∑ z : Ω ι, h z :=
  Fintype.sum_bijective (flipAt i) (flipAt_involutive (ι := ι) i).bijective _ _ fun _ => rfl

/-- **The partial noise operator is integration against `kern`.** -/
theorem Tρ_on_eq_kern (ρ : ℝ) (S : Finset ι) (g : Ω ι → ℝ) :
    Tρ_on ρ S g = fun x => ∑ z : Ω ι, kern ρ S z * g (xorPt x z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      funext x
      have hone : Tρ_on ρ (∅ : Finset ι) g x = g x := by simp [Tρ_on]
      rw [hone]
      have hk : kern ρ (∅ : Finset ι) (fun _ : ι => false) = 1 := by
        unfold kern
        exact Finset.prod_eq_one fun i _ => by simp [coordWt]
      have hcollapse : ∑ z : Ω ι, kern ρ (∅ : Finset ι) z * g (xorPt x z)
          = kern ρ (∅ : Finset ι) (fun _ : ι => false)
              * g (xorPt x (fun _ : ι => false)) := by
        refine Finset.sum_eq_single (fun _ : ι => false) ?_ ?_
        · intro z _ hz
          have hex : ∃ i : ι, z i = true := by
            by_contra hcon
            push Not at hcon
            exact hz (funext fun i => by simpa using hcon i)
          obtain ⟨i, hi⟩ := hex
          have hzero : kern ρ (∅ : Finset ι) z = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [coordWt, hi]
          rw [hzero, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hcollapse, hk, one_mul, xorPt_false]
  | insert i S hi ih =>
      funext x
      rw [Tρ_on_insert ρ hi g]
      unfold Tρ_coord
      simp only [ih]
      have hflip : ∑ z : Ω ι, kern ρ S z * g (xorPt (flipAt i x) z)
          = ∑ z : Ω ι, kern ρ S (flipAt i z) * g (xorPt x z) := by
        rw [← sum_flipAt_reindex i (fun z => kern ρ S z * g (xorPt (flipAt i x) z))]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [xorPt_flipAt i x z]
      rw [hflip, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [kern_insert ρ hi z]
      ring

/-- **The noise operator is integration against `flipKern`**: `(T_ρ g)(x) = 𝔼_z[g(x ⊕ z)]`,
where each coordinate of `z` is `true` with probability `(1−ρ)/2`, independently. -/
theorem Tρ_eq_flipKern (ρ : ℝ) (g : Ω ι → ℝ) (x : Ω ι) :
    Tρ ρ g x = ∑ z : Ω ι, flipKern ρ z * g (xorPt x z) := by
  have h := congrFun (Tρ_on_eq_kern ρ (Finset.univ : Finset ι) g) x
  rw [Tρ_on_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun z _ => by rw [kern_univ]

/-- The product of the flip weights has total mass one. -/
theorem sum_flipKern (ρ : ℝ) : ∑ z : Ω ι, flipKern ρ z = 1 := by
  unfold flipKern
  rw [← Fintype.prod_sum (fun _ : ι => fun b : Bool =>
    if b then (1 - ρ) / 2 else (1 + ρ) / 2)]
  have h : (1 - ρ) / 2 + (1 + ρ) / 2 = 1 := by ring
  simp [h]

omit [DecidableEq ι] in
/-- The flip weights are nonnegative for a valid correlation parameter. -/
theorem flipKern_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) (z : Ω ι) : 0 ≤ flipKern ρ z := by
  unfold flipKern
  apply Finset.prod_nonneg
  intro i _
  have h := abs_le.mp hρ
  split <;> linarith

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem xorPt_xorPt_right (x z : Ω ι) : xorPt (xorPt x z) z = x := by
  funext i
  cases hx : x i <;> cases hz : z i <;> simp [xorPt, hx, hz]

end

end Boolean.Cube
