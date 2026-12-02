import UniqueGames.ConstantRegime.Pinning.Near1.Params

/-!
# UniqueGames.ConstantRegime.Pinning.Collision.Obstruction

Cardinality obstruction to bounded near-`1` pinning: for a fixed common nonzero head,
`K + 1` distinct nonzero tails whose tensor-head dictators have near-`1` eigenvalues cannot
be covered by `K` dictator subspaces.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section Separation

variable {n : ℕ}

lemma exists_nonzero_entry_of_vec_ne_zero {v : Vec n} (hv : v ≠ 0) :
    ∃ i : Fin n, v i ≠ 0 := by
  by_contra hnone
  apply hv
  funext i
  by_cases hi : v i = 0
  · exact hi
  · exact False.elim (hnone ⟨i, hi⟩)

end Separation

section TailSeparation

variable {tailDims : List ℕ}

lemma exists_nonzero_entry_of_tensor_ne_zero {y : Tensor tailDims} (hy : y ≠ 0) :
    ∃ w : Idx tailDims, y w ≠ 0 := by
  by_contra hnone
  apply hy
  funext w
  by_cases hw : y w = 0
  · exact hw
  · exact False.elim (hnone ⟨w, hw⟩)

end TailSeparation

section Obstruction

variable {d K : ℕ} {τ : ℝ}
variable {n1 : ℕ} {tailDims : List ℕ}

theorem injective_of_pairwise_ne
    {ι : Type*} {α : Type*} {f : ι → α}
    (hPair : Pairwise (fun i j => f i ≠ f j)) :
    Function.Injective f := by
  intro i j hij
  by_cases hij' : i = j
  · exact hij'
  · exact False.elim ((hPair hij') hij)

theorem tensorHead_mem_Lambda_imp_tail_eq
    {α : Vec n1} (hα : α ≠ 0) {y z : W tailDims} (hy : y ≠ 0)
    (hmem : tensorHead (n := n1) (dims := tailDims) α y ∈ Lambda (n1 := n1) (tailDims := tailDims) z) :
    y = z := by
  rcases hmem with ⟨a, ha⟩
  obtain ⟨i, hi⟩ := exists_nonzero_entry_of_vec_ne_zero hα
  have hα1 : α i = 1 := by
    rcases zmod2_eq_zero_or_one (α i) with h0 | h1
    · exact False.elim (hi h0)
    · exact h1
  obtain ⟨w0, hw0⟩ := exists_nonzero_entry_of_tensor_ne_zero hy
  have hy1 : y w0 = 1 := by
    rcases zmod2_eq_zero_or_one (y w0) with h0 | h1
    · exact False.elim (hw0 h0)
    · exact h1
  have hwEq := congrFun ha (i, w0)
  simp [tensorHeadLinear, tensorHead, hα1, hy1] at hwEq
  have hai_ne : a i ≠ 0 := by
    intro hai0
    simp [hai0] at hwEq
  have ha1 : a i = 1 := by
    rcases zmod2_eq_zero_or_one (a i) with h0 | h1
    · exact False.elim (hai_ne h0)
    · exact h1
  ext w
  have hwEq' := congrFun ha (i, w)
  simpa [tensorHeadLinear, tensorHead, hα1, ha1] using hwEq'.symm

theorem Lambda_ne_of_tail_ne
    {α : Vec n1} (hα : α ≠ 0) {y₁ y₂ : W tailDims}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (h : y₁ ≠ y₂) :
    Lambda (n1 := n1) (tailDims := tailDims) y₁ ≠
      Lambda (n1 := n1) (tailDims := tailDims) y₂ := by
  intro hΛ
  have hmem₁ :
      tensorHead (n := n1) (dims := tailDims) α y₁ ∈
        (Lambda (n1 := n1) (tailDims := tailDims) y₁ : Set (G n1 tailDims)) := by
    exact LinearMap.mem_range_self _ α
  have hmem₂ :
      tensorHead (n := n1) (dims := tailDims) α y₁ ∈
        (Lambda (n1 := n1) (tailDims := tailDims) y₂ : Set (G n1 tailDims)) := by
    simpa [hΛ] using hmem₁
  have hyEq :
      y₁ = y₂ :=
    tensorHead_mem_Lambda_imp_tail_eq (n1 := n1) (tailDims := tailDims) hα hy₁ hmem₂
  have hmem₂' :
      tensorHead (n := n1) (dims := tailDims) α y₂ ∈
        (Lambda (n1 := n1) (tailDims := tailDims) y₁ : Set (G n1 tailDims)) := by
    have hmem₂self :
        tensorHead (n := n1) (dims := tailDims) α y₂ ∈
          (Lambda (n1 := n1) (tailDims := tailDims) y₂ : Set (G n1 tailDims)) := by
      exact LinearMap.mem_range_self _ α
    simpa [hΛ] using hmem₂self
  have hyEq' :
      y₂ = y₁ :=
    tensorHead_mem_Lambda_imp_tail_eq (n1 := n1) (tailDims := tailDims) hα hy₂ hmem₂'
  have _ : y₁ = y₁ := hyEq.trans hyEq'
  exact h hyEq

theorem not_near1PinningParams_of_injective_family
    (hd : tailDims.length + 1 = d) {α : Vec n1} (hα : α ≠ 0)
    (ys : Fin (K + 1) → W tailDims)
    (hys_inj : Function.Injective ys)
    (hys_nz : ∀ i : Fin (K + 1), ys i ≠ 0)
    (hnear : ∀ i : Fin (K + 1),
      mixedEigenvalue (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α (ys i)) ≥ 1 - τ) :
    ¬ Near1PinningParams d τ K := by
  intro hPin
  rcases hPin with ⟨_hτpos, _hτlt, hcover⟩
  rcases hcover hd with ⟨zs, hzs⟩
  have hchoice :
      ∀ i : Fin (K + 1), ∃ t : Fin K,
        tensorHead (n := n1) (dims := tailDims) α (ys i) ∈
          (Lambda (n1 := n1) (tailDims := tailDims) (zs t) : Set (G n1 tailDims)) := by
    intro i
    have hmem :=
      hzs (tensorHead (n := n1) (dims := tailDims) α (ys i)) (hnear i)
    simpa [Set.mem_iUnion] using hmem
  choose σ hσ using hchoice
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    apply hys_inj
    calc
      ys i = zs (σ i) := by
        exact tensorHead_mem_Lambda_imp_tail_eq (n1 := n1) (tailDims := tailDims) hα (hys_nz i) (hσ i)
      _ = zs (σ j) := by simp [hij]
      _ = ys j := by
        symm
        exact tensorHead_mem_Lambda_imp_tail_eq (n1 := n1) (tailDims := tailDims) hα (hys_nz j) (hσ j)
  have hcard := Fintype.card_le_of_injective σ hσ_inj
  have hnot : ¬ K + 1 ≤ K := Nat.not_succ_le_self K
  have hcard' : K + 1 ≤ K := by
    simpa only [Fintype.card_fin] using hcard
  exact hnot hcard'

theorem not_near1PinningParams_of_many_good_dictators
    (hd : tailDims.length + 1 = d) {α : Vec n1} (hα : α ≠ 0)
    (hMany :
      ∃ ys : Fin (K + 1) → W tailDims,
        Pairwise (fun i j => ys i ≠ ys j) ∧
        (∀ i : Fin (K + 1), ys i ≠ 0) ∧
        (∀ i : Fin (K + 1),
          mixedEigenvalue (n1 := n1) (tailDims := tailDims)
            (tensorHead (n := n1) (dims := tailDims) α (ys i)) ≥ 1 - τ)) :
    ¬ Near1PinningParams d τ K := by
  rcases hMany with ⟨ys, hPair, hys_nz, hnear⟩
  have hys_inj : Function.Injective ys :=
    injective_of_pairwise_ne hPair
  exact not_near1PinningParams_of_injective_family
    (d := d) (K := K) (τ := τ) (n1 := n1) (tailDims := tailDims)
    hd hα ys hys_inj hys_nz hnear

end Obstruction

end
