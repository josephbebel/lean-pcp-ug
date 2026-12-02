import Hardness.BhangaleKhot.Emitter.Record

/-!
# Joint patterns of several tuples

For valid tuple indices `t₀, …, t_{B-1}` the joint list of their slot variables
`νJ : Fin (3k·B) → Fin n` is what `pat I k [t₀, …] B` records the equality pattern of.  Block `u`
of a local pattern map is the global embedding of tuple `u` pulled back along `νJ`
(`blkMap_pat`), so every local test of `Hardness.BhangaleKhot.Emitter.Defs` is the corresponding
global statement read through `pull νJ` (which is injective on the subspaces involved).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Boolean

variable {I : BundledThreeLin} {k : ℕ} (hk : 0 < k)

/-- All listed tuple indices below `B` are valid. -/
abbrev AllValid (I : BundledThreeLin) (k : ℕ) (ts : List ℕ) (B : ℕ) : Prop :=
  ∀ u < B, validT I k (ts.getD u 0) = true

theorem div_lt_of_lt_mul {x k B : ℕ} (hk : 0 < k) (hx : x < 3 * k * B) : x / (3 * k) < B :=
  (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm] at hx)

/-- The joint list of slot variables: position `x` holds the variable at slot `x % 3k` of the tuple
index `ts[x / 3k]`. -/
def νJ {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) : Fin (3 * k * B) → Fin I.n := fun x =>
  ⟨jointVar I k ts x, by
    unfold jointVar
    exact slotVar_lt hk (hv _ (div_lt_of_lt_mul hk x.2))
      ⟨(x : ℕ) % (3 * k), Nat.mod_lt _ (by omega)⟩⟩

theorem pat_eq {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) (x y : Fin (3 * k * B)) :
    pat I k ts B x y = decide (νJ hk hv x = νJ hk hv y) := by
  unfold pat
  congr 1
  exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

theorem bidx_div {B u : ℕ} (hu : u < B) (s : Fin (3 * k)) :
    ((bidx u hu s : Fin (3 * k * B)) : ℕ) / (3 * k) = u := by
  unfold bidx
  simp only
  have := s.2
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, zero_add]

theorem bidx_mod {B u : ℕ} (hu : u < B) (s : Fin (3 * k)) :
    ((bidx u hu s : Fin (3 * k * B)) : ℕ) % (3 * k) = s := by
  unfold bidx
  simp only
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.2]

/-- Block `u` of the joint list is tuple `u`'s slot list. -/
theorem νJ_bidx {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) {u : ℕ} (hu : u < B)
    (s : Fin (3 * k)) : νJ hk hv (bidx u hu s) = μ hk (hv u hu) s := by
  apply Fin.ext
  show jointVar I k ts _ = slotVar I (ts.getD u 0) s
  unfold jointVar
  rw [bidx_div hu, bidx_mod hu]

/-- **Block maps are pulled-back embeddings.** -/
theorem blkMap_pat {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) {u : ℕ} (hu : u < B) :
    blkMap (pat I k ts B) u hu = (pull (νJ hk hv)).comp (emb (μ hk (hv u hu))) := by
  rw [pull_comp_emb]
  unfold blkMap
  congr 1
  funext x s
  rw [pat_eq hk hv, νJ_bidx hk hv hu]
  exact decide_eq_decide.2 eq_comm

theorem map_blkMap {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) {u : ℕ} (hu : u < B)
    (W : Submodule F2 (Fin (3 * k) → F2)) :
    W.map (blkMap (pat I k ts B) u hu) = (W.map (emb (μ hk (hv u hu)))).map (pull (νJ hk hv)) := by
  rw [blkMap_pat hk hv hu, Submodule.map_comp]

theorem blkMap_apply {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) {u : ℕ} (hu : u < B)
    (x : Fin (3 * k) → F2) :
    blkMap (pat I k ts B) u hu x = pull (νJ hk hv) (emb (μ hk (hv u hu)) x) := by
  rw [blkMap_pat hk hv hu]
  rfl

theorem emb_le_suppSub {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) {u : ℕ} (hu : u < B)
    (W : Submodule F2 (Fin (3 * k) → F2)) :
    W.map (emb (μ hk (hv u hu))) ≤ suppSub (νJ hk hv) :=
  map_emb_le_suppSub (fun s => ⟨bidx u hu s, νJ_bidx hk hv hu s⟩) W

theorem emb_mem_suppSub' {ts : List ℕ} {B : ℕ} (hv : AllValid I k ts B) {u : ℕ} (hu : u < B)
    (x : Fin (3 * k) → F2) : emb (μ hk (hv u hu)) x ∈ suppSub (νJ hk hv) :=
  emb_mem_suppSub (fun s => ⟨bidx u hu s, νJ_bidx hk hv hu s⟩) x

/-- Equality of three-term sups transfers along `pull`. -/
theorem sup3_map_iff {N : ℕ} {ν : Fin N → Fin I.n} {A B C D E F : Submodule F2 (Space (Fin I.n))}
    (hA : A ≤ suppSub ν) (hB : B ≤ suppSub ν) (hC : C ≤ suppSub ν) (hD : D ≤ suppSub ν)
    (hE : E ≤ suppSub ν) (hF : F ≤ suppSub ν) :
    A.map (pull ν) ⊔ B.map (pull ν) ⊔ C.map (pull ν) = D.map (pull ν) ⊔ E.map (pull ν) ⊔ F.map (pull ν)
      ↔ A ⊔ B ⊔ C = D ⊔ E ⊔ F := by
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_sup]
  exact map_eq_iff (sup_le (sup_le hA hB) hC) (sup_le (sup_le hD hE) hF)

/-- A list of two valid tuple indices is `AllValid`. -/
theorem allValid_two {t₀ t₁ : ℕ} (h₀ : validT I k t₀ = true) (h₁ : validT I k t₁ = true) :
    AllValid I k [t₀, t₁] 2 := by
  intro u hu
  interval_cases u <;> assumption

/-- A list of three valid tuple indices is `AllValid`. -/
theorem allValid_three {t₀ t₁ t₂ : ℕ} (h₀ : validT I k t₀ = true) (h₁ : validT I k t₁ = true)
    (h₂ : validT I k t₂ = true) : AllValid I k [t₀, t₁, t₂] 3 := by
  intro u hu
  interval_cases u <;> assumption

end Hardness.BhangaleKhot.Poly.FE
