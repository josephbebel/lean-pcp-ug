import Hardness.BhangaleKhot.Emitter.Vertex

/-!
# First-occurrence class numbering

Both class numberings of the folded-game emitter `foldedMult` (`clsA`, `clsB`) have the same
shape: the representative of a valid slot is the first valid slot related to it, and its class
number is the number of class-first slots below that representative. This file proves the
properties of the generic numbering (`grep`, `gfirst`, `gcls`) and identifies the emitter's two
numberings as instances. When the relation on valid slots is equality of a key
(`FoldedVertex.mk ∘ aV`, resp. `bV`), the class number is a bijection from keys onto
`[0, count)` (`gcls_eq_iff`, `gcls_lt`, `exists_gcls_eq`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

section Generic

variable (N : ℕ) (valid : ℕ → Bool) (rel : ℕ → ℕ → Bool)

/-- The representative of `a`: the first slot `a' < N` that is valid and related to `a`
(`N` if there is none). -/
def grep (a : ℕ) : ℕ := ffind N fun a' => valid a' && rel a' a

/-- `a` is valid and is the first slot of its class (its own representative). -/
def gfirst (a : ℕ) : Bool := valid a && decide (grep N valid rel a = a)

/-- The class number of `a`: the number of class-first slots below the representative of `a`. -/
def gcls (a : ℕ) : ℕ := countBelow (grep N valid rel a) (gfirst N valid rel)

theorem gfirst_spec {N : ℕ} {valid : ℕ → Bool} {rel : ℕ → ℕ → Bool} {a : ℕ} (h : gfirst N valid rel a = true) :
    valid a = true ∧ grep N valid rel a = a := by
  unfold gfirst at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem gcls_of_gfirst {N : ℕ} {valid : ℕ → Bool} {rel : ℕ → ℕ → Bool} {a : ℕ} (h : gfirst N valid rel a = true) :
    gcls N valid rel a = countBelow a (gfirst N valid rel) := by
  unfold gcls
  rw [(gfirst_spec h).2]

variable {N valid rel} {α : Type*} {key : ℕ → α}
  (hrel : ∀ a b, valid a = true → valid b = true → (rel a b = true ↔ key a = key b))
  (hlt : ∀ a, valid a = true → a < N)
include hrel hlt

theorem grep_spec {a : ℕ} (ha : valid a = true) :
    grep N valid rel a ≤ a ∧ valid (grep N valid rel a) = true ∧
      key (grep N valid rel a) = key a := by
  have hself : (valid a && rel a a) = true := by
    simp [ha, (hrel a a ha ha).2 rfl]
  have hle := ffind_le_of (p := fun a' => valid a' && rel a' a) (hlt a ha) hself
  have hex : ∃ i < N, (valid i && rel i a) = true := ⟨a, hlt a ha, hself⟩
  have hp := ffind_prop_of_exists hex
  simp only [Bool.and_eq_true] at hp
  exact ⟨hle, hp.1, (hrel _ _ hp.1 ha).1 hp.2⟩

theorem grep_eq_iff {a b : ℕ} (ha : valid a = true) (hb : valid b = true) :
    grep N valid rel a = grep N valid rel b ↔ key a = key b := by
  constructor
  · intro h
    have h1 := (grep_spec hrel hlt ha).2.2
    have h2 := (grep_spec hrel hlt hb).2.2
    rw [← h1, ← h2, h]
  · intro h
    unfold grep
    refine ffind_congr fun i _ => ?_
    cases hv : valid i
    · rfl
    · simp only [Bool.true_and]
      rw [Bool.eq_iff_iff, hrel i a hv ha, hrel i b hv hb, h]

theorem gfirst_grep {a : ℕ} (ha : valid a = true) : gfirst N valid rel (grep N valid rel a) = true := by
  obtain ⟨-, hv, hk⟩ := grep_spec hrel hlt ha
  unfold gfirst
  simp only [hv, Bool.true_and, decide_eq_true_eq]
  exact (grep_eq_iff hrel hlt hv ha).2 hk

theorem gcls_eq_iff {a b : ℕ} (ha : valid a = true) (hb : valid b = true) :
    gcls N valid rel a = gcls N valid rel b ↔ key a = key b := by
  rw [← grep_eq_iff hrel hlt ha hb]
  unfold gcls
  exact ⟨countBelow_inj (gfirst_grep hrel hlt ha) (gfirst_grep hrel hlt hb),
    fun h => by rw [h]⟩

theorem gcls_lt {a : ℕ} (ha : valid a = true) :
    gcls N valid rel a < countBelow N (gfirst N valid rel) := by
  obtain ⟨hle, hv, -⟩ := grep_spec hrel hlt ha
  exact countBelow_lt (hlt _ hv) (gfirst_grep hrel hlt ha)

theorem exists_gcls_eq {i : ℕ} (hi : i < countBelow N (gfirst N valid rel)) :
    ∃ a < N, valid a = true ∧ gfirst N valid rel a = true ∧ gcls N valid rel a = i := by
  obtain ⟨a, ha, hf, hc⟩ := exists_countBelow_eq hi
  exact ⟨a, ha, (gfirst_spec hf).1, hf, by rw [gcls_of_gfirst hf, hc]⟩

/-- The class number of the representative is the class number. -/
theorem gcls_grep {a : ℕ} (ha : valid a = true) :
    gcls N valid rel (grep N valid rel a) = gcls N valid rel a := by
  obtain ⟨-, hv, hk⟩ := grep_spec hrel hlt ha
  exact (gcls_eq_iff hrel hlt hv ha).2 hk

end Generic

/-! ## The emitter's two numberings are instances -/

variable {Pa : Params} {I : BundledThreeLin}

theorem repA_eq : repA Pa I = grep (nAS Pa I) (validA Pa I) (foldA Pa I) := rfl
theorem isFirstA_eq : isFirstA Pa I = gfirst (nAS Pa I) (validA Pa I) (foldA Pa I) := rfl
theorem clsA_eq : clsA Pa I = gcls (nAS Pa I) (validA Pa I) (foldA Pa I) := rfl
theorem numA_eq : numA Pa I = countBelow (nAS Pa I) (gfirst (nAS Pa I) (validA Pa I) (foldA Pa I)) :=
  rfl
theorem repB_eq : repB Pa I = grep (nBS Pa I) (validB Pa I) (beqB Pa I) := rfl
theorem clsB_eq : clsB Pa I = gcls (nBS Pa I) (validB Pa I) (beqB Pa I) := rfl
theorem numB_eq : numB Pa I = countBelow (nBS Pa I) (gfirst (nBS Pa I) (validB Pa I) (beqB Pa I)) :=
  rfl

theorem NA_pos_of {c : ℕ} (h : c < NA Pa) : 0 < NA Pa := lt_of_le_of_lt (Nat.zero_le _) h

theorem validA_lt {a : ℕ} (ha : validA Pa I a = true) : a < nAS Pa I := by
  obtain ⟨ht, hc⟩ := validA_spec ha
  have htl := (validT_spec ht).1
  have hNA := NA_pos_of hc.1
  unfold nAS NT
  unfold aT at htl
  have h1 : a / NA Pa < I.m ^ Pa.k := htl
  have h2 := Nat.div_add_mod a (NA Pa)
  have h3 : a % NA Pa < NA Pa := Nat.mod_lt _ hNA
  nlinarith

theorem validB_lt {b : ℕ} (hb : validB Pa I b = true) : b < nBS Pa I := by
  obtain ⟨ht, hc⟩ := validB_spec hb
  have htl := (validT_spec ht).1
  have hNB : 0 < NB Pa := lt_of_le_of_lt (Nat.zero_le _) hc.1
  have hNR : 0 < NR Pa := by unfold NR; positivity
  unfold nBS NT
  unfold bT at htl
  have h1 : b / (NR Pa * NB Pa) < I.m ^ Pa.k := htl
  have h2 := Nat.div_add_mod b (NR Pa * NB Pa)
  have h3 : b % (NR Pa * NB Pa) < NR Pa * NB Pa := Nat.mod_lt _ (by positivity)
  have h4 : NR Pa * NB Pa * (b / (NR Pa * NB Pa) + 1) ≤ NR Pa * NB Pa * I.m ^ Pa.k :=
    Nat.mul_le_mul_left _ h1
  calc b < NR Pa * NB Pa * (b / (NR Pa * NB Pa) + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ NR Pa * NB Pa * I.m ^ Pa.k := h4
    _ = I.m ^ Pa.k * NR Pa * NB Pa := by ring

variable (hk : 0 < Pa.k) (hthin : I.inst.PairwiseThin)

open Classical in
/-- The key of an A-slot: the folded A-vertex `FoldedVertex.mk (aV …)` of a valid slot, `none`
off the valid slots. Two valid slots are related by `foldA` iff their keys agree (`keyA_rel`). -/
def keyA (a : ℕ) : Option (FoldedVertex hthin Pa.k (Pa.e + 1)) :=
  if h : validA Pa I a = true then some (FoldedVertex.mk (aV hk h)) else none

theorem keyA_rel : ∀ a b, validA Pa I a = true → validA Pa I b = true →
    (foldA Pa I a b = true ↔ keyA hk hthin a = keyA hk hthin b) := by
  intro a b ha hb
  unfold keyA
  rw [dif_pos ha, dif_pos hb, foldA_iff hk ha hb, Option.some_inj, FoldedVertex.mk_eq_mk_iff]

open Classical in
/-- The key of a B-slot: its B-vertex `bV …` if the slot is valid, `none` otherwise. Two valid
slots are related by `beqB` iff their keys agree (`keyB_rel`). -/
def keyB (b : ℕ) : Option (BVertex (Fin I.n) (Pa.e + 1)) :=
  if h : validB Pa I b = true then some (bV hk h) else none

theorem keyB_rel : ∀ a b, validB Pa I a = true → validB Pa I b = true →
    (beqB Pa I a b = true ↔ keyB (I := I) hk a = keyB (I := I) hk b) := by
  intro a b ha hb
  unfold keyB
  rw [dif_pos ha, dif_pos hb, beqB_iff hk ha hb, Option.some_inj]

end Hardness.BhangaleKhot.Poly.FE
