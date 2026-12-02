import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Games.FeigeKilian.McKayWormald.Selectors.Cutoffs

/-!
# McKay--Wormald: explicit regular-graph witnesses

The selector positivity lemmas need a simple `d`-regular graph on `Fin n`.  This
file constructs one from the parity condition `2 ∣ n * d` and the inequality `d < n`, which
holds eventually when `d = o(√n)`.  The construction is the circulant graph (additive Cayley
graph) on `ZMod n` with a symmetric jump set of size `d` not containing `0`, transported back to
`Fin n`.  For even `d` the jumps are `±1, …, ±d/2`; for odd `d` (so `n` is even) the jump `n/2`
is added to the jumps for `d - 1`.
-/

open Set

namespace SimpleGraph

noncomputable section

open Classical

lemma zmod_nat_injective_of_lt
    {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- For a symmetric set `s` not containing `0`, translation by `v` identifies `s` with the
neighbor set of `v` in the additive Cayley graph `addCayley s`. -/
def addCayleyNeighborEquiv
    {G : Type*} [AddGroup G] (s : Finset G) (v : G)
    (hsymm : ∀ z, z ∈ s ↔ -z ∈ s)
    (hzero : (0 : G) ∉ s) :
    (s : Set G) ≃ (addCayley (s : Set G)).neighborSet v where
  toFun z := ⟨v + z.1, by
    rw [mem_neighborSet, addCayley_adj]
    constructor
    · intro hv
      have hz0 : z.1 = 0 := by
        apply add_left_cancel (a := v)
        simpa using hv
      exact (hzero (hz0 ▸ z.2)).elim
    · left
      simp⟩
  invFun w := ⟨-v + w.1, by
    have hw := (mem_neighborSet (addCayley (s : Set G)) v w.1).mp w.2
    rw [addCayley_adj] at hw
    rcases hw.2 with h | h
    · exact h
    · apply (hsymm (-v + w.1)).2
      simpa [neg_add_rev] using h⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv w := by
    apply Subtype.ext
    simp

/-- The neighbor set of `e v` in `C` is equivalent to the neighbor set of `v` in the pulled-back
graph `C.comap e`. -/
def neighborComapEquiv
    {V W : Type*} (e : V ≃ W) (C : SimpleGraph W) (v : V) :
    C.neighborSet (e v) ≃ (C.comap e).neighborSet v where
  toFun w := ⟨e.symm w.1, by
    have hw := (mem_neighborSet C (e v) w.1).mp w.2
    rw [mem_neighborSet, comap_adj]
    simpa using hw⟩
  invFun z := ⟨e z.1, by
    have hz := (mem_neighborSet (C.comap e) v z.1).mp z.2
    rw [comap_adj] at hz
    exact (mem_neighborSet C (e v) (e z.1)).mpr hz⟩
  left_inv w := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    simp

/-- The bijection `Fin n ≃ ZMod n` sending `i` to its residue, for `0 < n`. -/
def finToZModEquiv (n : ℕ) (hn : 0 < n) : Fin n ≃ ZMod n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply Equiv.ofBijective (fun i : Fin n => (i.1 : ZMod n))
  constructor
  · intro i j hij
    apply Fin.ext
    exact zmod_nat_injective_of_lt i.isLt j.isLt hij
  · intro z
    refine ⟨⟨z.val, z.val_lt⟩, ?_⟩
    change (z.val : ZMod n) = z
    rw [ZMod.natCast_val, ZMod.cast_id]

/-- For a symmetric jump set `s ⊆ ZMod n` not containing `0`, each neighbor set of the circulant
graph pulled back to `Fin n` is equivalent to `s`. -/
def comap_addCayley_neighborEquiv
    {n : ℕ} (hn : 0 < n) (s : Finset (ZMod n))
    (hsymm : ∀ z, z ∈ s ↔ -z ∈ s)
    (hzero : (0 : ZMod n) ∉ s) :
    ∀ v : Fin n,
      (s : Set (ZMod n)) ≃
        ((addCayley (s : Set (ZMod n))).comap
          (finToZModEquiv n hn)).neighborSet v := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro v
  let e : Fin n ≃ ZMod n := finToZModEquiv n hn
  let C : SimpleGraph (ZMod n) := addCayley (s : Set (ZMod n))
  let heq :
      (s : Set (ZMod n)) ≃ (C.comap e).neighborSet v :=
    (addCayleyNeighborEquiv s (e v) hsymm hzero).trans
      (neighborComapEquiv e C v)
  simpa [C, e] using heq

end
end SimpleGraph

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- The jump set `{±1, …, ±(d / 2)}` in `ZMod n`; it has `d` elements when `d` is even and
`d < n`. -/
def evenJumpFinset (n d : ℕ) : Finset (ZMod n) :=
  let p : Finset ℕ := Finset.Icc 1 (d / 2)
  Finset.image (fun a : ℕ => (a : ZMod n)) p ∪
    Finset.image (fun a : ℕ => -(a : ZMod n)) p

lemma evenJumpFinset_card
    {n d : ℕ} (hdegn : d < n) (hd : 2 ∣ d) :
    (evenJumpFinset n d).card = d := by
  let k := d / 2
  let p : Finset ℕ := Finset.Icc 1 k
  let pos : Finset (ZMod n) := Finset.image (fun a : ℕ => (a : ZMod n)) p
  let neg : Finset (ZMod n) := Finset.image (fun a : ℕ => -(a : ZMod n)) p
  have hdk : 2 * k = d := Nat.mul_div_cancel' hd
  have hklt : k < n := by omega
  have hpos_inj : Set.InjOn (fun a : ℕ => (a : ZMod n)) (↑p : Set ℕ) := by
    intro a ha b hb hab
    change a ∈ p at ha
    change b ∈ p at hb
    have ha' : 1 ≤ a ∧ a ≤ k := by simpa [p] using ha
    have hb' : 1 ≤ b ∧ b ≤ k := by simpa [p] using hb
    exact SimpleGraph.zmod_nat_injective_of_lt (n := n) (by omega) (by omega) hab
  have hneg_inj : Set.InjOn (fun a : ℕ => -(a : ZMod n)) (↑p : Set ℕ) := by
    intro a ha b hb hab
    apply hpos_inj ha hb
    simpa using congrArg Neg.neg hab
  have hpos_card : pos.card = p.card := by
    exact Finset.card_image_iff.mpr hpos_inj
  have hneg_card : neg.card = p.card := by
    exact Finset.card_image_iff.mpr hneg_inj
  have hdisjoint : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro z hzpos hzneg
    rcases Finset.mem_image.mp hzpos with ⟨a, ha, hza⟩
    rcases Finset.mem_image.mp hzneg with ⟨b, hb, hzb⟩
    have ha' : 1 ≤ a ∧ a ≤ k := by simpa [p] using ha
    have hb' : 1 ≤ b ∧ b ≤ k := by simpa [p] using hb
    have hab : (a : ZMod n) = -(b : ZMod n) := hza.trans hzb.symm
    have hsum0 : ((a + b : ℕ) : ZMod n) = 0 := by
      simp [hab]
    have hdiv : n ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) n).mp hsum0
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdiv
  change (pos ∪ neg).card = d
  rw [Finset.card_union_of_disjoint hdisjoint, hpos_card, hneg_card]
  have hp : p.card = k := by
    simp [p]
  rw [hp]
  omega

lemma evenJumpFinset_neg_mem (n d : ℕ) :
    ∀ z, z ∈ evenJumpFinset n d ↔ -z ∈ evenJumpFinset n d := by
  let k := d / 2
  let p : Finset ℕ := Finset.Icc 1 k
  let pos : Finset (ZMod n) := Finset.image (fun a : ℕ => (a : ZMod n)) p
  let neg : Finset (ZMod n) := Finset.image (fun a : ℕ => -(a : ZMod n)) p
  have hforward : ∀ z, z ∈ pos ∪ neg → -z ∈ pos ∪ neg := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_image.mp hz with ⟨a, ha, hza⟩
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨a, ha, by
        simpa using congrArg Neg.neg hza⟩)
    · rcases Finset.mem_image.mp hz with ⟨a, ha, hza⟩
      apply Finset.mem_union.mpr
      have hza' : (a : ZMod n) = -z := by
        simpa using congrArg Neg.neg hza
      exact Or.inl (Finset.mem_image.mpr ⟨a, ha, hza'⟩)
  have hsymm : ∀ z, z ∈ pos ∪ neg ↔ -z ∈ pos ∪ neg := by
    intro z
    constructor
    · exact hforward z
    · intro hz
      have h := hforward (-z) hz
      simpa using h
  change ∀ z, z ∈ pos ∪ neg ↔ -z ∈ pos ∪ neg
  exact hsymm

lemma evenJumpFinset_zero_not_mem
    {n d : ℕ} (hdegn : d < n) :
    (0 : ZMod n) ∉ evenJumpFinset n d := by
  let k := d / 2
  let p : Finset ℕ := Finset.Icc 1 k
  let pos : Finset (ZMod n) := Finset.image (fun a : ℕ => (a : ZMod n)) p
  let neg : Finset (ZMod n) := Finset.image (fun a : ℕ => -(a : ZMod n)) p
  have hklt : k < n := by omega
  have hpos : (0 : ZMod n) ∉ pos := by
    intro hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, hza⟩
    have ha' : 1 ≤ a ∧ a ≤ k := by simpa [p] using ha
    have hdiv : n ∣ a := (ZMod.natCast_eq_zero_iff a n).mp hza
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdiv
  have hneg : (0 : ZMod n) ∉ neg := by
    intro hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, hza⟩
    have ha' : 1 ≤ a ∧ a ≤ k := by simpa [p] using ha
    have hzero : (a : ZMod n) = 0 := neg_eq_zero.mp hza
    have hdiv : n ∣ a := (ZMod.natCast_eq_zero_iff a n).mp hzero
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdiv
  change (0 : ZMod n) ∉ pos ∪ neg
  intro hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact hpos hz
  · exact hneg hz

lemma evenJumpFinset_mem_iff
    {n d z : ℕ} :
    (z : ZMod n) ∈ evenJumpFinset n d ↔
      (∃ a ∈ Finset.Icc 1 (d / 2), (z : ZMod n) = (a : ZMod n)) ∨
      (∃ a ∈ Finset.Icc 1 (d / 2), (z : ZMod n) = -(a : ZMod n)) := by
  simp [evenJumpFinset, eq_comm]

lemma evenJumpFinset_half_not_mem
    {n d : ℕ} (hn : 0 < n) (hdegn : d < n) (hnEven : 2 ∣ n) :
    ((n / 2 : ℕ) : ZMod n) ∉ evenJumpFinset n d := by
  have hn2 : 1 < n := by
    rcases hnEven with ⟨m, hm⟩
    omega
  have hhalf_pos : 0 < n / 2 := Nat.div_pos (by omega) (by omega)
  have hhalf_lt : n / 2 < n := Nat.div_lt_self hn (by omega)
  intro hz
  rcases (evenJumpFinset_mem_iff).mp hz with hz | hz
  · rcases hz with ⟨a, ha, hza⟩
    have ha' : 1 ≤ a ∧ a ≤ d / 2 := by simpa using ha
    have haa : a = n / 2 := by
      apply SimpleGraph.zmod_nat_injective_of_lt (n := n) (by omega) hhalf_lt
      exact hza.symm
    omega
  · rcases hz with ⟨a, ha, hza⟩
    have ha' : 1 ≤ a ∧ a ≤ d / 2 := by simpa using ha
    have hsum0 : ((a + n / 2 : ℕ) : ZMod n) = 0 := by
      simp [hza]
    have hdiv : n ∣ a + n / 2 :=
      (ZMod.natCast_eq_zero_iff (a + n / 2) n).mp hsum0
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdiv

lemma oddJumpFinset_card
    {n d : ℕ} (hn : 0 < n) (hdegn : d < n)
    (hd : ¬2 ∣ d) (hnEven : 2 ∣ n) :
    (evenJumpFinset n (d - 1) ∪ {((n / 2 : ℕ) : ZMod n)}).card = d := by
  have hodd : Odd d := by
    rcases Nat.even_or_odd d with he | ho
    · rcases he with ⟨k, hk⟩
      exfalso
      apply hd
      refine ⟨k, ?_⟩
      omega
    · exact ho
  rcases hodd with ⟨k, hk⟩
  have hdm1 : 2 ∣ d - 1 := by
    refine ⟨k, ?_⟩
    omega
  have hdegnm1 : d - 1 < n := by omega
  have hhalf_not :
      ((n / 2 : ℕ) : ZMod n) ∉ evenJumpFinset n (d - 1) :=
    evenJumpFinset_half_not_mem hn hdegnm1 hnEven
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hhalf_not)]
  rw [evenJumpFinset_card hdegnm1 hdm1, Finset.card_singleton]
  omega

lemma oddJumpFinset_neg_mem
    {n d : ℕ} (hdegn : d < n)
    (hd : ¬2 ∣ d) :
    2 ∣ n →
    ∀ z, z ∈ evenJumpFinset n (d - 1) ∪ {((n / 2 : ℕ) : ZMod n)} ↔
      -z ∈ evenJumpFinset n (d - 1) ∪ {((n / 2 : ℕ) : ZMod n)} := by
  intro hnEven
  have hodd : Odd d := by
    rcases Nat.even_or_odd d with he | ho
    · rcases he with ⟨k, hk⟩
      exfalso
      apply hd
      refine ⟨k, ?_⟩
      omega
    · exact ho
  rcases hodd with ⟨k, hk⟩
  have hdm1 : 2 ∣ d - 1 := by
    refine ⟨k, ?_⟩
    omega
  have hdegnm1 : d - 1 < n := by omega
  have hhalf_neg :
      -((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
    apply neg_eq_iff_add_eq_zero.mpr
    have hdouble : n / 2 + n / 2 = n := by
      rcases hnEven with ⟨m, hm⟩
      omega
    rw [← Nat.cast_add, hdouble]
    simp
  have hforward :
      ∀ z, z ∈ evenJumpFinset n (d - 1) ∪ {((n / 2 : ℕ) : ZMod n)} →
        -z ∈ evenJumpFinset n (d - 1) ∪ {((n / 2 : ℕ) : ZMod n)} := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · apply Finset.mem_union.mpr
      exact Or.inl ((evenJumpFinset_neg_mem n (d - 1)) z |>.mp hz)
    · have hz' : z = ((n / 2 : ℕ) : ZMod n) := by simpa using hz
      apply Finset.mem_union.mpr
      exact Or.inr (by simp [hz', hhalf_neg])
  intro z
  constructor
  · exact hforward z
  · intro hz
    have h := hforward (-z) hz
    simpa using h

lemma oddJumpFinset_zero_not_mem
    {n d : ℕ} (hn : 0 < n) (hdegn : d < n)
    (hd : ¬2 ∣ d) :
    2 ∣ n →
    (0 : ZMod n) ∉ evenJumpFinset n (d - 1) ∪ {((n / 2 : ℕ) : ZMod n)} := by
  intro hnEven
  have hodd : Odd d := by
    rcases Nat.even_or_odd d with he | ho
    · rcases he with ⟨k, hk⟩
      exfalso
      apply hd
      refine ⟨k, ?_⟩
      omega
    · exact ho
  rcases hodd with ⟨k, hk⟩
  have hdm1 : 2 ∣ d - 1 := by
    refine ⟨k, ?_⟩
    omega
  have hdegnm1 : d - 1 < n := by omega
  have hhalf_pos : 0 < n / 2 := Nat.div_pos (by
    rcases hnEven with ⟨m, hm⟩
    omega) (by omega)
  have hhalf_lt : n / 2 < n := Nat.div_lt_self hn (by omega)
  have hhalf_ne_zero : ((n / 2 : ℕ) : ZMod n) ≠ 0 := by
    intro hzero
    have hdiv : n ∣ n / 2 :=
      (ZMod.natCast_eq_zero_iff (n / 2) n).mp hzero
    exact (Nat.not_dvd_of_pos_of_lt hhalf_pos hhalf_lt) hdiv
  intro hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact evenJumpFinset_zero_not_mem hdegnm1 hz
  · have hz' : (0 : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by simpa using hz
    exact hhalf_ne_zero hz'.symm

/-- If `0 < n`, `d < n` and `n d` is even, there is a symmetric subset of `ZMod n` of size `d` not
containing `0`. -/
theorem exists_symmetric_jump_finset
    {n d : ℕ} (hn : 0 < n) (hdegn : d < n) (hpar : 2 ∣ n * d) :
    ∃ s : Finset (ZMod n), s.card = d ∧
      (∀ z, z ∈ s ↔ -z ∈ s) ∧ (0 : ZMod n) ∉ s := by
  by_cases hd : 2 ∣ d
  · exact ⟨evenJumpFinset n d, evenJumpFinset_card hdegn hd,
      evenJumpFinset_neg_mem n d, evenJumpFinset_zero_not_mem hdegn⟩
  · have hnEven : 2 ∣ n := (Nat.prime_two.dvd_mul.mp hpar).resolve_right hd
    exact ⟨evenJumpFinset n (d - 1) ∪ {((n / 2 : ℕ) : ZMod n)},
      oddJumpFinset_card hn hdegn hd hnEven,
      oddJumpFinset_neg_mem hdegn hd hnEven,
      oddJumpFinset_zero_not_mem hn hdegn hd hnEven⟩

/-- If `0 < n`, `d < n` and `n d` is even, there is a `d`-regular simple graph on `Fin n`. -/
theorem exists_simpleRegularGraph_of_parity_degree_lt
    {n d : ℕ} (hn : 0 < n) (hdegn : d < n) (hpar : 2 ∣ n * d) :
    ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree d := by
  rcases exists_symmetric_jump_finset hn hdegn hpar with ⟨s, hsCard, hsymm, hzero⟩
  let fintypeS : Fintype (s : Set (ZMod n)) := s.fintypeCoeSort
  let G : SimpleGraph (Fin n) :=
    (SimpleGraph.addCayley (s : Set (ZMod n))).comap
      (SimpleGraph.finToZModEquiv n hn)
  refine ⟨G, ?_⟩
  intro v
  have heq : (s : Set (ZMod n)) ≃ G.neighborSet v := by
    simpa [G] using SimpleGraph.comap_addCayley_neighborEquiv hn s hsymm hzero v
  calc
    @SimpleGraph.degree (Fin n) G v
        ((fun v => @Subtype.fintype (Fin n) (Membership.mem (G.neighborSet v))
          (fun a => @SimpleGraph.neighborSet.memDecidable (Fin n) G v
            (fun a b => Classical.propDecidable (G.Adj a b)) a)
          (Fin.fintype n)) v) =
      @Fintype.card (G.neighborSet v)
        ((fun v => @Subtype.fintype (Fin n) (Membership.mem (G.neighborSet v))
          (fun a => @SimpleGraph.neighborSet.memDecidable (Fin n) G v
            (fun a b => Classical.propDecidable (G.Adj a b)) a)
          (Fin.fintype n)) v) :=
      (@SimpleGraph.card_neighborSet_eq_degree _ G v
        ((fun v => @Subtype.fintype (Fin n) (Membership.mem (G.neighborSet v))
          (fun a => @SimpleGraph.neighborSet.memDecidable (Fin n) G v
            (fun a b => Classical.propDecidable (G.Adj a b)) a)
          (Fin.fintype n)) v)).symm
    _ = @Fintype.card (s : Set (ZMod n)) fintypeS :=
      @Fintype.card_congr _ _
        ((fun v => @Subtype.fintype (Fin n) (Membership.mem (G.neighborSet v))
          (fun a => @SimpleGraph.neighborSet.memDecidable (Fin n) G v
            (fun a b => Classical.propDecidable (G.Adj a b)) a)
          (Fin.fintype n)) v)
        fintypeS heq.symm
    _ = s.card := by
      exact @Fintype.card_coe (ZMod n) s fintypeS
    _ = d := hsCard

/-- If `n d` is eventually even and `d = o(√n)`, then eventually there is a `d`-regular simple
graph on `Fin n`. -/
theorem eventually_exists_simpleRegularGraph_of_parity_degreeLittleO
    (d : ℕ → ℕ)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree (d n) := by
  have hratio := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hratio_lt : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) / (n : ℝ) < (1 : ℝ) :=
    (tendsto_order.1 hratio).2 _ (by norm_num)
  filter_upwards [hN, hratio_lt, eventually_gt_atTop (0 : ℕ)] with n hpar hlt hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdreal : (d n : ℝ) < (n : ℝ) := by
    have h := (div_lt_iff₀ hnreal).mp hlt
    simpa using h
  have hdn : d n < n := by exact_mod_cast hdreal
  exact exists_simpleRegularGraph_of_parity_degree_lt hn hdn hpar

end
end
end Games.FeigeKilian
