import UniqueGames.DKKMS.AgreementTest.QListBound
import UniqueGames.DKKMS.ListDecoding.FlagSampling
import UniqueGames.DKKMS.Completeness.Counting
import UniqueGames.DKKMS.Reduction.BadEdge

/-!
# Many good zoom-ins from the main hypothesis

Dinur–Khot–Kindler–Minzer–Safra (DKKMS), §3.3, show that their main hypothesis, which gives one
good zoom-in/zoom-out pair `(Q, W)` for every assignment with `agr(F) ≥ δ`, implies that a
fraction `α(ℓ) > 0` of all `q`-dimensional `Q` are good. This file proves that implication,
`exists_many_good_zoomIns_of_main`, with the hypothesis as a parameter;
`UniqueGames.DKKMS.exists_many_good_zoomIns` instantiates it.

The proof rerandomizes the table on the union of the stars of the good `Q`. That union is small
when there are few good `Q` (`card_coveredSpaces_mul_pow_le`), so the agreement value drops by
little (`agr_le_replaceOn_add_density`), while a single replacement table is sparse on every
relevant window (`exists_table_with_small_qwindow_agreement`). Applying the hypothesis to the new
table then gives a contradiction.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-! ## The set of table coordinates touched by a family of zoom-ins -/

open Boolean Grassmann
open Classical in
/-- The `ell`-spaces containing at least one member of `G`. -/
def coveredSpaces {ell q : ℕ} (G : Finset (GrVertex q V)) : Finset (GrVertex ell V) :=
  G.biUnion fun Q => zoom ell (Q : Submodule F2 V) ⊤

/-- The coarse Grassmann estimates used in the paper imply the cleared-denominator incidence
bound `|Zoom[Q,top]| 2^(qn) ≤ |Gr(X,ell)| 2^(ell²)`. -/
theorem card_zoom_top_mul_pow_le {ell q n : ℕ} (hn : Module.finrank F2 V = n)
    (hqell : q ≤ ell) (helln : ell ≤ n) (Q : GrVertex q V) :
    (zoom ell (Q : Submodule F2 V) ⊤).card * 2 ^ (q * n)
      ≤ Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2) := by
  have hzoom : (zoom ell (Q : Submodule F2 V) ⊤).card = grCard (n - q) (ell - q) := by
    rw [card_zoom_eq_grCard le_top Q.2 hqell, finrank_top, hn]
  have htop : (zoom ell (Q : Submodule F2 V) ⊤).card
      ≤ 2 ^ ((n - q) * (ell - q)) := by
    rw [hzoom]
    exact grCard_le_two_pow_mul _ _
  have hwhole : 2 ^ (ell * (n - ell)) ≤ Fintype.card (GrVertex ell V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_grCard hn]
    exact pow_le_grCard ell n helln
  have hexp : (n - q) * (ell - q) + q * n ≤ ell * (n - ell) + ell ^ 2 := by
    calc
      (n - q) * (ell - q) + q * n
          ≤ (n - q) * (ell - q) + q * n + q * (ell - q) := Nat.le_add_right _ _
      _ = n * ell := by
        have hnq : n - q + q = n := Nat.sub_add_cancel (le_trans hqell helln)
        have hellq : ell - q + q = ell := Nat.sub_add_cancel hqell
        calc
          (n - q) * (ell - q) + q * n + q * (ell - q)
              = ((n - q) + q) * (ell - q) + q * n := by ring
          _ = n * (ell - q) + q * n := by rw [hnq]
          _ = n * (ell - q) + n * q := by rw [Nat.mul_comm q n]
          _ = n * ((ell - q) + q) := by rw [Nat.mul_add]
          _ = n * ell := by rw [hellq]
      _ = ell * (n - ell) + ell ^ 2 := by
        rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel helln, Nat.mul_comm]
  calc (zoom ell (Q : Submodule F2 V) ⊤).card * 2 ^ (q * n)
      ≤ 2 ^ ((n - q) * (ell - q)) * 2 ^ (q * n) := Nat.mul_le_mul_right _ htop
    _ = 2 ^ ((n - q) * (ell - q) + q * n) := by rw [pow_add]
    _ ≤ 2 ^ (ell * (n - ell) + ell ^ 2) := Nat.pow_le_pow_right (by omega) hexp
    _ = 2 ^ (ell * (n - ell)) * 2 ^ (ell ^ 2) := by rw [pow_add]
    _ ≤ Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2) :=
      Nat.mul_le_mul_right _ hwhole

open Boolean Grassmann
open Classical in
/-- A union of `G` zoom-in stars satisfies the same incidence bound, with the factor `|G|`. -/
theorem card_coveredSpaces_mul_pow_le {ell q n : ℕ} (hn : Module.finrank F2 V = n)
    (hqell : q ≤ ell) (helln : ell ≤ n) (G : Finset (GrVertex q V)) :
    (coveredSpaces (ell := ell) G).card * 2 ^ (q * n)
      ≤ G.card * Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2) := by
  classical
  have hsum : (coveredSpaces (ell := ell) G).card
      ≤ ∑ Q ∈ G, (zoom ell (Q : Submodule F2 V) ⊤).card := Finset.card_biUnion_le
  calc (coveredSpaces (ell := ell) G).card * 2 ^ (q * n)
      ≤ (∑ Q ∈ G, (zoom ell (Q : Submodule F2 V) ⊤).card) * 2 ^ (q * n) :=
        Nat.mul_le_mul_right _ hsum
    _ = ∑ Q ∈ G, (zoom ell (Q : Submodule F2 V) ⊤).card * 2 ^ (q * n) := by
      rw [Finset.sum_mul]
    _ ≤ ∑ _Q ∈ G, Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2) := by
      exact Finset.sum_le_sum fun Q _ => card_zoom_top_mul_pow_le hn hqell helln Q
    _ = G.card * (Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2)) := by
      rw [Finset.sum_const_nat]
      simp
    _ = G.card * Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2) := by ring

/-! ## One table sparse on a finite family of varying windows -/

open Grassmann
open Classical in
/-- If every window has at least `L` coordinates and the family has fewer than `2^L` members,
one table agrees with the prescribed target on at most a `2 / ell` fraction of every window.
This is the union bound over windows used in the rerandomization step. -/
theorem exists_assignment_sparse_on_windows {I : Type*} [DecidableEq I] {ell : ℕ}
    (hell : 0 < ell) (T : Finset I)
    (window : I → Finset (GrVertex ell V))
    (target : I → ∀ N : GrVertex ell V, VertexFun N) (L : ℕ)
    (hwindow : ∀ i ∈ T, L ≤ (window i).card) (hT : T.card < 2 ^ L) :
    ∃ D : Assignment ell V, ∀ i ∈ T,
      (((window i).filter fun N => D N = target i N).card : ℝ)
        ≤ (2 / (ell : ℝ)) * (window i).card := by
  classical
  let : Fintype (GrVertex ell V) := Fintype.ofFinite _
  let (N : GrVertex ell V) : Fintype (VertexFun N) := Fintype.ofFinite _
  let : Fintype (Assignment ell V) := by
    unfold Assignment
    infer_instance
  let k : I → ℕ := fun i => ⌊(2 / (ell : ℝ)) * (window i).card⌋₊ + 1
  let bad : I → Finset (Assignment ell V) := fun i =>
    Finset.univ.filter fun D => k i ≤ ((window i).filter fun N => D N = target i N).card
  set Tot := Fintype.card (Assignment ell V) with hTot
  have hTotpos : 0 < Tot := Fintype.card_pos_iff.2 ⟨fun _ => 0⟩
  have hbad : ∀ i ∈ T, (bad i).card * 2 ^ L ≤ Tot := by
    intro i hi
    let m := (window i).card
    have hm : L ≤ m := hwindow i hi
    have hkexp : m + L < ell * k i := by
      have hkgt : (2 / (ell : ℝ)) * m < (k i : ℝ) := by
        dsimp [k]
        push_cast
        exact Nat.lt_floor_add_one _
      have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
      have htwo : (2 : ℝ) * m < ell * k i := by
        calc
          (2 : ℝ) * m = ell * ((2 / (ell : ℝ)) * m) := by field_simp
          _ < ell * k i := mul_lt_mul_of_pos_left hkgt hellR
      have htwoN : 2 * m < ell * k i := by exact_mod_cast htwo
      omega
    have hb₀ := card_agree_ge_assignment_le (window i) (target i) (k i)
    have hcardTot : Fintype.card ((N : GrVertex ell V) → VertexFun N) = Tot := by
      rw [hTot]
      exact Fintype.card_congr (Equiv.refl _)
    rw [hcardTot] at hb₀
    change (bad i).card * (2 ^ ell) ^ k i ≤ m.choose (k i) * Tot at hb₀
    have hb₁ : (bad i).card * 2 ^ (ell * k i) ≤ 2 ^ m * Tot := by
      rw [pow_mul]
      exact le_trans hb₀ (Nat.mul_le_mul_right Tot (choose_le_two_pow m (k i)))
    have hpowexp : 2 ^ (m + L) ≤ 2 ^ (ell * k i) :=
      Nat.pow_le_pow_right (by omega) (le_of_lt hkexp)
    have hb₂ : (bad i).card * (2 ^ L * 2 ^ m) ≤ Tot * 2 ^ m := by
      calc
        (bad i).card * (2 ^ L * 2 ^ m) = (bad i).card * 2 ^ (m + L) := by
          rw [pow_add]
          ring
        _ ≤ (bad i).card * 2 ^ (ell * k i) := Nat.mul_le_mul_left _ hpowexp
        _ ≤ 2 ^ m * Tot := hb₁
        _ = Tot * 2 ^ m := Nat.mul_comm _ _
    have hcancel : (bad i).card * 2 ^ L * 2 ^ m ≤ Tot * 2 ^ m := by
      simpa [mul_assoc] using hb₂
    exact Nat.le_of_mul_le_mul_right hcancel (by positivity)
  have hsum : (∑ i ∈ T, (bad i).card) * 2 ^ L ≤ T.card * Tot := by
    rw [Finset.sum_mul]
    calc
      ∑ i ∈ T, (bad i).card * 2 ^ L ≤ ∑ _i ∈ T, Tot :=
        Finset.sum_le_sum fun i hi => hbad i hi
      _ = T.card * Tot := by rw [Finset.sum_const, smul_eq_mul]
  have hunion : (T.biUnion bad).card < Tot := by
    have hcard := Finset.card_biUnion_le (s := T) (t := bad)
    have hstrict : (∑ i ∈ T, (bad i).card) < Tot := by
      have hmul : (∑ i ∈ T, (bad i).card) * 2 ^ L < Tot * 2 ^ L := by
        calc
          (∑ i ∈ T, (bad i).card) * 2 ^ L ≤ T.card * Tot := hsum
          _ < 2 ^ L * Tot := Nat.mul_lt_mul_of_lt_of_le hT (le_refl Tot) hTotpos
          _ = Tot * 2 ^ L := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul
    exact lt_of_le_of_lt hcard hstrict
  have hne : ((T.biUnion bad)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, ← hTot]
    omega
  obtain ⟨D, hD⟩ := hne
  refine ⟨D, fun i hi => ?_⟩
  have hnotbad : D ∉ bad i := by
    intro hbadD
    exact Finset.mem_compl.1 hD (Finset.mem_biUnion.2 ⟨i, hi, hbadD⟩)
  have hcount : ((window i).filter fun N => D N = target i N).card < k i := by
    by_contra hcon
    push Not at hcon
    exact hnotbad (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
  have hfloor : ((window i).filter fun N => D N = target i N).card
      ≤ ⌊(2 / (ell : ℝ)) * (window i).card⌋₊ := by
    change ((window i).filter fun N => D N = target i N).card
      < ⌊(2 / (ell : ℝ)) * (window i).card⌋₊ + 1 at hcount
    exact Nat.lt_succ_iff.1 hcount
  exact le_trans (by exact_mod_cast hfloor) (Nat.floor_le (by positivity))

open Boolean Grassmann
open Classical in
/-- If `2q + r + 4 ≤ ell` and `ell (q + r + ell) + 1 ≤ n`, one assignment agrees with `p` on at
most a `2 / ell` fraction of every window `Q ≤ L ≤ p.W` with `dim Q = q` and `codim p.W ≤ r`.
These are the windows that the main hypothesis can return. -/
theorem exists_table_with_small_qwindow_agreement {q r ell n : ℕ}
    (hlarge : 2 * q + r + 4 ≤ ell)
    (hn : Module.finrank F2 V = n) (hdim : ell * (q + r + ell) + 1 ≤ n) :
    ∃ D : Assignment ell V, ∀ (Q : GrVertex q V) (p : Pair V),
      (Q : Submodule F2 V) ≤ p.W → submoduleCodim p.W ≤ r →
      ((((zoom ell (Q : Submodule F2 V) p.W).filter fun N => agreesWith D p N = 1).card : ℝ)
        ≤ (2 / (ell : ℝ)) * (zoom ell (Q : Submodule F2 V) p.W).card) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype (Pair V) := Fintype.ofFinite _
  let P := (Finset.univ : Finset (Pair V)).filter fun p => submoduleCodim p.W ≤ r
  let T := ((Finset.univ : Finset (GrVertex q V)).product P).filter fun x =>
    (x.1 : Submodule F2 V) ≤ x.2.W
  let A := (ell - q) * (n - r - ell)
  let L := 2 ^ A
  let window : GrVertex q V × Pair V → Finset (GrVertex ell V) := fun x =>
    zoom ell (x.1 : Submodule F2 V) x.2.W
  let target : GrVertex q V × Pair V → ∀ N : GrVertex ell V, VertexFun N := fun x N =>
    if h : (N : Submodule F2 V) ≤ x.2.W then resLE h x.2.g else 0
  have hellpos : 0 < ell := by omega
  have hprodpos : 0 < ell * (q + r + ell) := Nat.mul_pos hellpos (by omega)
  have hqn : q ≤ n := by nlinarith
  have hrank : r + 1 ≤ n := by nlinarith
  have hrEllProd : r + ell ≤ ell * (q + r + ell) := by
    calc
      r + ell ≤ q + r + ell := by omega
      _ ≤ ell * (q + r + ell) := by
        rw [Nat.mul_comm]
        exact Nat.le_mul_of_pos_right _ hellpos
  have hrEll : r + ell ≤ n := by omega
  have hTcard : T.card ≤ 2 ^ (n * (q + r + 2)) := by
    have hP : P.card ≤ 2 ^ (n * (r + 2)) := by
      simpa [P, hn] using card_pairs_codim_le (W := V) r (by simpa [hn] using hrank)
    have hQ : Fintype.card (GrVertex q V) ≤ 2 ^ (n * q) := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_grCard hn]
      exact grCard_le_two_pow_mul n q
    calc
      T.card ≤ ((Finset.univ : Finset (GrVertex q V)).product P).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card (GrVertex q V) * P.card := by simp
      _ ≤ 2 ^ (n * q) * 2 ^ (n * (r + 2)) := Nat.mul_le_mul hQ hP
      _ = 2 ^ (n * (q + r + 2)) := by rw [← pow_add]; congr 1; ring
  have hT : T.card < 2 ^ L := by
    have hcoef : 2 ≤ (ell - q) - (q + r + 2) := by omega
    have hsmall : (ell - q) * (r + ell) < n := by
      calc
        (ell - q) * (r + ell) ≤ ell * (q + r + ell) := by gcongr <;> omega
        _ < n := by omega
    have hbase : (ell - q) * (r + ell)
        < n * ((ell - q) - (q + r + 2)) := by
      have hnpos : 0 < n := by omega
      have hnlt : n < n * ((ell - q) - (q + r + 2)) := by
        have hmul := Nat.mul_lt_mul_of_pos_left (show 1 < (ell - q) - (q + r + 2) by omega)
          hnpos
        simpa using hmul
      omega
    have hsub₁ : r + ell ≤ n := by omega
    have hsub₂ : q + r + 2 ≤ ell - q := by omega
    have hid₁ : (ell - q) * (n - r - ell) + (ell - q) * (r + ell)
        = (ell - q) * n := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hid₂ : n * ((ell - q) - (q + r + 2)) + n * (q + r + 2)
        = n * (ell - q) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hexp : n * (q + r + 2) < A := by
      dsimp [A]
      have hcomm : n * (ell - q) = (ell - q) * n := Nat.mul_comm _ _
      omega
    have hpow : 2 ^ (n * (q + r + 2)) < 2 ^ A :=
      Nat.pow_lt_pow_right (by omega) hexp
    have hApow : A < 2 ^ A := Nat.lt_two_pow_self
    have hpowpow : 2 ^ A < 2 ^ (2 ^ A) := Nat.pow_lt_pow_right (by omega) hApow
    dsimp [L]
    exact lt_of_le_of_lt hTcard (lt_trans hpow hpowpow)
  have hwindow : ∀ x ∈ T, L ≤ (window x).card := by
    intro x hx
    have hxmem := Finset.mem_filter.1 hx
    have hpP := Finset.mem_product.1 hxmem.1 |>.2
    have hcod : submoduleCodim x.2.W ≤ r := (Finset.mem_filter.1 hpP).2
    have hQW : (x.1 : Submodule F2 V) ≤ x.2.W := hxmem.2
    have hdimW : n - r ≤ Module.finrank F2 x.2.W := by
      have heq := finrank_eq_of_submoduleCodim (W := x.2.W)
        (i := submoduleCodim x.2.W) rfl
      rw [hn] at heq
      omega
    have hellW : ell ≤ Module.finrank F2 x.2.W := by omega
    have hcard : (window x).card = grCard (Module.finrank F2 x.2.W - q) (ell - q) := by
      exact card_zoom_eq_grCard hQW x.1.2 (by omega)
    have hgr := pow_le_grCard (ell - q) (Module.finrank F2 x.2.W - q) (by omega)
    have hexp : A ≤ (ell - q) * (Module.finrank F2 x.2.W - q - (ell - q)) := by
      dsimp [A]
      have hsubeq : Module.finrank F2 x.2.W - q - (ell - q)
          = Module.finrank F2 x.2.W - ell := by omega
      rw [hsubeq]
      gcongr
    dsimp [L]
    rw [hcard]
    exact le_trans (Nat.pow_le_pow_right (by omega) hexp) hgr
  obtain ⟨D, hD⟩ := exists_assignment_sparse_on_windows hellpos T window target L hwindow hT
  refine ⟨D, fun Q p hQW hp => ?_⟩
  have hpP : p ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
  have hpair : (Q, p) ∈ T :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hpP⟩, hQW⟩
  have hsparse := hD (Q, p) hpair
  convert hsparse using 1
  apply congrArg (fun S : Finset (GrVertex ell V) => (S.card : ℝ))
  ext N
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hN, hagree⟩
    refine ⟨hN, ?_⟩
    have hNW : (N : Submodule F2 V) ≤ p.W := (mem_zoom.1 hN).2
    simp [agreesWith, hNW, target] at hagree ⊢
    exact hagree
  · rintro ⟨hN, hagree⟩
    refine ⟨hN, ?_⟩
    have hNW : (N : Submodule F2 V) ≤ p.W := (mem_zoom.1 hN).2
    simp [agreesWith, hNW, target] at hagree ⊢
    exact hagree

/-! ## Replacing a controlled set of table coordinates -/

open Boolean Grassmann
open Classical in
/-- Replace `F[L]` by `D[L]` precisely on `S`. -/
def replaceOn {ell : ℕ} (F D : Assignment ell V) (S : Finset (GrVertex ell V)) :
    Assignment ell V := fun L => if L ∈ S then D L else F L

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- Pointwise, a replacement table can agree only where the old table or the replacement table
agrees. -/
theorem agreesWith_replaceOn_le_add {ell : ℕ} (F D : Assignment ell V)
    (S : Finset (GrVertex ell V)) (p : Pair V) (L : GrVertex ell V) :
    agreesWith (replaceOn F D S) p L ≤ agreesWith F p L + agreesWith D p L := by
  by_cases hS : L ∈ S
  · have hnonneg := agreesWith_nonneg F p L
    have heq : agreesWith (replaceOn F D S) p L = agreesWith D p L := by
      simp [agreesWith, replaceOn, hS]
    rw [heq]
    linarith
  · have hnonneg := agreesWith_nonneg D p L
    have heq : agreesWith (replaceOn F D S) p L = agreesWith F p L := by
      simp [agreesWith, replaceOn, hS]
    rw [heq]
    linarith

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The agreement gained by replacing coordinates is at most the replacement table's agreement
on the whole window. -/
theorem agrWith_replaceOn_le_add {ell : ℕ} (F D : Assignment ell V)
    (S : Finset (GrVertex ell V)) (Q : Submodule F2 V) (p : Pair V) :
    agrWith (replaceOn F D S) Q p ≤ agrWith F Q p + agrWith D Q p := by
  unfold agrWith
  exact le_trans (ThreeLin.avgOn_le_avgOn _ fun L _ =>
    agreesWith_replaceOn_le_add F D S p L) (le_of_eq (avgOn_add _ _ _))

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- On a window contained in `S`, the replaced table agrees exactly as the replacement table
does. -/
theorem agrWith_replaceOn_eq {ell : ℕ} (F D : Assignment ell V)
    (S : Finset (GrVertex ell V)) (Q : Submodule F2 V) (p : Pair V)
    (hwindow : ∀ L ∈ zoom ell Q p.W, L ∈ S) :
    agrWith (replaceOn F D S) Q p = agrWith D Q p := by
  unfold agrWith
  apply avgOn_congr
  intro L hL
  simp [agreesWith, replaceOn, hwindow L hL]

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The average of `agreesWith` is exactly the density of agreeing coordinates. -/
theorem agrWith_eq_card_div {ell : ℕ} (D : Assignment ell V)
    (Q : Submodule F2 V) (p : Pair V) :
    agrWith D Q p =
      ((((zoom ell Q p.W).filter fun L => agreesWith D p L = 1).card : ℝ)
        / (zoom ell Q p.W).card) := by
  unfold agrWith
  rw [← avgOn_indicator]
  apply avgOn_congr
  intro L _
  unfold agreesWith
  split
  · split <;> simp_all
  · simp

omit [Finite V] [Module.Finite F2 V] in
theorem agreeOn_le_one {ell : ℕ} (F : Assignment ell V) (Lp : Submodule F2 V)
    (L₁ L₂ : GrVertex ell V) : agreeOn F Lp L₁ L₂ ≤ 1 := by
  classical
  unfold agreeOn
  split
  · split <;> norm_num
  · norm_num

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- Changing a table on `S` can change a test outcome only when one of its two top spaces lies
in `S`. -/
theorem agreeOn_le_replaceOn_add_indicators {ell : ℕ} (F D : Assignment ell V)
    (S : Finset (GrVertex ell V)) (Lp : Submodule F2 V) (L₁ L₂ : GrVertex ell V) :
    agreeOn F Lp L₁ L₂ ≤ agreeOn (replaceOn F D S) Lp L₁ L₂
      + (if L₁ ∈ S then 1 else 0) + (if L₂ ∈ S then 1 else 0) := by
  classical
  by_cases h₁ : L₁ ∈ S
  · by_cases h₂ : L₂ ∈ S
    · have hnonneg := agreeOn_nonneg (replaceOn F D S) Lp L₁ L₂
      simp only [ite_eq_left h₁, ite_eq_left h₂]
      linarith [agreeOn_le_one F Lp L₁ L₂]
    · have hnonneg := agreeOn_nonneg (replaceOn F D S) Lp L₁ L₂
      simp only [ite_eq_left h₁, ite_eq_right h₂]
      linarith [agreeOn_le_one F Lp L₁ L₂]
  · by_cases h₂ : L₂ ∈ S
    · have hnonneg := agreeOn_nonneg (replaceOn F D S) Lp L₁ L₂
      simp only [ite_eq_right h₁, ite_eq_left h₂]
      linarith [agreeOn_le_one F Lp L₁ L₂]
    · have heq : agreeOn (replaceOn F D S) Lp L₁ L₂ = agreeOn F Lp L₁ L₂ :=
        agreeOn_congr (by simp [replaceOn, h₁]) (by simp [replaceOn, h₂])
      rw [heq]
      simp [h₁, h₂]

open Boolean Grassmann
open Classical in
/-- Rerandomizing `S` lowers the agreement-test value by at most twice the uniform density of
`S`.  The proof uses `avgOn_zoom_flag`: each top-space marginal of the flag test is uniform. -/
theorem agr_le_replaceOn_add_density {ell : ℕ} (hell : ell ≤ Module.finrank F2 V)
    (F D : Assignment ell V) (S : Finset (GrVertex ell V)) :
    agr F ≤ agr (replaceOn F D S)
      + 2 * ((S.card : ℝ) / Fintype.card (GrVertex ell V)) := by
  classical
  let ind : GrVertex ell V → ℝ := fun L => if L ∈ S then 1 else 0
  have hbell : ell - 1 ≤ ell := Nat.sub_le _ _
  have hmarg : Probability.avg (fun Lp : GrVertex (ell - 1) V =>
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) ind)
      = Probability.avg ind := by
    have hflag := avgOn_zoom_flag (W := (⊤ : Submodule F2 V)) hbell
      (by simpa using hell) ind
    simpa only [Soundness.zoom_bot_top, Soundness.avgOn_univ] using hflag
  have hind : Probability.avg ind = (S.card : ℝ) / Fintype.card (GrVertex ell V) := by
    rw [← Soundness.avgOn_univ, avgOn_indicator]
    simp
  unfold agr agrT
  have hpoint : ∀ Lp : GrVertex (ell - 1) V,
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₁ =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₂ =>
            agreeOn F (Lp : Submodule F2 V) L₁ L₂))
        ≤ Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₂ =>
              agreeOn (replaceOn F D S) (Lp : Submodule F2 V) L₁ L₂))
          + 2 * Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) ind := by
    intro Lp
    let Z := zoom ell (Lp : Submodule F2 V) ⊤
    have hZ : Z.Nonempty := zoom_nonempty le_top (by rw [Lp.2]; exact hbell)
      (by simpa [finrank_top] using hell)
    calc
      Probability.avgOn Z (fun L₁ => Probability.avgOn Z (fun L₂ =>
          agreeOn F (Lp : Submodule F2 V) L₁ L₂))
          ≤ Probability.avgOn Z (fun L₁ => Probability.avgOn Z (fun L₂ =>
              agreeOn (replaceOn F D S) (Lp : Submodule F2 V) L₁ L₂
                + ind L₁ + ind L₂)) := by
            refine ThreeLin.avgOn_le_avgOn _ fun L₁ _ => ?_
            exact ThreeLin.avgOn_le_avgOn _ fun L₂ _ =>
              agreeOn_le_replaceOn_add_indicators F D S (Lp : Submodule F2 V) L₁ L₂
      _ = Probability.avgOn Z (fun L₁ =>
            Probability.avgOn Z (fun L₂ => agreeOn (replaceOn F D S)
              (Lp : Submodule F2 V) L₁ L₂) + ind L₁ + Probability.avgOn Z ind) := by
          apply avgOn_congr Z
          intro L₁ _
          rw [avgOn_add, avgOn_add, avgOn_const hZ]
      _ = Probability.avgOn Z (fun L₁ => Probability.avgOn Z (fun L₂ =>
            agreeOn (replaceOn F D S) (Lp : Submodule F2 V) L₁ L₂))
          + 2 * Probability.avgOn Z ind := by
          rw [avgOn_add, avgOn_add, avgOn_const hZ]
          ring
  calc
    Probability.avg (fun Lp : GrVertex (ell - 1) V => Probability.avgOn
        (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₁ => Probability.avgOn
          (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₂ =>
            agreeOn F (Lp : Submodule F2 V) L₁ L₂)))
        ≤ Probability.avg (fun Lp : GrVertex (ell - 1) V => Probability.avgOn
            (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₁ => Probability.avgOn
              (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₂ =>
              agreeOn (replaceOn F D S) (Lp : Submodule F2 V) L₁ L₂))
            + 2 * Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) ind) :=
          Probability.avg_le_avg hpoint
    _ = Probability.avg (fun Lp : GrVertex (ell - 1) V => Probability.avgOn
          (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₁ => Probability.avgOn
            (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₂ =>
              agreeOn (replaceOn F D S) (Lp : Submodule F2 V) L₁ L₂)))
        + 2 * Probability.avg (fun Lp : GrVertex (ell - 1) V =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) ind) := by
          rw [Probability.avg_add, Probability.avg_mul_left]
    _ = Probability.avg (fun Lp : GrVertex (ell - 1) V => Probability.avgOn
          (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₁ => Probability.avgOn
            (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₂ =>
              agreeOn (replaceOn F D S) (Lp : Submodule F2 V) L₁ L₂)))
        + 2 * ((S.card : ℝ) / Fintype.card (GrVertex ell V)) := by rw [hmarg, hind]

/-! ## The density amplification -/

open Boolean Grassmann
open Classical in
/-- **DKKMS §3.3, many good zoom-ins.** Assume the main hypothesis (passed as `hmain`). For every
`δ > 0` there are `r`, `q`, `0 < C ≤ 1` and `0 < α(ℓ) < 1` such that, for large `ell` and then
large `n`, every assignment with `δ ≤ agr F` has a zoom-out `W ⊇ Q` of codimension `r` and a
linear `g` with `C ≤ agrWith F Q ⟨W, g⟩` for at least an `α ell` fraction of the
`q`-dimensional `Q`. -/
theorem exists_many_good_zoomIns_of_main
    (hmain : ∀ δ : ℝ, 0 < δ → ∃ r q : ℕ, ∃ C : ℝ, 0 < C ∧
      ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
        Module.finrank F2 V = n → ∀ F : Assignment ell V, δ ≤ agr F →
          ∃ Q W : Submodule F2 V, Q ≤ W ∧ Module.finrank F2 Q = q ∧
            Module.finrank F2 W = n - r ∧
            ∃ g : LocalFun W, C ≤ agrWith F Q ⟨W, g⟩) :
    ∀ δ : ℝ, 0 < δ → ∃ r q : ℕ, ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell < 1) ∧ ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
          Module.finrank F2 V = n → ∀ F : Assignment ell V, δ ≤ agr F →
            α ell ≤ Probability.avg fun Q : GrVertex q V =>
              if ∃ W : Submodule F2 V, (Q : Submodule F2 V) ≤ W ∧
                  Module.finrank F2 W = n - r ∧
                  ∃ g : LocalFun W, C ≤ agrWith F (Q : Submodule F2 V) ⟨W, g⟩
                then (1 : ℝ) else 0 := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨r, q, C₀, hC₀, ℓ₁, hmain'⟩ := hmain (δ / 2) hhalf
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / C₀)
  let C := min (C₀ / 2) 1
  let α : ℕ → ℝ := fun ell => min (1 / 2) (δ / (8 * 2 ^ (ell ^ 2)))
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : C ≤ 1 := min_le_right _ _
  have hα : ∀ ell, 0 < α ell ∧ α ell < 1 := by
    intro ell
    constructor
    · dsimp [α]
      positivity
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨r, q, C, hC, hC1, α, hα, max ℓ₁ (max (2 * q + r + 4) m), ?_⟩
  intro ell hell
  have hℓ₁ : ℓ₁ ≤ ell := le_trans (le_max_left _ _) hell
  have hlarge : 2 * q + r + 4 ≤ ell :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hell)
  have hmell : m ≤ ell := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hell)
  have herr : (2 : ℝ) / ell < C₀ / 2 := by
    have hmR : (m : ℝ) ≤ ell := by exact_mod_cast hmell
    have hlt : 4 / C₀ < (ell : ℝ) := lt_of_lt_of_le hm hmR
    have hellR : (0 : ℝ) < ell := by exact_mod_cast (show 0 < ell by omega)
    rw [div_lt_iff₀ hC₀] at hlt
    rw [div_lt_iff₀ hellR]
    linarith
  obtain ⟨n₁, hn₁⟩ := hmain' ell hℓ₁
  refine ⟨max n₁ (ell * (q + r + ell) + 1), ?_⟩
  intro n hn V _ _ _ hV F hF
  have hnmain : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hdim : ell * (q + r + ell) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have : Module.Finite F2 V := Module.Finite.of_finite
  let Good : GrVertex q V → Prop := fun Q =>
    ∃ W : Submodule F2 V, (Q : Submodule F2 V) ≤ W ∧
      Module.finrank F2 W = n - r ∧
      ∃ g : LocalFun W, C ≤ agrWith F (Q : Submodule F2 V) ⟨W, g⟩
  let G := (Finset.univ : Finset (GrVertex q V)).filter Good
  let S := coveredSpaces (ell := ell) G
  obtain ⟨D, hD⟩ := exists_table_with_small_qwindow_agreement
    (V := V) hlarge hV hdim
  let R := replaceOn F D S
  have helln : ell ≤ n := by nlinarith
  by_contra hcon
  push Not at hcon
  have havgG : Probability.avg (fun Q : GrVertex q V => if Good Q then (1 : ℝ) else 0)
      = (G.card : ℝ) / Fintype.card (GrVertex q V) := by
    rw [← Soundness.avgOn_univ, avgOn_indicator]
    simp [G]
  have hGdensity : (G.card : ℝ) / Fintype.card (GrVertex q V)
      < δ / (8 * 2 ^ (ell ^ 2)) := by
    have hsmall : Probability.avg (fun Q : GrVertex q V => if Good Q then (1 : ℝ) else 0)
        < α ell := by
      simpa [Good] using hcon
    rw [havgG] at hsmall
    exact lt_of_lt_of_le hsmall (min_le_right _ _)
  have hQpos : (0 : ℝ) < Fintype.card (GrVertex q V) := by
    exact_mod_cast Fintype.card_pos_iff.2 (grVertex_nonempty (by omega))
  have hEllpos : (0 : ℝ) < Fintype.card (GrVertex ell V) := by
    exact_mod_cast Fintype.card_pos_iff.2 (grVertex_nonempty (by simpa [hV] using helln))
  have hPowpos : (0 : ℝ) < 2 ^ (q * n) := by positivity
  have hQcard : Fintype.card (GrVertex q V) ≤ 2 ^ (q * n) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_grCard hV]
    simpa [Nat.mul_comm] using grCard_le_two_pow_mul n q
  have hcoverNat := card_coveredSpaces_mul_pow_le hV (by omega) helln G
  have hcover : (S.card : ℝ) / Fintype.card (GrVertex ell V)
      ≤ ((G.card : ℝ) * 2 ^ (ell ^ 2)) / 2 ^ (q * n) := by
    have hcleared : ((S.card : ℝ) * 2 ^ (q * n))
        ≤ (G.card : ℝ) * Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2) := by
      dsimp [S]
      exact_mod_cast hcoverNat
    have hnum : (S.card : ℝ) ≤
        ((G.card : ℝ) * Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2))
          / 2 ^ (q * n) := (le_div_iff₀ hPowpos).2 hcleared
    calc
      (S.card : ℝ) / Fintype.card (GrVertex ell V)
          ≤ (((G.card : ℝ) * Fintype.card (GrVertex ell V) * 2 ^ (ell ^ 2))
              / 2 ^ (q * n)) / Fintype.card (GrVertex ell V) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hEllpos)
      _ = ((G.card : ℝ) * 2 ^ (ell ^ 2)) / 2 ^ (q * n) := by
        field_simp
  have hdenom : ((G.card : ℝ) * 2 ^ (ell ^ 2)) / 2 ^ (q * n)
      ≤ ((G.card : ℝ) * 2 ^ (ell ^ 2)) / Fintype.card (GrVertex q V) := by
    exact div_le_div_of_nonneg_left (by positivity) hQpos (by exact_mod_cast hQcard)
  have hcoverSmall : (S.card : ℝ) / Fintype.card (GrVertex ell V) < δ / 8 := by
    refine lt_of_le_of_lt (hcover.trans hdenom) ?_
    calc
      ((G.card : ℝ) * 2 ^ (ell ^ 2)) / Fintype.card (GrVertex q V)
          = ((G.card : ℝ) / Fintype.card (GrVertex q V)) * 2 ^ (ell ^ 2) := by ring
      _ < (δ / (8 * 2 ^ (ell ^ 2))) * 2 ^ (ell ^ 2) := by gcongr
      _ = δ / 8 := by field_simp
  have hagrR : δ / 2 ≤ agr R := by
    have hcost := agr_le_replaceOn_add_density (V := V) (by simpa [hV] using helln) F D S
    dsimp [R]
    linarith
  obtain ⟨Q, W, hQW, hQrank, hWrank, g, hsuccess⟩ :=
    hn₁ n hnmain V hV R hagrR
  let Qv : GrVertex q V := ⟨Q, hQrank⟩
  let p : Pair V := ⟨W, g⟩
  have hrEllProd : r + ell ≤ ell * (q + r + ell) := by
    calc
      r + ell ≤ q + r + ell := by omega
      _ ≤ ell * (q + r + ell) := by
        rw [Nat.mul_comm]
        exact Nat.le_mul_of_pos_right _ (by omega)
  have hrEll : r + ell ≤ n := by omega
  have hcod : submoduleCodim W = r := by
    dsimp [submoduleCodim]
    rw [hV, hWrank]
    omega
  have hsparse := hD Qv p (by simpa [Qv, p] using hQW) (by simp [p, hcod])
  have hwindowPos : (0 : ℝ) < (zoom ell Q W).card := by
    exact_mod_cast Finset.card_pos.mpr (zoom_nonempty hQW (by rw [hQrank]; omega)
      (by rw [hWrank]; omega))
  have hagrD : agrWith D Q p ≤ 2 / (ell : ℝ) := by
    rw [agrWith_eq_card_div]
    rw [div_le_iff₀ hwindowPos]
    simpa [Qv, p] using hsparse
  have hgoodOriginal : C ≤ agrWith F Q p := by
    have hreplace := agrWith_replaceOn_le_add F D S Q p
    dsimp [R] at hsuccess
    have hCsmall : C ≤ C₀ / 2 := min_le_left _ _
    linarith
  have hQvG : Qv ∈ G := by
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, W, ?_, hWrank, g, ?_⟩
    · simpa [Qv] using hQW
    · simpa [Qv, p] using hgoodOriginal
  have hcovered : ∀ L ∈ zoom ell Q W, L ∈ S := by
    intro L hL
    dsimp [S, coveredSpaces]
    apply Finset.mem_biUnion.2
    refine ⟨Qv, hQvG, ?_⟩
    apply mem_zoom.2
    exact ⟨(mem_zoom.1 hL).1, le_top⟩
  have heq : agrWith R Q p = agrWith D Q p := by
    dsimp [R]
    exact agrWith_replaceOn_eq F D S Q p hcovered
  rw [heq] at hsuccess
  linarith

end UniqueGames.DKKMS
