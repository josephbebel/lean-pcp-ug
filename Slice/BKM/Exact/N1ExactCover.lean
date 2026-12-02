import Slice.BKM.Exact.IndependentSets
import Std.Tactic.BVDecide

set_option maxHeartbeats 2000000

/-!
# The `n = 1` case of the exact independent-set theorem

This file contains a finite certificate for the case `n = 1` of Theorem 5.1 (the exact
Alon–Dinur–Friedgut–Sudakov (ADFS) / Cameron–Ku theorem for the BKM graph). The balanced
six-coordinate words are encoded by their base-3 code, the 120 triangles used in the argument are
listed explicitly, and a `bv_decide` check shows that the resulting exactly-one system, restricted
to balanced words, has precisely the 18 dictator solutions (`n1ExactCover_classification`). This
is a Boolean certificate for the 120 triangle constraints, not an enumeration of all independent
sets.
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators

noncomputable section

/-- The 90 balanced words in the six-coordinate boundary slice, in computable form. -/
def n1BalancedWords : Finset (LongCodePoint 3 (wordLen 1)) :=
  Finset.univ.filter (fun x => ∀ s : ZMod 3, symbolCount x s = 2)

/-- Base-3 code with coordinate zero as the least significant trit. -/
def n1WordCode (x : LongCodePoint 3 (wordLen 1)) : Nat :=
  ∑ i : Fin (wordLen 1), (x i).val * 3 ^ i.val

lemma n1WordCode_injective : Function.Injective n1WordCode := by
  native_decide

lemma n1WordCode_lt : ∀ x : LongCodePoint 3 (wordLen 1), n1WordCode x < 729 := by
  native_decide

/-- Membership of a set of words represented as a Boolean vector on the 729 code positions. -/
def n1IndicatorBits (A : Finset (LongCodePoint 3 (wordLen 1))) : BitVec 729 := by
  let bs : List Bool := List.ofFn (fun i : Fin 729 =>
    decide (∃ x ∈ A, n1WordCode x = i))
  exact BitVec.cast List.length_ofFn (BitVec.ofBoolListLE bs)

lemma n1CastGet {n : Nat} (b : BitVec n) (h : n = 729) (i : Nat) :
    (BitVec.cast h b).getLsbD i = b.getLsbD i := by
  cases h
  rfl

lemma n1IndicatorBits_get_any (A : Finset (LongCodePoint 3 (wordLen 1)))
    (i : Nat) (hi : i < 729) :
    (n1IndicatorBits A).getLsbD i =
      decide (∃ x ∈ A, n1WordCode x = i) := by
  unfold n1IndicatorBits
  let bs : List Bool := List.ofFn (fun j : Fin 729 =>
    decide (∃ x ∈ A, n1WordCode x = j))
  rw [n1CastGet, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

lemma n1IndicatorBits_get_code (A : Finset (LongCodePoint 3 (wordLen 1)))
    (x : LongCodePoint 3 (wordLen 1)) :
    (n1IndicatorBits A).getLsbD (n1WordCode x) = decide (x ∈ A) := by
  rw [n1IndicatorBits_get_any A (n1WordCode x) (n1WordCode_lt x)]
  by_cases hx : x ∈ A
  · have hex : ∃ y ∈ A, n1WordCode y = n1WordCode x := ⟨x, hx, rfl⟩
    simp [hex, hx]
  · have hno : ¬ ∃ y ∈ A, n1WordCode y = n1WordCode x := by
      rintro ⟨y, hy, heq⟩
      exact hx ((n1WordCode_injective heq) ▸ hy)
    simp [hno, hx]

/-- The support mask for the 90 balanced words inside the 729 code positions. -/
def n1AllowedMask : BitVec 729 := BitVec.ofNat 729 81830952819990175708868186913611469424769373399126254984415994388380365535581967767974727824208063176425928112417333124543228775406415515154824701417326817089844244365341170191419217836322510089306282917888

lemma n1AllowedMask_get :
    ∀ x : LongCodePoint 3 (wordLen 1),
      n1AllowedMask.getLsbD (n1WordCode x) = decide (x ∈ n1BalancedWords) := by
  native_decide

lemma n1IndicatorBits_allowed (A : Finset (LongCodePoint 3 (wordLen 1)))
    (hsubset : A ⊆ multislice 1) :
    n1IndicatorBits A &&& n1AllowedMask = n1IndicatorBits A := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  rw [n1IndicatorBits_get_any A i hi]
  by_cases h : ∃ x ∈ A, n1WordCode x = i
  · obtain ⟨x, hx, hxi⟩ := h
    have hcode : i = n1WordCode x := hxi.symm
    subst i
    rw [n1AllowedMask_get x]
    have hxV : x ∈ n1BalancedWords := by
      simp only [n1BalancedWords, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using (mem_multislice.mp (hsubset hx))
    simp [hxV]
  · simp [h]

/-- A computable check of the six off-diagonal adjacency counts for `n = 1`. -/
def n1AdjBool (x y : LongCodePoint 3 6) : Bool :=
  decide (pairCount x y 0 1 = 1) &&
  decide (pairCount x y 0 2 = 1) &&
  decide (pairCount x y 1 0 = 1) &&
  decide (pairCount x y 1 2 = 1) &&
  decide (pairCount x y 2 0 = 1) &&
  decide (pairCount x y 2 1 = 1)

lemma n1AdjBool_to_adj (x y : LongCodePoint 3 6)
    (h : n1AdjBool x y = true) : IsBkmAdj (n := 1) x y := by
  simp only [n1AdjBool, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h01, h02⟩, h10⟩, h12⟩, h20⟩, h21⟩
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact False.elim (hab rfl)
  · exact of_decide_eq_true h01
  · exact of_decide_eq_true h02
  · exact of_decide_eq_true h10
  · exact False.elim (hab rfl)
  · exact of_decide_eq_true h12
  · exact of_decide_eq_true h20
  · exact of_decide_eq_true h21
  · exact False.elim (hab rfl)

/-- Decode a code position as a six-coordinate word. Only positions below 729 are used. -/
def n1Decode (k : Nat) : LongCodePoint 3 (wordLen 1) :=
  fun i => ((k / 3 ^ i.val % 3 : Nat) : ZMod 3)

lemma n1WordCode_decode :
    ∀ p : Fin 729, n1WordCode (n1Decode p.val) = p.val := by
  native_decide

/-- The 120 triangles of the `n = 1` argument, as triples of base-3 word codes; each gives an
exactly-one constraint on a maximum independent set. -/
def n1PaperTriangleCodes : List (Nat × Nat × Nat) :=
  [
(44, 424, 624),
    (44, 426, 622),
    (44, 460, 588),
    (44, 462, 586),
    (50, 412, 630),
    (50, 420, 622),
    (50, 460, 582),
    (50, 468, 574),
    (52, 410, 630),
    (52, 416, 624),
    (52, 462, 578),
    (52, 468, 572),
    (68, 412, 612),
    (68, 424, 600),
    (68, 438, 586),
    (68, 450, 574),
    (70, 410, 612),
    (70, 426, 596),
    (70, 434, 588),
    (70, 450, 572),
    (76, 416, 600),
    (76, 420, 596),
    (76, 434, 582),
    (76, 438, 578),
    (98, 316, 678),
    (98, 318, 676),
    (98, 460, 534),
    (98, 462, 532),
    (104, 304, 684),
    (104, 312, 676),
    (104, 460, 528),
    (104, 468, 520),
    (106, 302, 684),
    (106, 308, 678),
    (106, 462, 524),
    (106, 468, 518),
    (116, 316, 660),
    (116, 318, 658),
    (116, 424, 552),
    (116, 426, 550),
    (128, 304, 660),
    (128, 312, 652),
    (128, 412, 552),
    (128, 420, 544),
    (132, 302, 658),
    (132, 308, 652),
    (132, 410, 550),
    (132, 416, 544),
    (140, 268, 684),
    (140, 294, 658),
    (140, 424, 528),
    (140, 450, 502),
    (142, 266, 684),
    (142, 290, 660),
    (142, 426, 524),
    (142, 450, 500),
    (146, 268, 678),
    (146, 294, 652),
    (146, 412, 534),
    (146, 438, 508),
    (150, 266, 676),
    (150, 290, 652),
    (150, 410, 532),
    (150, 434, 508),
    (154, 260, 678),
    (154, 278, 660),
    (154, 420, 518),
    (154, 438, 500),
    (156, 260, 676),
    (156, 278, 658),
    (156, 416, 520),
    (156, 434, 502),
    (176, 304, 612),
    (176, 316, 600),
    (176, 384, 532),
    (176, 396, 520),
    (178, 302, 612),
    (178, 318, 596),
    (178, 380, 534),
    (178, 396, 518),
    (184, 308, 600),
    (184, 312, 596),
    (184, 380, 528),
    (184, 384, 524),
    (194, 268, 630),
    (194, 316, 582),
    (194, 348, 550),
    (194, 396, 502),
    (196, 266, 630),
    (196, 318, 578),
    (196, 344, 552),
    (196, 396, 500),
    (200, 268, 624),
    (200, 304, 588),
    (200, 348, 544),
    (200, 384, 508),
    (204, 266, 622),
    (204, 302, 586),
    (204, 344, 544),
    (204, 380, 508),
    (208, 260, 624),
    (208, 312, 572),
    (208, 332, 552),
    (208, 384, 500),
    (210, 260, 622),
    (210, 308, 574),
    (210, 332, 550),
    (210, 380, 502),
    (220, 290, 582),
    (220, 294, 578),
    (220, 344, 528),
    (220, 348, 524),
    (226, 278, 588),
    (226, 294, 572),
    (226, 332, 534),
    (226, 348, 518),
    (228, 278, 586),
    (228, 290, 574),
    (228, 332, 532),
    (228, 344, 520),
  ]

/-- Checks that a code triple `(x, y, z)` is a triangle: `x ~ y` in the BKM graph and `z` is
the coordinatewise third color of `x` and `y`. -/
def n1TriangleOk (t : Nat × Nat × Nat) : Bool :=
  n1AdjBool (n1Decode t.1) (n1Decode t.2.1) &&
    decide (∀ i : Fin (wordLen 1),
      n1Decode t.2.2 i =
        thirdColor (n1Decode t.1 i) (n1Decode t.2.1 i))

/-- `n1TriangleOk` holds for every triple in `n1PaperTriangleCodes`. -/
def n1TriangleAll : Bool := n1PaperTriangleCodes.all n1TriangleOk

lemma n1TriangleAll_true : n1TriangleAll = true := by
  native_decide

lemma n1TriangleOk_of_mem (t : Nat × Nat × Nat)
    (ht : t ∈ n1PaperTriangleCodes) :
    n1TriangleOk t = true :=
  (List.all_eq_true.mp n1TriangleAll_true) t ht

/-- Checks that the three words of a code triple are pairwise distinct. -/
def n1TriangleDistinctOk (t : Nat × Nat × Nat) : Bool :=
  decide (∃ i : Fin (wordLen 1),
    n1Decode t.1 i ≠ n1Decode t.2.1 i) &&
  decide (∃ i : Fin (wordLen 1),
    n1Decode t.1 i ≠ n1Decode t.2.2 i) &&
  decide (∃ i : Fin (wordLen 1),
    n1Decode t.2.1 i ≠ n1Decode t.2.2 i)

/-- `n1TriangleDistinctOk` holds for every triple in `n1PaperTriangleCodes`. -/
def n1TriangleDistinctAll : Bool := n1PaperTriangleCodes.all n1TriangleDistinctOk

lemma n1TriangleDistinctAll_true : n1TriangleDistinctAll = true := by
  native_decide

lemma n1TriangleDistinctOk_of_mem (t : Nat × Nat × Nat)
    (ht : t ∈ n1PaperTriangleCodes) :
    n1TriangleDistinctOk t = true :=
  (List.all_eq_true.mp n1TriangleDistinctAll_true) t ht

lemma n1PaperTriangle_distinct :
    ∀ t ∈ n1PaperTriangleCodes,
      n1Decode t.1 ≠ n1Decode t.2.1 ∧
      n1Decode t.1 ≠ n1Decode t.2.2 ∧
      n1Decode t.2.1 ≠ n1Decode t.2.2 := by
  intro t ht
  have h := n1TriangleDistinctOk_of_mem t ht
  have hparts :
      (decide (∃ i : Fin (wordLen 1),
        n1Decode t.1 i ≠ n1Decode t.2.1 i) = true ∧
       decide (∃ i : Fin (wordLen 1),
        n1Decode t.1 i ≠ n1Decode t.2.2 i) = true) ∧
      decide (∃ i : Fin (wordLen 1),
        n1Decode t.2.1 i ≠ n1Decode t.2.2 i) = true := by
    simpa only [n1TriangleDistinctOk, Bool.and_eq_true] using h
  obtain ⟨⟨hxyi, hxzi⟩, hyzi⟩ :=
    (⟨⟨of_decide_eq_true hparts.1.1,
        of_decide_eq_true hparts.1.2⟩,
      of_decide_eq_true hparts.2⟩ :
      ((∃ i : Fin (wordLen 1),
        n1Decode t.1 i ≠ n1Decode t.2.1 i) ∧
       (∃ i : Fin (wordLen 1),
        n1Decode t.1 i ≠ n1Decode t.2.2 i)) ∧
      (∃ i : Fin (wordLen 1),
        n1Decode t.2.1 i ≠ n1Decode t.2.2 i))
  constructor
  · intro hxy
    obtain ⟨i, hi⟩ := hxyi
    exact hi (congrFun hxy i)
  constructor
  · intro hxz
    obtain ⟨i, hi⟩ := hxzi
    exact hi (congrFun hxz i)
  · intro hyz
    obtain ⟨i, hi⟩ := hyzi
    exact hi (congrFun hyz i)

/-- Checks that `n1WordCode ∘ n1Decode` fixes each of the three codes of a triple. -/
def n1CodeRoundTripOk (t : Nat × Nat × Nat) : Bool :=
  decide (n1WordCode (n1Decode t.1) = t.1) &&
  decide (n1WordCode (n1Decode t.2.1) = t.2.1) &&
  decide (n1WordCode (n1Decode t.2.2) = t.2.2)

/-- `n1CodeRoundTripOk` holds for every triple in `n1PaperTriangleCodes`. -/
def n1CodeRoundTripAll : Bool := n1PaperTriangleCodes.all n1CodeRoundTripOk

lemma n1CodeRoundTripAll_true : n1CodeRoundTripAll = true := by
  native_decide

lemma n1CodeRoundTripOk_of_mem (t : Nat × Nat × Nat)
    (ht : t ∈ n1PaperTriangleCodes) :
    n1CodeRoundTripOk t = true :=
  (List.all_eq_true.mp n1CodeRoundTripAll_true) t ht

lemma n1PaperTriangle_code_roundtrip :
    ∀ t ∈ n1PaperTriangleCodes,
      n1WordCode (n1Decode t.1) = t.1 ∧
      n1WordCode (n1Decode t.2.1) = t.2.1 ∧
      n1WordCode (n1Decode t.2.2) = t.2.2 := by
  intro t ht
  have h := n1CodeRoundTripOk_of_mem t ht
  have hparts :
      (decide (n1WordCode (n1Decode t.1) = t.1) = true ∧
       decide (n1WordCode (n1Decode t.2.1) = t.2.1) = true) ∧
      decide (n1WordCode (n1Decode t.2.2) = t.2.2) = true := by
    simpa only [n1CodeRoundTripOk, Bool.and_eq_true] using h
  exact ⟨of_decide_eq_true hparts.1.1,
    of_decide_eq_true hparts.1.2,
    of_decide_eq_true hparts.2⟩

lemma n1PaperTriangle_isTriangle :
    ∀ t ∈ n1PaperTriangleCodes, IsTriangleSet 1
      {n1Decode t.1, n1Decode t.2.1, n1Decode t.2.2} := by
  intro t ht
  have hok := n1TriangleOk_of_mem t ht
  have hparts : n1AdjBool (n1Decode t.1) (n1Decode t.2.1) = true ∧
      decide (∀ i : Fin (wordLen 1),
        n1Decode t.2.2 i =
          thirdColor (n1Decode t.1 i) (n1Decode t.2.1 i)) = true := by
    simpa only [n1TriangleOk, Bool.and_eq_true] using hok
  have hadj : IsBkmAdj (n := 1) (n1Decode t.1) (n1Decode t.2.1) :=
    n1AdjBool_to_adj _ _ hparts.1
  have hthird : ∀ i : Fin (wordLen 1),
      n1Decode t.2.2 i =
        thirdColor (n1Decode t.1 i) (n1Decode t.2.1 i) :=
    of_decide_eq_true hparts.2
  have heq : n1Decode t.2.2 =
      thirdWord (n := 1) (n1Decode t.1) (n1Decode t.2.1) := by
    funext i
    exact hthird i
  rw [heq]
  exact isTriangleSet_of_adj (n := 1) (by omega) hadj

/-- Exactly one of the bits `i`, `j`, `k` of `b` is set. -/
def n1One3 (b : BitVec 729) (i j k : Nat) : Bool :=
  ((b.getLsbD i && !b.getLsbD j && !b.getLsbD k) ||
   (!b.getLsbD i && b.getLsbD j && !b.getLsbD k) ||
   (!b.getLsbD i && !b.getLsbD j && b.getLsbD k))

/-- The bit vector `b` meets every triangle of `n1PaperTriangleCodes` in exactly one position. -/
def n1ExactCover (b : BitVec 729) : Bool :=
  n1PaperTriangleCodes.all (fun t => n1One3 b t.1 t.2.1 t.2.2)

/-- The indicator of the dictator class `{x ∈ V_1 : x 0 = 0}` on the 729 code positions. -/
def n1D00 : BitVec 729 := BitVec.ofNat 729 81517423073403915739765939468677355900043347049552048551849202470667380813941374552388501771842010610941244656211986561713876200724866152724616371388571193049108118119730694420669826387804457864361458794496
/-- The indicator of the dictator class `{x ∈ V_1 : x 0 = 1}` on the 729 code positions. -/
def n1D01 : BitVec 729 := BitVec.ofNat 729 313529746586259969102247185588385689907981955323317676115625850895207671332474389059593825824052312951765172002935701184365615071003282504988996795522264715242278725915712430056696286745493934464036765696
/-- The indicator of the dictator class `{x ∈ V_1 : x 0 = 2}` on the 729 code positions. -/
def n1D02 : BitVec 729 := BitVec.ofNat 729 259345727834818044394250888756451166066817777050308118826526632226542000252532918284202410861644986959610546079925219333233233359325493847519694763340692695161772558290480787357696
/-- The indicator of the dictator class `{x ∈ V_1 : x 1 = 0}` on the 729 code positions. -/
def n1D10 : BitVec 729 := BitVec.ofNat 729 80576833889708406141800728868389415368946573692320864924998933007204949706806159884763317382345633289441588660710289054333549840409305882867422770060374105252506843657923502307286081526389943462896007643136
/-- The indicator of the dictator class `{x ∈ V_1 : x 1 = 1}` on the 729 code positions. -/
def n1D11 : BitVec 729 := BitVec.ofNat 729 1254118930281769567067453895690594196535194227202012568860052256809684663714631051153010845964347779699411992973717423332423201186799967249046663911291766415200066278117918934402582274522740648841834397696
/-- The indicator of the dictator class `{x ∈ V_1 : x 1 = 2}` on the 729 code positions. -/
def n1D12 : BitVec 729 := BitVec.ofNat 729 4149531459859287605479603377490557009124365731165061176832058399595898082107284927458733326646877255733810309665038355267445660945422137334429299748949730554035409825977568440877056
/-- The indicator of the dictator class `{x ∈ V_1 : x 2 = 0}` on the 729 code positions. -/
def n1D20 : BitVec 729 := BitVec.ofNat 729 1567642678098106436625476895962254246503175549459230705313154056697160830064414742347698415228705598447021180527206442592360229489700398897041925871742188400536790298905395824125060916699085246280463548416
/-- The indicator of the dictator class `{x ∈ V_1 : x 2 = 1}` on the 729 code positions. -/
def n1D21 : BitVec 729 := BitVec.ofNat 729 80263310141892069272225713600612746975565835742372043497682260636109081363251823462892636430366848786419580983655184303797860005667884948837722775490021504585183537860189217185184810119527897860059269431296
/-- The indicator of the dictator class `{x ∈ V_1 : x 2 = 2}` on the 729 code positions. -/
def n1D22 : BitVec 729 := BitVec.ofNat 729 16996417036468202700362107294980781420579695574123342265729562734392978612508791559325948234942378153008540248830167420060000055563124104123916206246557182109346800095526982966549938176
/-- The indicator of the dictator class `{x ∈ V_1 : x 3 = 0}` on the 729 code positions. -/
def n1D30 : BitVec 729 := BitVec.ofNat 729 5998769923099544228594193913334027165298687914826965270606953765105379789779778426364044591958527519761147085168738195700627252323296251485485598440685015767049903077960523213926469790817811794231296
/-- The indicator of the dictator class `{x ∈ V_1 : x 3 = 1}` on the 729 code positions. -/
def n1D31 : BitVec 729 := BitVec.ofNat 729 81830946821220248066793893929643416437152445010192114204429031321710471465460268992928338475027814532402842582601037525211415179616042165004853359377474715143983101380313746241927293142880357263142809501696
/-- The indicator of the dictator class `{x ∈ V_1 : x 3 = 2}` on the 729 code positions. -/
def n1D32 : BitVec 729 := BitVec.ofNat 729 4542530064389774139653589763090246225953021692459716128964741908995267962985135656685495565768669210430593617895163121026853719856554253661260845375935124345988968710766972362008351679184896
/-- The indicator of the dictator class `{x ∈ V_1 : x 4 = 0}` on the 729 code positions. -/
def n1D40 : BitVec 729 := BitVec.ofNat 729 18485208232450959705428635237474614972196576671511714955184895494481966238099021708475579561706271983430835694447558460266908166479069162647183682394778446202400669696
/-- The indicator of the dictator class `{x ∈ V_1 : x 4 = 1}` on the 729 code positions. -/
def n1D41 : BitVec 729 := BitVec.ofNat 729 4542547065215687795550377289863163022021745018710459251700054890475747644147257192958348163017974984988305511696434121612342531709749365836459813215344417642374557725011280272606475317149696
/-- The indicator of the dictator class `{x ∈ V_1 : x 4 = 2}` on the 729 code positions. -/
def n1D42 : BitVec 729 := BitVec.ofNat 729 81830952819990171166321121697923673874373598327730782002965547042683639220554880715555571961995685322583283128204249114529241499410587630828862155973513422169764120854444458654214309142647459036628565098496
/-- The indicator of the dictator class `{x ∈ V_1 : x 5 = 0}` on the 729 code positions. -/
def n1D50 : BitVec 729 := BitVec.ofNat 729 540886014333920148332254061437740600707587069232886964341060440948736
/-- The indicator of the dictator class `{x ∈ V_1 : x 5 = 1}` on the 729 code positions. -/
def n1D51 : BitVec 729 := BitVec.ofNat 729 777034207349847164168231923975869983030092475626806307254881852836979054370505897510977546860266289141728103216709328837688257865629298589696
/-- The indicator of the dictator class `{x ∈ V_1 : x 5 = 2}` on the 729 code positions. -/
def n1D52 : BitVec 729 := BitVec.ofNat 729 81830952819990175708868186913611469424769373399126254984415994387603331328232120603806495900232193193395835636790526817288346922569436460243432789572429121897323893785872466267122819765747287882616543379456

/-- An exactly-one triangle intersection gives the corresponding Boolean constraint. -/
lemma n1One3_of_intersection_card
    (A : Finset (LongCodePoint 3 (wordLen 1)))
    (x y z : LongCodePoint 3 (wordLen 1))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcard : (A ∩ {x, y, z}).card = 1) :
    n1One3 (n1IndicatorBits A) (n1WordCode x) (n1WordCode y) (n1WordCode z) = true := by
  unfold n1One3
  rw [n1IndicatorBits_get_code A x, n1IndicatorBits_get_code A y,
    n1IndicatorBits_get_code A z]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
    simp [hx, hy, hz, hxy, hxz, hyz] at hcard ⊢

lemma n1ExactCover_bitvector_cases :
    ∀ b : BitVec 729,
      b &&& n1AllowedMask = b →
        n1ExactCover b = true →
          b = n1D00 ∨ b = n1D01 ∨ b = n1D02 ∨
          b = n1D10 ∨ b = n1D11 ∨ b = n1D12 ∨
          b = n1D20 ∨ b = n1D21 ∨ b = n1D22 ∨
          b = n1D30 ∨ b = n1D31 ∨ b = n1D32 ∨
          b = n1D40 ∨ b = n1D41 ∨ b = n1D42 ∨
          b = n1D50 ∨ b = n1D51 ∨ b = n1D52 := by
  intro b hallowed hcover
  dsimp [n1ExactCover, n1One3, n1PaperTriangleCodes, n1AllowedMask,
    n1D00, n1D01, n1D02, n1D10, n1D11, n1D12,
    n1D20, n1D21, n1D22, n1D30, n1D31, n1D32,
    n1D40, n1D41, n1D42, n1D50, n1D51, n1D52] at hallowed hcover ⊢
  bv_decide

set_option maxHeartbeats 10000000 in
/-- A set of words meeting each of the 120 triangles in exactly one element has an indicator
vector satisfying `n1ExactCover`. -/
lemma n1ExactCover_of_exact_one
    (A : Finset (LongCodePoint 3 (wordLen 1)))
    (hone : ∀ t ∈ n1PaperTriangleCodes,
      (A ∩ {n1Decode t.1, n1Decode t.2.1, n1Decode t.2.2}).card = 1) :
    n1ExactCover (n1IndicatorBits A) = true := by
  change n1PaperTriangleCodes.all
    (fun t => n1One3 (n1IndicatorBits A) t.1 t.2.1 t.2.2) = true
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨hxy, hxz, hyz⟩ := n1PaperTriangle_distinct t ht
  have hcover := n1One3_of_intersection_card A _ _ _
    hxy hxz hyz (hone t ht)
  have hcodes := n1PaperTriangle_code_roundtrip t ht
  simpa [hcodes.1, hcodes.2.1, hcodes.2.2] using hcover

/-- The dictator mask for coordinate `i < 6` and color `a < 3`, read off the table `n1D00`, ...,
`n1D52`; out-of-range arguments fall back to the last row or column. -/
def n1DictatorMaskOfNat (i a : Nat) : BitVec 729 :=
  if i = 0 then
    if a = 0 then n1D00 else if a = 1 then n1D01 else n1D02
  else if i = 1 then
    if a = 0 then n1D10 else if a = 1 then n1D11 else n1D12
  else if i = 2 then
    if a = 0 then n1D20 else if a = 1 then n1D21 else n1D22
  else if i = 3 then
    if a = 0 then n1D30 else if a = 1 then n1D31 else n1D32
  else if i = 4 then
    if a = 0 then n1D40 else if a = 1 then n1D41 else n1D42
  else
    if a = 0 then n1D50 else if a = 1 then n1D51 else n1D52

/-- The indicator, on the 729 code positions, of the dictator class `{x ∈ V_1 : x i = a}`
(`n1DictatorMask_get`). -/
def n1DictatorMask (i : Fin (wordLen 1)) (a : ZMod 3) : BitVec 729 :=
  n1DictatorMaskOfNat i.val a.val

/-- Every bit vector supported on the balanced words that meets each of the 120 triangles of
`n1PaperTriangleCodes` exactly once is one of the 18 dictator masks `n1DictatorMask i a`. -/
lemma n1ExactCover_classification :
    ∀ b : BitVec 729,
      b &&& n1AllowedMask = b →
        n1ExactCover b = true →
          ∃ i : Fin (wordLen 1), ∃ a : ZMod 3, b = n1DictatorMask i a := by
  intro b hallowed hcover
  have h :
      b = n1D00 ∨ b = n1D01 ∨ b = n1D02 ∨
      b = n1D10 ∨ b = n1D11 ∨ b = n1D12 ∨
      b = n1D20 ∨ b = n1D21 ∨ b = n1D22 ∨
      b = n1D30 ∨ b = n1D31 ∨ b = n1D32 ∨
      b = n1D40 ∨ b = n1D41 ∨ b = n1D42 ∨
      b = n1D50 ∨ b = n1D51 ∨ b = n1D52 :=
    n1ExactCover_bitvector_cases b hallowed hcover
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨⟨0, by decide⟩, 0, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨0, by decide⟩, 1, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨0, by decide⟩, 2, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨1, by decide⟩, 0, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨1, by decide⟩, 1, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨1, by decide⟩, 2, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨2, by decide⟩, 0, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨2, by decide⟩, 1, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨2, by decide⟩, 2, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨3, by decide⟩, 0, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨3, by decide⟩, 1, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨3, by decide⟩, 2, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨4, by decide⟩, 0, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨4, by decide⟩, 1, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨4, by decide⟩, 2, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨5, by decide⟩, 0, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨5, by decide⟩, 1, ?_⟩
    rw [h]
    native_decide
  · refine ⟨⟨5, by decide⟩, 2, ?_⟩
    rw [h]
    native_decide

lemma n1DictatorMask_get :
    ∀ i : Fin (wordLen 1), ∀ a : ZMod 3,
      ∀ x : LongCodePoint 3 (wordLen 1),
        (n1DictatorMask i a).getLsbD (n1WordCode x) =
          decide (x ∈ dictatorClass 1 i a) := by
  native_decide

lemma n1DictatorMask_injective :
    Function.Injective (fun p : Fin (wordLen 1) × ZMod 3 =>
      n1DictatorMask p.1 p.2) := by
  native_decide

end
end Slice.BKM.Exact
