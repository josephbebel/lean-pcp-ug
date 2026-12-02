import Grassmann.DegreeOne.Polar.RankThreeSearch
import Grassmann.DegreeOne.Polar.RankThreeSectionCodes

/-!
# Checked disjoint-section witnesses

The table gives each basic section by its type, parameter, and bit masks
on all planes and on the selected planes. The masks are checked against
the coordinate incidence predicates.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine

def sectionMaskTable : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (0, 1, 511, 524297),
  (0, 2, 130561, 4297064576),
  (0, 3, 33423361, 104857600),
  (0, 4, 2114060802, 17),
  (0, 5, 135291732994, 68158465),
  (0, 6, 8658654331396, 201327104),
  (0, 7, 554153860531204, 65536),
  (0, 8, 35465984538052608, 8589936640),
  (0, 10, 2269814487139747840, 2147483712),
  (0, 12, 145268109855374184448, 805318784),
  (0, 14, 9297159013287120080896, 25165952),
  (0, 16, 141673300892050805227528, 17180942336),
  (0, 17, 2266883521758820961353736, 131328),
  (0, 20, 36267779201250798004600848, 536870912),
  (0, 21, 580284688634984779665637392, 9437184),
  (0, 24, 9284550299252609826754658304, 536870930),
  (0, 27, 148552805009429584557527007232, 8421376),
  (0, 28, 2376844875430237114308163010560, 4464660),
  (0, 31, 38029518006994528063881978314752, 1077936160),
  (0, 32, 10522650894532516892471468064, 25769803776),
  (0, 33, 2693757847205427495711933480992, 50331648),
  (0, 34, 5387556154448134587728711917632, 1107298380),
  (0, 35, 21127188822623624248288100416, 36874),
  (0, 40, 10143835462188539025383875444736, 8592113760),
  (0, 42, 673449657240862283066735886336, 2493440),
  (0, 45, 1347188324499993873204895612928, 4294967296),
  (0, 47, 20287381916156487983376785014784, 4311815424),
  (0, 48, 20284885797767621443814955155584, 17179869184),
  (0, 49, 1307264851528025185074913738880, 402653184),
  (0, 54, 713133256454858383160313381120, 786432),
  (0, 55, 10146200083387422899359956599040, 2282225696),
  (0, 56, 20735538159337474864013377536, 49664),
  (0, 59, 11161407703955505369390776320, 131074),
  (0, 61, 5229213544042267093707035508736, 3489660928),
  (0, 62, 2852224733207093943131246166016, 772),
  (1, 1, 953844943842181544703244155392, 26309061332),
  (1, 2, 1429666597940927723660631867578, 26576183313),
  (1, 3, 30462633742554216635417193218048, 26310996018),
  (1, 4, 73658556261764209994273188073, 25805637706),
  (1, 5, 35502766452569940359402483723264, 33289227360),
  (1, 6, 32966963952396901934770316902828, 25921405728),
  (1, 7, 113813243702647297581186285568, 25846399490),
  (1, 8, 123792114982368748216150015, 17416323081),
  (1, 9, 25442165533060485169654569968128, 22548578304),
  (1, 10, 22867259718364355435672268439738, 17206215937),
  (1, 11, 14595655504177155079798784, 19327352832),
  (1, 12, 29631334550846440925600584659177, 22871552396),
  (1, 13, 326854868174725150765018526720, 17189314692),
  (1, 14, 2188679151282826834180292215212, 19730931712),
  (1, 15, 20916312284483942187411076022272, 17252496384),
  (1, 16, 1798996754141660315239, 13004512457),
  (1, 17, 15261518988575622526501830834688, 12224432352),
  (1, 18, 12765637685193872009368201855266, 8590458913),
  (1, 19, 233473854273890338486747136, 8858439936),
  (1, 20, 18856590402741663849367794149745, 11851794540),
  (1, 21, 2347167711061918990870161501184, 12887461188),
  (1, 22, 168533931546283374537261187124, 8615165952),
  (1, 23, 11408860390201239476072321646592, 8795455520),
  (1, 24, 8112840047456739664641482712679, 1178632735),
  (1, 25, 1590483511139667046067402252800, 4429185812),
  (1, 26, 797852360633386917145662718242, 2165048337),
  (1, 27, 2052273233302940748045918797824, 13008914),
  (1, 28, 116199538824189524563368440177, 4891119754),
  (1, 29, 5071223944811372877146151203840, 1879048320),
  (1, 30, 2536239326906531067709112713268, 536871424),
  (1, 31, 76169126979105399168037552128, 3154286338),
  (1, 32, 449749188846741757471, 617619601),
  (1, 33, 1432320900334793545708682172928, 7398764690),
  (1, 34, 957081788508775274054298894682, 538852639),
  (1, 35, 10101602904327287821155218096128, 1917069332),
  (1, 36, 84181207156296726886744656137, 6442975488),
  (1, 37, 2536616530638332837050808552448, 1048578),
  (1, 38, 5071841022301147243047613890636, 1073874954),
  (1, 39, 44604546815416072852462108672, 261098496),
  (1, 40, 495168459927891804433122847, 4365436673),
  (1, 41, 12735941687946225441447771947520, 136364576),
  (1, 42, 15311430063513940738281597567322, 3231236201),
  (1, 43, 21822646678158777256116224, 50413632),
  (1, 44, 10775030749127824837757109309705, 7233696),
  (1, 45, 2199123247619555913516047258624, 4592104576),
  (1, 46, 336720937411451813865451421772, 127820),
  (1, 47, 19490631024000547611899287830528, 3729810020),
  (1, 48, 7195987023575724203911, 2617770625),
  (1, 49, 22917134383995475088966500309504, 4320170880),
  (1, 50, 25412433126505640026201879740610, 1342217225),
  (1, 51, 349077413437794411318738944, 33687552),
  (1, 52, 21550389031703493656024987011217, 4299161600),
  (1, 53, 178268503593027363528582908928, 2147516416),
  (1, 54, 2357480310208665413143530308052, 143428108),
  (1, 55, 28997541035733694010955681497088, 1195773700),
  (1, 56, 32451360189826959082036152731527, 4503438385),
  (1, 57, 796228465712230241482169172480, 2490386),
  (1, 58, 1588277073945782446054178816194, 95),
  (1, 59, 38512509564852343561212657270784, 3284205940),
  (1, 60, 42254377945006839694369525905, 815792256),
  (1, 61, 32967617156137809294766452626432, 4850914722),
  (1, 62, 35503179782552875139885577535956, 4161343594),
  (1, 63, 81706762690088549124961730560, 637534272),
  (2, 1, 123792114982368748216149504, 17415798784),
  (2, 2, 1798996754141660184678, 8707447881),
  (2, 3, 8112840047456739664641449289318, 1073775135),
  (2, 4, 449749188844627696669, 617619584),
  (2, 5, 495168459927891669141389853, 4297278208),
  (2, 6, 7195987014917069872515, 2416443521),
  (2, 7, 32451360189826958527882292200323, 4503372849),
  (2, 8, 953844943842146078718706102784, 17719124692),
  (2, 10, 15261518988573352712014691086848, 10076948640),
  (2, 12, 1432320900189525435853307988480, 6593445906),
  (2, 14, 22917134374698316075679380228608, 4295004928),
  (2, 16, 1429666456267626831609826640050, 9395240977),
  (2, 17, 22867257451480833676851307086002, 17206084609),
  (2, 20, 957045520729574023256294293834, 1981727),
  (2, 21, 15310849778825305753501931929930, 3221799017),
  (2, 24, 30453349192254964025590438559744, 25774125088),
  (2, 27, 1903720428293511163488391790592, 4587538),
  (2, 28, 7724758028897050706847055085568, 1912604672),
  (2, 31, 482991557857815497330678956032, 2206269780),
  (2, 32, 63135905367231693101801720009, 35833930),
  (2, 33, 26937576703641013429888651178185, 22821220748),
  (2, 34, 13469034248293529261639082232113, 10744496160),
  (2, 35, 95072350001565900315080339761, 4891082880),
  (2, 40, 25358930990381401334018608278528, 24697113600),
  (2, 42, 1673718053821056707803425614848, 12884967748),
  (2, 45, 851934923119562040311151645696, 297137280),
  (2, 47, 12680235239981321311389667611648, 539099298),
  (2, 48, 12682078154629280490955361747244, 8741536544),
  (2, 49, 881414299754801649105378476332, 19328278528),
  (2, 54, 1644347053753807029983216926932, 142641676),
  (2, 55, 25356979699165452240525620936916, 1879117898),
  (2, 56, 93077705543309822717172908032, 25846349826),
  (2, 59, 65007719275149893798646775808, 3154155264),
  (2, 61, 14261417479958280518192252321792, 240149092),
  (2, 62, 26145316302526600067824435331072, 1195772928)]

def sectionMaskRow (i : Fin 133) : ℕ × ℕ × ℕ × ℕ :=
  sectionMaskTable[i.1]'(by simp [sectionMaskTable])

def sectionAt (i : Fin 133) : SectionCode :=
  let (tag, c, _, _) := sectionMaskRow i
  if tag = 0 then .point (coordinatesOfCode c)
  else if tag = 1 then .hyperplane (coordinatesOfCode c)
  else .perpendicularMinusPoint (coordinatesOfCode c)

def fullMask (i : Fin 133) : ℕ := (sectionMaskRow i).2.2.1

def selectedMask (i : Fin 133) : ℕ := (sectionMaskRow i).2.2.2

set_option maxRecDepth 8192 in
lemma sectionAt_valid : ∀ i : Fin 133, (sectionAt i).Valid := by decide +kernel

set_option maxRecDepth 8192 in
lemma fullMask_bit :
    ∀ (r : Fin 133) (i : Fin 105), (fullMask r).testBit i.1 = decide ((sectionAt r).containsPlane i) := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma selectedMask_bit :
    ∀ (r : Fin 133) (j : Fin 35), (selectedMask r).testBit j.1 = (fullMask r).testBit (selectedIndex j).1 := by
  decide +kernel

/-- The masks of a disjoint witness. An overlap rejects the witness. -/
def mergeSections : List (Fin 133) → Option (ℕ × ℕ)
  | [] => some (0, 0)
  | i :: rest => do
    let (all, selected) ← mergeSections rest
    if fullMask i &&& all = 0 then
      some (fullMask i ||| all, selectedMask i ||| selected)
    else none

lemma mergeSections_sound (items : List (Fin 133)) {all selected : ℕ}
    (h : mergeSections items = some (all, selected)) :
    ((items.toFinset : Set (Fin 133)).Pairwise fun a b =>
      ∀ i, ¬((sectionAt a).containsPlane i ∧ (sectionAt b).containsPlane i)) ∧
    (∀ i : Fin 105, all.testBit i.1 = true ↔ ∃ r ∈ items, (sectionAt r).containsPlane i) ∧
    (∀ j : Fin 35, selected.testBit j.1 = all.testBit (selectedIndex j).1) := by
  classical
  induction items generalizing all selected with
  | nil =>
    simp only [mergeSections, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons r rest ih =>
    cases hm : mergeSections rest with
    | none => simp [mergeSections, hm] at h
    | some masks =>
      rcases masks with ⟨a, s⟩
      obtain ⟨hp, ha, hs⟩ := ih hm
      by_cases hd : fullMask r &&& a = 0
      · simp [mergeSections, hm, hd] at h
        obtain ⟨rfl, rfl⟩ := h
        have hsep (i : Fin 105) (hr : (sectionAt r).containsPlane i) :
            ¬ ∃ t ∈ rest, (sectionAt t).containsPlane i := by
          intro ht
          have h := congrArg (fun n : ℕ => n.testBit i.1) hd
          simp [Nat.testBit_and, fullMask_bit r i, hr, (ha i).mpr ht] at h
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy i hxyplane
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hx hy
          rcases hx with rfl | hx
          · rcases hy with rfl | hy
            · exact hxy rfl
            · exact hsep i hxyplane.1 ⟨y, hy, hxyplane.2⟩
          · rcases hy with rfl | hy
            · exact hsep i hxyplane.2 ⟨x, hx, hxyplane.1⟩
            · exact hp (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hxy i hxyplane
        · intro i
          simp only [Nat.testBit_or, Bool.or_eq_true, fullMask_bit, decide_eq_true_eq, ha,
            List.mem_cons]
          constructor
          · rintro (h | h)
            · exact ⟨r, Or.inl rfl, h⟩
            · obtain ⟨t, ht, hi⟩ := h
              exact ⟨t, Or.inr ht, hi⟩
          · rintro ⟨t, h | h, hi⟩
            · exact Or.inl (h ▸ hi)
            · exact Or.inr ⟨t, h, hi⟩
        · intro j
          simp only [Nat.testBit_or, selectedMask_bit, hs]
      · simp [mergeSections, hm, hd] at h

/-- Read the selected values of the witness, with optional complement. -/
def witnessCode (compl : Bool) (items : List (Fin 133)) : Option ℕ :=
  (mergeSections items).map fun (_, selected) =>
    if compl then selected ^^^ (2 ^ 35 - 1) else selected

lemma selected_complement_bit :
    ∀ j : Fin 35, (2 ^ 35 - 1 : ℕ).testBit j.1 = true := by decide +kernel

lemma bitValue_selected_complement (n : ℕ) (j : Fin 35) :
    (bitValue (n ^^^ (2 ^ 35 - 1)) j : ℝ) = 1 - (bitValue n j : ℝ) := by
  simp only [bitValue, Nat.testBit_xor, selected_complement_bit]
  cases n.testBit j.1 <;> norm_num

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

open scoped Classical

/-- A checked section witness for the selected code gives the section
form of the entire degree-one function, up to complement. -/
theorem disjointUnionOfSections_or_compl_of_witness
    (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (f : IsotropicSpace Q 2 → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2)) f)
    {n : ℕ} {compl : Bool} {items : List (Fin 133)}
    (hw : witnessCode compl items = some n)
    (hselected : ∀ j, f (planeAt e he (selectedIndex j)) = (bitValue n j : ℝ)) :
    IsDisjointUnionOfSections hV hQ f ∨ IsDisjointUnionOfSections hV hQ (fun S => 1 - f S) := by
  cases hm : mergeSections items with
  | none => simp [witnessCode, hm] at hw
  | some masks =>
    rcases masks with ⟨a, s⟩
    obtain ⟨hp, ha, hs⟩ := mergeSections_sound items hm
    let C := items.toFinset.image sectionAt
    have hv (c : SectionCode) (hc : c ∈ C) : c.Valid := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact sectionAt_valid i
    have hd : (C : Set SectionCode).Pairwise fun a b =>
        ∀ i, ¬(a.containsPlane i ∧ b.containsPlane i) := by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact hp hi hj (fun h => hxy (congrArg sectionAt h))
    have heq (j : Fin 35) : (bitValue s j : ℝ) =
        if ∃ c ∈ C, c.containsPlane (selectedIndex j) then 1 else 0 := by
      have hbit : s.testBit j.1 = true ↔ ∃ c ∈ C, c.containsPlane (selectedIndex j) := by
        rw [hs j, ha]
        constructor
        · rintro ⟨i, hi, hp⟩
          exact ⟨sectionAt i, Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩, hp⟩
        · rintro ⟨c, hc, hp⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
          exact ⟨i, List.mem_toFinset.mp hi, hp⟩
      by_cases h : s.testBit j.1 = true
      · simp [bitValue, h, hbit.mp h]
      · have hn : ¬ ∃ c ∈ C, c.containsPlane (selectedIndex j) := fun hx => h (hbit.mpr hx)
        rw [bitValue, ite_eq_right h, Int.cast_zero, ite_eq_right hn]
    cases compl with
    | false =>
      have hn : s = n := by simpa [witnessCode, hm] using hw
      left
      exact disjointUnionOfSections_of_matches_selected hV hQ e he f hf C hv hd (fun j =>
        (hselected j).trans (hn ▸ heq j))
    | true =>
      have hn : s ^^^ (2 ^ 35 - 1) = n := by simpa [witnessCode, hm] using hw
      right
      refine disjointUnionOfSections_of_matches_selected hV hQ e he (fun S => 1 - f S)
        (isBooleanDegreeOne_compl hf) C hv hd (fun j => ?_)
      rw [hselected j, ← hn, bitValue_selected_complement, sub_sub_cancel, heq j]

end Grassmann.DegreeOne.Polar.RankThree
