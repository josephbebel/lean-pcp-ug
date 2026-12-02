import UniqueGames.DKKMS.TheoremB.FrontierEdges

namespace UniqueGames.DKKMS.TheoremB

open Grassmann ThreeLin ThreeLin.FoldedEnumerate Boolean Cslib.BitString

/-- For each numbered left vertex, choose its stored basis and the label bijection anchored
at that representative. -/
theorem exists_encodedFoldedLeftLabels (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) (i : Fin (encodedFoldedVertices k ell I.encode).length) :
    let c := foldedEquiv (encodedFoldedVertexEquiv I k ell hthin i)
    ∃ (q : PVertex I.inst k ell)
      (_ : encodePresentedVertex q = encodedFoldedVertexAt k ell I.encode i)
      (hc : (FoldedVertex.mk q.toAVertex : FoldedVertex hthin k ell) = c),
      let red := fun j => q.basis j + I.inst.reduction q.U (q.basis j)
      let R := Submodule.span F2 (Set.range red)
      ∃ (basis : Module.Basis (Fin ell) F2 R)
        (hR : R ⊓ q.toAVertex.H = ⊥) (hL : q.L ≤ R ⊔ q.toAVertex.H)
        (transport : LocalFun R ≃ LocalFun c.repSpace),
        (∀ j, (basis j).val = red j) ∧
        ∀ σ, FoldedVertex.unfold (transport σ) hc = unfoldAt hR σ hL := by
  intro c
  obtain ⟨q, hq, hclass, basis, hbasis⟩ := encodedFoldedLeftVertex_basis I k ell hthin i
  have hc : (FoldedVertex.mk q.toAVertex : FoldedVertex hthin k ell) = c :=
    congrArg (fun c : PClass hthin k ell => foldedEquiv c) hclass
  obtain ⟨hR, hL, transport, ht⟩ := reducedPresentedBasis_labelEquiv hthin q c hc
  exact ⟨q, hq, hc, basis, hR, hL, transport, hbasis, ht⟩

theorem encodedFoldedRightLabels_bits (I : BundledThreeLin) (k ell : ℕ)
    (i : Fin (encodedFoldedRightVertices k ell I.encode).length) :
    let b := (encodedFoldedRightVertexEquiv I k ell i).val
    let row := (encodedFoldedRightVertices k ell I.encode).get i
    ∃ basis : Module.Basis (Fin (ell - 1)) F2 b.L,
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j).val)) = row.2 := by
  intro b row
  obtain ⟨basis, hbasis⟩ := encodedFoldedRightVertexEquiv_basis I k ell i
  have hm : row ∈ encodedFoldedRightVertices k ell I.encode := List.get_mem _ i
  obtain ⟨vs, _, hv⟩ := List.mem_flatMap.mp hm
  obtain ⟨basisRows, hmem, hrow⟩ := List.mem_map.mp hv
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [BundledThreeLin.encode, unary]
  rw [hn] at hmem
  obtain ⟨hlen, _, hshape⟩ := mem_encodedCoordinateSubspaces_basis
    (3 * k) (ell - 1) I.n vs basisRows hmem
  have hr : row.2 = basisRows := (congrArg Prod.snd hrow).symm
  refine ⟨basis, ?_⟩
  simp only [hbasis]
  change (List.ofFn fun j => List.ofFn
    ((toZModSpace (Fin I.n)).symm (decodeCoordinateFamily (ell - 1) I.n row.2 j))) = row.2
  rw [hr]
  exact encode_decodeCoordinateFamily (ell - 1) I.n basisRows hlen
    fun r h => (hshape r h).1

open Classical in
/-- Decode a left label using the representative chosen for that vertex. -/
noncomputable def encodedFoldedLeftLabels (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) (i : Fin (encodedFoldedVertices k ell I.encode).length) :
    Fin (supportMasks ell).length ≃
      LocalFun (foldedEquiv (encodedFoldedVertexEquiv I k ell hthin i)).repSpace := by
  let h := exists_encodedFoldedLeftLabels I k ell hthin i
  let basisData := h.choose_spec.choose_spec.choose_spec
  let unfoldingData := basisData.choose_spec.choose_spec.choose_spec
  exact (supportMaskLocalFunEquiv _ basisData.choose).val.trans unfoldingData.choose

theorem encodedFoldedLeftLabels_apply (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) (i : Fin (encodedFoldedVertices k ell I.encode).length)
    (a : Fin (supportMasks ell).length) :
    let h := exists_encodedFoldedLeftLabels I k ell hthin i
    let q := h.choose
    let hc := h.choose_spec.choose_spec.choose
    let basisData := h.choose_spec.choose_spec.choose_spec
    let hR := basisData.choose_spec.choose
    let hL := basisData.choose_spec.choose_spec.choose
    let σ := (supportMaskLocalFunEquiv _ basisData.choose).val a
    (List.ofFn fun j => bitEquiv (σ (basisData.choose j))) = (supportMasks ell).get a ∧
      FoldedVertex.unfold (encodedFoldedLeftLabels I k ell hthin i a) hc =
        unfoldAt (inst := I.inst) (U := q.U) hR σ hL := by
  dsimp only
  let h := exists_encodedFoldedLeftLabels I k ell hthin i
  let basisData := h.choose_spec.choose_spec.choose_spec
  let chart := supportMaskLocalFunEquiv _ basisData.choose
  exact ⟨chart.prop a, basisData.choose_spec.choose_spec.choose_spec.choose_spec.2 (chart.val a)⟩

/-- Decode a right label using the basis stored on that right vertex. -/
noncomputable def encodedFoldedRightLabels (I : BundledThreeLin) (k ell : ℕ)
    (i : Fin (encodedFoldedRightVertices k ell I.encode).length) :
    Fin (supportMasks (ell - 1)).length ≃
      LocalFun (encodedFoldedRightVertexEquiv I k ell i).val.L :=
  (supportMaskLocalFunEquiv _ (encodedFoldedRightLabels_bits I k ell i).choose).val

theorem encodedFoldedRightLabels_apply_bits (I : BundledThreeLin) (k ell : ℕ)
    (i : Fin (encodedFoldedRightVertices k ell I.encode).length)
    (a : Fin (supportMasks (ell - 1)).length) :
    let basis := (encodedFoldedRightLabels_bits I k ell i).choose
    (List.ofFn fun j => bitEquiv (encodedFoldedRightLabels I k ell i a (basis j))) =
      (supportMasks (ell - 1)).get a :=
  (supportMaskLocalFunEquiv _ (encodedFoldedRightLabels_bits I k ell i).choose).prop a

theorem encodedGoodEdge_accepts_numbered (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (edge : EncodedGoodEdge)
    (he : edge ∈ encodedGoodEdges k ell num den I.encode)
    (l : Fin (encodedFoldedVertices k ell I.encode).length)
    (r : Fin (encodedFoldedRightVertices k ell I.encode).length)
    (g : FoldedEdge hthin k ell)
    (hl : foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l) = g.left)
    (hr : (encodedFoldedRightVertexEquiv I k ell r).val = g.right)
    (hidx : encodedFoldedVertexIndex k ell I.encode (edge.1.1, edge.2.1.1.2) = l.val)
    (htuple : edge.1.1 = (g.witness.U.sort (· ≤ ·)).map Fin.val)
    (hrow : ((encodedFoldedRightVertices k ell I.encode).get r).2 = edge.2.1.1.1)
    (a : Fin (supportMasks ell).length) (b : Fin (supportMasks (ell - 1)).length) :
    encodedApplyGoodEdge k ell I.encode edge ((supportMasks ell).get a) =
        (supportMasks (ell - 1)).get b ↔
      g.Accepts (hl ▸ encodedFoldedLeftLabels I k ell hthin l a)
        (hr ▸ encodedFoldedRightLabels I k ell r b) := by
  cases g with
  | mk left right witness witness_mem nested =>
    dsimp only at hl hr
    cases hl
    cases hr
    let data := exists_encodedFoldedLeftLabels I k ell hthin l
    let q := data.choose
    let hc := data.choose_spec.choose_spec.choose
    let basisData := data.choose_spec.choose_spec.choose_spec
    let basis := basisData.choose
    let transportData := basisData.choose_spec.choose_spec.choose_spec
    let σ := (supportMaskLocalFunEquiv _ basis).val a
    let rb := (encodedFoldedRightLabels_bits I k ell r).choose
    have hq : encodePresentedVertex q = encodedFoldedVertexAt k ell I.encode l :=
      data.choose_spec.choose
    have hbits := (encodedFoldedLeftLabels_apply I k ell hthin l a).1
    have hb := (encodedFoldedRightLabels_bits I k ell r).choose_spec
    have h := encodedGoodEdge_accepts_unfolded I k ell num den hthin edge he q
      (hidx.symm ▸ hq) ⟨_, _, witness, witness_mem, nested⟩ hc htuple rb
      (hrow.symm.trans hb.symm) _ _ transportData.choose transportData.choose_spec.2
      σ (encodedFoldedRightLabels I k ell r b)
    have hlabel := encodedFoldedRightLabels_apply_bits I k ell r b
    have hbasis (j : Fin ell) : (basis j).val = q.basis j + I.inst.reduction q.U (q.basis j) :=
      transportData.choose_spec.1 j
    have hbits' : (List.ofFn fun j => bitEquiv (σ
        ⟨q.basis j + I.inst.reduction q.U (q.basis j), Submodule.subset_span ⟨j, rfl⟩⟩)) =
        (supportMasks ell).get a := by
      refine (congrArg List.ofFn (funext fun j => ?_)).trans hbits
      exact congrArg (fun v => bitEquiv (σ v)) (Subtype.ext (hbasis j).symm)
    dsimp only at h
    rw [hbits', hlabel] at h
    exact h

theorem encodedGoodEdgeEquiv_accepts (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (hthin : I.inst.PairwiseThin)
    (i : Fin (encodedGoodEdges k ell num den I.encode).length) :
    let rows := encodedGoodEdges k ell num den I.encode
    let edge := rows.get i
    let x := (encodedGoodEdgeEquiv I k ell num den hd hn i).val
    let g := foldedEdgeOf hthin x.prop
    ∃ (l : Fin (encodedFoldedVertices k ell I.encode).length)
      (r : Fin (encodedFoldedRightVertices k ell I.encode).length)
      (hl : foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l) = g.left)
      (hr : (encodedFoldedRightVertexEquiv I k ell r).val = g.right),
      encodedFoldedVertexIndex k ell I.encode (edge.1.1, edge.2.1.1.2) = l.val ∧
      encodedGoodEdgeRightIndex k ell I.encode edge = r.val ∧
      ∀ (a : Fin (supportMasks ell).length) (b : Fin (supportMasks (ell - 1)).length),
        encodedApplyGoodEdge k ell I.encode edge ((supportMasks ell).get a) =
          (supportMasks (ell - 1)).get b ↔
        g.Accepts (hl ▸ encodedFoldedLeftLabels I k ell hthin l a)
          (hr ▸ encodedFoldedRightLabels I k ell r b) := by
  intro rows edge x g
  have he : edge ∈ rows := List.get_mem rows i
  obtain ⟨l, r, hli, hri, hl, hr⟩ := encodedGoodEdgeEquiv_endpoints I k ell num den hd hn hthin i
  obtain ⟨r', hi, hrow⟩ := (encodedGoodEdges_endpoints I k ell num den hthin edge he).2
  have hry : r' = r := Fin.ext (hi.symm.trans hri)
  subst r'
  have htuple : edge.1.1 = (g.witness.U.sort (· ≤ ·)).map Fin.val :=
    (encodedGoodEdgeDecode I k ell num den hd hn ⟨edge, he⟩).prop.1
  exact ⟨l, r, hl, hr, hli, hri, fun a b =>
    encodedGoodEdge_accepts_numbered I k ell num den hthin edge he l r g hl hr hli
      htuple (congrArg Prod.snd hrow) a b⟩

/-- The serialized DKKMS game for parameters with positive good-edge mass. -/
def foldedGameFromInstance (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k) : MultWeightedGame :=
  foldedGameFromRows k ell num den I.encode
    (fun e he => (encodedGoodEdges_endpoints I k ell num den hthin e he).1)
    (fun e he => by
      obtain ⟨i, hi, _⟩ := (encodedGoodEdges_endpoints I k ell num den hthin e he).2
      rw [hi]
      exact i.isLt)
    (encodedFoldedGame_mass_pos I k ell num den hd hn hne hlk)

theorem foldedGameFromInstance_encode (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k) :
    (foldedGameFromInstance I k ell num den hthin hd hn hne hlk).encode =
      encodedFoldedGame k ell num den I.encode :=
  foldedGameFromRows_encode k ell num den I.encode _ _ _

/-- Decode the left labels of an assignment, reindexing by the folded vertex bijection. -/
noncomputable def decodeFoldedLeftAssignment (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin)
    (labels : Fin (encodedFoldedVertices k ell I.encode).length → Fin (supportMasks ell).length)
    (c : FoldedVertex hthin k ell) : LocalFun c.repSpace :=
  let vertices := (encodedFoldedVertexEquiv I k ell hthin).trans foldedEquiv
  let i := vertices.symm c
  vertices.apply_symm_apply c ▸ encodedFoldedLeftLabels I k ell hthin i (labels i)

/-- Decode the right labels. Vertices with larger support have no edges in the reduction. -/
noncomputable def decodeFoldedRightAssignment (I : BundledThreeLin) (k ell : ℕ)
    (labels : Fin (encodedFoldedRightVertices k ell I.encode).length →
      Fin (supportMasks (ell - 1)).length)
    (b : BVertex (Fin I.n) ell) : LocalFun b.L := by
  classical
  exact if hb : b.V ∈ varSets (Fin I.n) k then
    let i := (encodedFoldedRightVertexEquiv I k ell).symm ⟨b, hb⟩
    cast (congrArg (fun x : {b : BVertex (Fin I.n) ell // b.V ∈ varSets (Fin I.n) k} =>
      LocalFun x.val.L) ((encodedFoldedRightVertexEquiv I k ell).apply_symm_apply ⟨b, hb⟩))
        (encodedFoldedRightLabels I k ell i (labels i))
  else 0

theorem decodeFoldedLeftAssignment_at (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) (labels : _ → Fin (supportMasks ell).length)
    (i : Fin (encodedFoldedVertices k ell I.encode).length) :
    decodeFoldedLeftAssignment I k ell hthin labels
        (foldedEquiv (encodedFoldedVertexEquiv I k ell hthin i)) =
      encodedFoldedLeftLabels I k ell hthin i (labels i) := by
  let equiv := (encodedFoldedVertexEquiv I k ell hthin).trans foldedEquiv
  change (equiv.apply_symm_apply (equiv i) ▸ encodedFoldedLeftLabels I k ell hthin
    (equiv.symm (equiv i)) (labels (equiv.symm (equiv i)))) = _
  generalize_proofs h
  generalize he : equiv.symm (equiv i) = j at h ⊢
  have hij := (equiv.symm_apply_apply i).symm.trans he
  clear he
  subst j
  rfl

theorem decodeFoldedRightAssignment_at (I : BundledThreeLin) (k ell : ℕ)
    (labels : _ → Fin (supportMasks (ell - 1)).length)
    (i : Fin (encodedFoldedRightVertices k ell I.encode).length) :
    decodeFoldedRightAssignment I k ell labels (encodedFoldedRightVertexEquiv I k ell i).val =
      encodedFoldedRightLabels I k ell i (labels i) := by
  let equiv := encodedFoldedRightVertexEquiv I k ell
  unfold decodeFoldedRightAssignment
  rw [dite_eq_left (equiv i).prop]
  change cast (congrArg (fun x : {b : BVertex (Fin I.n) ell // b.V ∈ varSets (Fin I.n) k} =>
    LocalFun x.val.L) (equiv.apply_symm_apply (equiv i)))
      (encodedFoldedRightLabels I k ell (equiv.symm (equiv i)) (labels (equiv.symm (equiv i)))) = _
  generalize_proofs h
  generalize he : equiv.symm (equiv i) = j at h ⊢
  have hij := (equiv.symm_apply_apply i).symm.trans he
  clear he
  subst j
  rfl

theorem foldedGameFromInstance_satisfies (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k)
    (i : Fin (encodedGoodEdges k ell num den I.encode).length) :
    let Q := foldedGameFromInstance I k ell num den hthin hd hn hne hlk
    let x := (encodedGoodEdgeEquiv I k ell num den hd hn i).val
    let g := foldedEdgeOf hthin x.prop
    ∀ σ : Q.toWeighted.game.Assignment,
      Q.toWeighted.game.Satisfies σ i ↔
        g.Accepts (decodeFoldedLeftAssignment I k ell hthin σ.labelA g.left)
          (decodeFoldedRightAssignment I k ell σ.labelB g.right) := by
  intro Q x g σ
  obtain ⟨l, r, hl, hr, hli, hri, ha⟩ :=
    encodedGoodEdgeEquiv_accepts I k ell num den hd hn hthin i
  let rows := encodedGoodEdges k ell num den I.encode
  have hleft : Q.toWeighted.game.left i = l := Fin.ext hli
  have hright : Q.toWeighted.game.right i = r := Fin.ext hri
  have hacc : Q.acc i (σ.labelA l) (σ.labelB r) =
      (encodedApplyGoodEdge k ell I.encode (rows.get i)
          ((supportMasks ell).get (σ.labelA l)) ==
        (supportMasks (ell - 1)).get (σ.labelB r)) :=
    decodeAcc_encodedGoodEdges k ell I.encode rows i _ _
  change Q.acc i (σ.labelA (Q.toWeighted.game.left i))
      (σ.labelB (Q.toWeighted.game.right i)) = true ↔ _
  rw [hleft, hright, hacc, beq_iff_eq]
  refine (ha (σ.labelA l) (σ.labelB r)).trans ?_
  have transport_apply {A : Type} {B : A → Type} (f : ∀ z, B z) {x y : A}
      (h : x = y) : f y = (h ▸ f x) := by cases h; rfl
  have hal : decodeFoldedLeftAssignment I k ell hthin σ.labelA g.left =
      (hl ▸ encodedFoldedLeftLabels I k ell hthin l (σ.labelA l)) := by
    let c := foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l)
    have he : c = g.left := hl
    exact (transport_apply (decodeFoldedLeftAssignment I k ell hthin σ.labelA) he).trans
      (congrArg (fun v : LocalFun c.repSpace => he ▸ v)
        (decodeFoldedLeftAssignment_at I k ell hthin σ.labelA l))
  have har : decodeFoldedRightAssignment I k ell σ.labelB g.right =
      (hr ▸ encodedFoldedRightLabels I k ell r (σ.labelB r)) := by
    let b := (encodedFoldedRightVertexEquiv I k ell r).val
    have he : b = g.right := hr
    exact (transport_apply (decodeFoldedRightAssignment I k ell σ.labelB) he).trans
      (congrArg (fun v : LocalFun b.L => he ▸ v)
        (decodeFoldedRightAssignment_at I k ell σ.labelB r))
  rw [hal, har]

theorem foldedGameFromInstance_assignment_value (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k)
    (h0 : 0 ≤ (num : ℝ) / den) (h1 : (num : ℝ) / den ≤ 1) (hell : ell ≤ k) :
    let Q := foldedGameFromInstance I k ell num den hthin hd hn hne hlk
    let G := foldedGame hthin ((num : ℝ) / den) h0 h1 hne hell hlk
    ∀ σ : Q.toWeighted.game.Assignment,
      Q.toWeighted.game.value σ =
        G.value ⟨decodeFoldedLeftAssignment I k ell hthin σ.labelA,
          decodeFoldedRightAssignment I k ell σ.labelB⟩ := by
  classical
  intro Q G σ
  let τ : G.Assignment := ⟨decodeFoldedLeftAssignment I k ell hthin σ.labelA,
    decodeFoldedRightAssignment I k ell σ.labelB⟩
  let rows := encodedGoodEdges k ell num den I.encode
  let mult := encodedGoodEdgeMultiplicity k ell num den
  let equiv := encodedGoodEdgeEquiv I k ell num den hd hn
  let score (x : ↥(validGoodEdges I.inst ell k)) := if G.Satisfies τ x.val then (1 : ℝ) else 0
  have htotal : (∑ i : Fin Q.nE, Q.mult i) = (rows.map mult).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (mult ∘ rows.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  change Q.toWeighted.game.value σ = G.value τ
  calc
    _ = ∑ i : Fin rows.length,
        ((mult (rows.get i) : ℝ) / ((rows.map mult).sum : ℝ)) * score (equiv i) := by
      unfold WeightedGame.value wexp
      change (∑ i : Fin rows.length, (Q.mult i : ℝ) / ((∑ j, Q.mult j : ℕ) : ℝ) *
        (if Q.toWeighted.game.Satisfies σ i then (1 : ℝ) else 0)) = _
      rw [htotal]
      apply Finset.sum_congr rfl
      intro i _
      have h := foldedGameFromInstance_satisfies I k ell num den hthin hd hn hne hlk i σ
      change Q.toWeighted.game.Satisfies σ i ↔ G.Satisfies τ (equiv i).val at h
      change _ = ((Q.mult i : ℝ) / ((rows.map mult).sum : ℝ)) *
        (if G.Satisfies τ (equiv i).val then (1 : ℝ) else 0)
      rw [if_congr h rfl rfl]
    _ = ∑ x : ↥(validGoodEdges I.inst ell k), G.weight x.val * score x :=
      encodedGoodEdgeEquiv_sum I k ell num den hd hn score
    _ = G.value τ := by
      unfold WeightedGame.value wexp
      exact Finset.sum_coe_sort (validGoodEdges I.inst ell k)
        (fun x : GoodEdge I.inst ell k => G.weight x * (if G.Satisfies τ x then (1 : ℝ) else 0))

theorem weightedValue_eq_of_endpoint_labels {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) (σ τ : G.Assignment)
    (h : ∀ e ∈ G.edges, σ.labelA (G.left e) = τ.labelA (G.left e) ∧
      σ.labelB (G.right e) = τ.labelB (G.right e)) :
    G.value σ = G.value τ := by
  classical
  unfold WeightedGame.value wexp
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨ha, hb⟩ := h e he
  unfold WeightedGame.Satisfies
  dsimp only
  rw [ha, hb]

theorem foldedGameFromInstance_assignment_value_surjective (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k)
    (h0 : 0 ≤ (num : ℝ) / den) (h1 : (num : ℝ) / den ≤ 1) (hell : ell ≤ k) :
    let Q := foldedGameFromInstance I k ell num den hthin hd hn hne hlk
    let G := foldedGame hthin ((num : ℝ) / den) h0 h1 hne hell hlk
    ∀ τ : G.Assignment, ∃ σ : Q.toWeighted.game.Assignment,
      Q.toWeighted.game.value σ = G.value τ := by
  classical
  intro Q G τ
  let σ : Q.toWeighted.game.Assignment :=
    ⟨fun l => (encodedFoldedLeftLabels I k ell hthin l).symm
        (τ.labelA (foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l))),
      fun r => (encodedFoldedRightLabels I k ell r).symm
        (τ.labelB (encodedFoldedRightVertexEquiv I k ell r).val)⟩
  let υ : G.Assignment := ⟨decodeFoldedLeftAssignment I k ell hthin σ.labelA,
    decodeFoldedRightAssignment I k ell σ.labelB⟩
  have hvalue : Q.toWeighted.game.value σ = G.value υ :=
    foldedGameFromInstance_assignment_value I k ell num den hthin hd hn hne hlk h0 h1 hell σ
  refine ⟨σ, hvalue.trans ?_⟩
  have hal (l : Fin (encodedFoldedVertices k ell I.encode).length) :
      υ.labelA (foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l)) =
      τ.labelA (foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l)) :=
    (decodeFoldedLeftAssignment_at I k ell hthin σ.labelA l).trans
      ((encodedFoldedLeftLabels I k ell hthin l).apply_symm_apply _)
  have har (r : Fin (encodedFoldedRightVertices k ell I.encode).length) :
      υ.labelB (encodedFoldedRightVertexEquiv I k ell r).val =
      τ.labelB (encodedFoldedRightVertexEquiv I k ell r).val :=
    (decodeFoldedRightAssignment_at I k ell σ.labelB r).trans
      ((encodedFoldedRightLabels I k ell r).apply_symm_apply _)
  refine weightedValue_eq_of_endpoint_labels G υ τ ?_
  intro x hx
  let equiv := encodedGoodEdgeEquiv I k ell num den hd hn
  let edge : ↥(validGoodEdges I.inst ell k) := ⟨x, hx⟩
  generalize hi : equiv.symm edge = i
  have hex : equiv i = edge := (congrArg equiv hi).symm.trans (equiv.apply_symm_apply edge)
  obtain ⟨l, r, _, _, hl, hr⟩ := encodedGoodEdgeEquiv_endpoints I k ell num den hd hn hthin i
  have hl' : foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l) = G.left x :=
    hl.trans (congrArg (fun e : ↥(validGoodEdges I.inst ell k) =>
      (foldedEdgeOf hthin e.val.prop).left) hex)
  let right (e : ↥(validGoodEdges I.inst ell k)) : BVertex (Fin I.n) ell := bVertexOf e.val.prop
  have hr0 : (encodedFoldedRightVertexEquiv I k ell r).val = right (equiv i) := hr
  have hr1 : right (equiv i) = right edge := congrArg right hex
  have hr' : (encodedFoldedRightVertexEquiv I k ell r).val = right edge := hr0.trans hr1
  have transfer {A : Type} {L : A → Type} (f g : ∀ a, L a) {a b : A}
      (hab : a = b) (h : f a = g a) : f b = g b := by
    cases hab
    exact h
  change _ ∧ υ.labelB (right edge) = τ.labelB (right edge)
  exact ⟨transfer υ.labelA τ.labelA hl' (hal l), transfer υ.labelB τ.labelB hr' (har r)⟩

theorem foldedGameFromInstance_value_range (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k)
    (h0 : 0 ≤ (num : ℝ) / den) (h1 : (num : ℝ) / den ≤ 1) (hell : ell ≤ k) :
    Set.range (foldedGameFromInstance I k ell num den hthin hd hn hne hlk).toWeighted.game.value =
      Set.range (foldedGame hthin ((num : ℝ) / den) h0 h1 hne hell hlk).value := by
  ext v
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨_, (foldedGameFromInstance_assignment_value I k ell num den hthin hd hn
      hne hlk h0 h1 hell σ).symm⟩
  · rintro ⟨τ, rfl⟩
    exact foldedGameFromInstance_assignment_value_surjective I k ell num den hthin hd hn
      hne hlk h0 h1 hell τ

theorem foldedGameFromInstance_gap (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k)
    (h0 : 0 ≤ (num : ℝ) / den) (h1 : (num : ℝ) / den ≤ 1) (hell : ell ≤ k) (t : ℝ) :
    let Q := foldedGameFromInstance I k ell num den hthin hd hn hne hlk
    let G := foldedGame hthin ((num : ℝ) / den) h0 h1 hne hell hlk
    (Q.toWeighted.Yes t ↔ ∃ τ : G.Assignment, t ≤ G.value τ) ∧
      (Q.toWeighted.No t ↔ ∀ τ : G.Assignment, G.value τ ≤ t) := by
  intro Q G
  have hforward := foldedGameFromInstance_assignment_value I k ell num den hthin hd hn
    hne hlk h0 h1 hell
  have hreverse := foldedGameFromInstance_assignment_value_surjective I k ell num den hthin hd hn
    hne hlk h0 h1 hell
  constructor
  · constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨_, (hforward σ) ▸ hσ⟩
    · rintro ⟨τ, hτ⟩
      obtain ⟨σ, hσ⟩ := hreverse τ
      exact ⟨σ, hσ.symm ▸ hτ⟩
  · constructor
    · intro h τ
      obtain ⟨σ, hσ⟩ := hreverse τ
      exact hσ ▸ h σ
    · intro h σ
      exact (hforward σ).symm ▸ h _

theorem foldedGameFromInstance_isDTo1 (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k) (hell1 : 1 ≤ ell) :
    (foldedGameFromInstance I k ell num den hthin hd hn hne hlk).toWeighted.IsDTo1 2 := by
  let Q := foldedGameFromInstance I k ell num den hthin hd hn hne hlk
  let rows := encodedGoodEdges k ell num den I.encode
  have h0 : 0 ≤ (num : ℝ) / den := by positivity
  have h1 : (num : ℝ) / den ≤ 1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast hn)
  have hell : ell ≤ k := by omega
  change Q.toWeighted.game.IsDTo1 2
  intro i _
  let x := (encodedGoodEdgeEquiv I k ell num den hd hn i).val
  let g := foldedEdgeOf hthin x.prop
  obtain ⟨l, r, hl, hr, _, _, ha⟩ := encodedGoodEdgeEquiv_accepts I k ell num den hd hn hthin i
  let left : Fin Q.sA ≃ LocalFun g.left.repSpace :=
    hl ▸ encodedFoldedLeftLabels I k ell hthin l
  let right : Fin Q.sB ≃ LocalFun g.right.L :=
    hr ▸ encodedFoldedRightLabels I k ell r
  obtain ⟨f, hf, hc⟩ := foldedGame_isDTo1 (hthin := hthin) (β := (num : ℝ) / den)
    (h0 := h0) (h1 := h1) (hne := hne) (hell := hell) (hlk := hlk) hell1
    x (encodedGoodEdgeEquiv I k ell num den hd hn i).prop
  let p := fun a => right.symm (f (left a))
  refine ⟨p, ?_, ?_⟩
  · intro a b
    change Q.acc i a b = true ↔ p a = b
    have hacc := decodeAcc_encodedGoodEdges k ell I.encode rows i a b
    change _ ↔ p a = b
    rw [show Q.acc i a b = _ from hacc, beq_iff_eq]
    have h : g.Accepts (left a) (right b) ↔ f (left a) = right b := hf _ _
    have he : p a = b ↔ f (left a) = right b := right.symm_apply_eq
    have hlab : g.Accepts (hl ▸ encodedFoldedLeftLabels I k ell hthin l a)
        (hr ▸ encodedFoldedRightLabels I k ell r b) ↔ g.Accepts (left a) (right b) := by
      have cast_apply {A B : Type} {L : B → Type} {u v : B} (huv : u = v)
          (e : A ≃ L u) (z : A) : (huv ▸ e) z = (huv ▸ e z) := by
        cases huv
        rfl
      have hla : left a = (hl ▸ encodedFoldedLeftLabels I k ell hthin l a) :=
        cast_apply (L := fun c : FoldedVertex hthin k ell => LocalFun c.repSpace)
          hl (encodedFoldedLeftLabels I k ell hthin l) a
      have hrb : right b = (hr ▸ encodedFoldedRightLabels I k ell r b) :=
        cast_apply (L := fun v : BVertex (Fin I.n) ell => LocalFun v.L)
          hr (encodedFoldedRightLabels I k ell r) b
      rw [hla, hrb]
    exact (ha a b).trans (hlab.trans (h.trans he.symm))
  · intro b
    let equiv : {a : Fin Q.sA // p a = b} ≃ {σ : LocalFun g.left.repSpace // f σ = right b} :=
      left.subtypeEquiv (fun a => right.symm_apply_eq)
    exact (Nat.card_congr equiv).trans (hc (right b))

end UniqueGames.DKKMS.TheoremB
