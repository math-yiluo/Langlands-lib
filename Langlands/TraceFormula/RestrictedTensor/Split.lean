import Langlands.TraceFormula.RestrictedTensor.AdelicSplitting
import Langlands.TraceFormula.RestrictedTensor.FiniteProductIntegration
import Langlands.TraceFormula.RestrictedTensor.TailProjection

/-!
# Splitting the integrated action of a test function with a unit tail

Let `G` be an affine group scheme locally of finite type over a number field `F`, with the
groups `G(F_v)` at the finite places locally compact, and let `U v` be compact open subgroups
of the `G(F_v)` forming a uniformly integral family such that every adelic point has its
component in `U v` at almost all `v`. Fix Haar measures `μ_p`, `μ∞` and `ν` on `G(F_p)`,
`G(F_∞)` and `G(𝔸_F)`. Let `π` be an action of `G(𝔸_F)` by isometries with continuous orbit
maps on a complex Hilbert space, let `Σ` be a finite set of finite places, let `finf` be
`μ∞`-integrable and `w_p` Schwartz–Bruhat, and let the function

`f(g) = finf(g_∞) · ∏_{p ∈ Σ} w_p(g_p) · 1[g_v ∈ U v for all finite v ∉ Σ]`

be `ν`-integrable. `exists_tailSplit` produces a constant `κ > 0` depending on `Σ` but not on
`π`, `finf`, `w` (in the proof, the Haar measure of the compact tail in the complementary
factor of `G(F_∞) × ∏_{p ∈ Σ} G(F_p)`) such that

* the integrated operator of `f` is `(∏_{p ∈ Σ} π(w_p)) ∘ π_∞(finf) ∘ κ · E_Σ`, where `E_Σ`
  is the projection onto the vectors fixed by `compactTail U Σ` (`tailProjection`);
* the box `{g | g_∞ ∈ C, g_v ∈ U v for all v}` has measure `μ∞(C) · ∏_{p ∈ Σ} μ_p(U p) · κ`.

`exists_uniformTailSplit`: if `μ_p (U p) = 1` for `p` outside a finite set `Ebad`, one `κ > 0`
satisfies the operator identity for all finite `Σ ⊇ Ebad`; by `exists_uniformTailSplit_box`,
this `κ` can be chosen to satisfy the box identity for `Ebad` as well. The general splitting
identity is `integrate_split`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.RestrictedTensor

set_option backward.isDefEq.respectTransparency false

universe u uL uA uE

section Commute

variable {X₁ : Type*} {X₂ : Type*} [Group X₁] [MeasurableSpace X₁] [Group X₂] [MeasurableSpace X₂]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Integrated operators of two norm-preserving actions with almost everywhere strongly
measurable orbit maps commute if every operator of the first action commutes with every
operator of the second. -/
theorem commute_integrate_integrate (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    (π₁ : X₁ →* (E →L[ℂ] E)) (π₂ : X₂ →* (E →L[ℂ] E)) (hn₁ : ∀ g x, ‖π₁ g x‖ = ‖x‖)
    (hm₁ : ∀ x, AEStronglyMeasurable (fun g => π₁ g x) μ₁) (hn₂ : ∀ g x, ‖π₂ g x‖ = ‖x‖)
    (hm₂ : ∀ x, AEStronglyMeasurable (fun g => π₂ g x) μ₂) (h : ∀ x y, Commute (π₁ x) (π₂ y))
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) :
    Commute (integrate μ₁ π₁ hn₁ hm₁ f₁) (integrate μ₂ π₂ hn₂ hm₂ f₂) :=
  commute_integrate μ₂ π₂ hn₂ hm₂ _
    (fun y => (commute_integrate μ₁ π₁ hn₁ hm₁ (π₂ y) (fun x => (h x y).symm) f₁).symm) f₂

end Commute

section Generic

variable {n : ℕ} {L : Fin n → Type uL}
  [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]
  {A : Type uA} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  (proj : ∀ i, A →ₜ* L i) (inc : ∀ i, L i →ₜ* A)
  (hproj : ∀ i (x : L i) j, proj j (inc i x) = Pi.mulSingle i x j)
  (haway : ∀ i (x : L i) (z : A), proj i z = 1 → Commute (inc i x) z)

omit [∀ i, IsTopologicalGroup (L i)] [IsTopologicalGroup A] in
include hproj haway in
theorem pairwise_commute_inc : Pairwise fun i j => ∀ x y, Commute (inc i x) (inc j y) := by
  intro i j hij x y
  apply haway
  rw [hproj, Pi.mulSingle_eq_of_ne hij]

omit [∀ i, IsTopologicalGroup (L i)] in
/-- **Splitting the integrated action.** Let `A ≅ (∏ᵢ Lᵢ) × D` through the insertions and the
common kernel `D` of the projections, with `ν` the image of `(∏ᵢ μᵢ) × ν_D`. For a weight
`(∏ᵢ fᵢ(projᵢ g)) · w(g)` with `w` right invariant by the insertions, the integrated operator
is the product of the local integrated operators and the integrated operator of `w` on `D`. -/
theorem integrate_split [∀ i, SecondCountableTopology (L i)] [∀ i, MeasurableSpace (L i)]
    [∀ i, BorelSpace (L i)] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology (awayFactors proj)]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μloc : ∀ i, Measure (L i)) [∀ i, SigmaFinite (μloc i)] (ν : Measure A)
    (νD : Measure (awayFactors proj)) [SigmaFinite νD]
    (hmap : Measure.map (splitFactors proj inc (pairwise_commute_inc proj inc hproj haway) hproj
      haway) ((Measure.pi μloc).prod νD) = ν)
    (π : A →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)
    (f : ∀ i, L i → ℂ) (fw : A → ℂ) (hfw : ∀ g i x, fw (g * inc i x) = fw g) :
    integrate ν π hn (fun x => (hc x).aestronglyMeasurable)
        (fun g => (∏ i, f i (proj i g)) * fw g) =
      ((List.finRange n).map fun i => integrate (μloc i) (π.comp (inc i).toMonoidHom)
          (fun g => hn (inc i g))
          (fun x => ((hc x).comp (inc i).continuous).aestronglyMeasurable) (f i)).prod *
        integrate νD (π.comp (awayFactors proj).subtype) (fun z => hn z)
          (fun x => ((hc x).comp continuous_subtype_val).aestronglyMeasurable)
          (fun z => fw z) := by
  classical
  have hpair := pairwise_commute_inc proj inc hproj haway
  let D := awayFactors proj
  let d := splitFactors proj inc hpair hproj haway
  let μX := Measure.pi μloc
  let A₁ := π.comp (insertFactors inc hpair).toMonoidHom
  let A₂ := π.comp (awayFactors proj).subtype
  have hA₁n (z : ∀ i, L i) (x : E) : ‖A₁ z x‖ = ‖x‖ := hn _ x
  have hA₁c (x : E) : Continuous fun z => A₁ z x :=
    (hc x).comp (insertFactors inc hpair).continuous
  let X (i : Fin n) := integrate (μloc i) (π.comp (inc i).toMonoidHom) (fun g => hn (inc i g))
    (fun x => ((hc x).comp (inc i).continuous).aestronglyMeasurable) (f i)
  let k : A → ℂ := fun g => (∏ i, f i (proj i g)) * fw g
  have hk : k ∘ d = fun p : (∀ i, L i) × D => (∏ i, f i (p.1 i)) * fw p.2 := by
    funext p
    have he := congrFun (project_splitFactors proj inc hpair hproj haway p.1 p.2)
    have hfw' : fw (d p) = fw p.2 := by
      change fw (insertFactors inc hpair p.1 * p.2) = fw p.2
      rw [(commute_insertFactors_away proj inc hpair haway p.1 p.2).eq]
      exact right_invariant_insertFactors inc hpair fw hfw p.2 p.1
    change (∏ i, f i (proj i (d p))) * fw (d p) = _
    simp only [hfw']
    congr 1
    exact Finset.prod_congr rfl fun i _ => congrArg (f i) (he i)
  let πd := π.comp d.toMonoidHom
  have htrans := integrate_equiv d (μX.prod νD) ν hmap π hn hc k
  rw [hk] at htrans
  have hp := integrate_prod μX νD πd (fun p => hn (d p))
    (fun x => (hc x).comp d.continuous) (fun z => ∏ i, f i (z i)) (fun z => fw (z : D))
  have hleft : πd.comp (MonoidHom.inl (∀ i, L i) D) = A₁ := by
    ext z : 1
    change π (insertFactors inc hpair z * ((1 : D) : A)) = π (insertFactors inc hpair z)
    simp
  have hright : πd.comp (MonoidHom.inr (∀ i, L i) D) = A₂ := by
    ext z : 1
    change π (insertFactors inc hpair 1 * (z : A)) = π z
    simp
  have hleft' : integrate μX (πd.comp (MonoidHom.inl (∀ i, L i) D))
      (fun z => hn (d (z, 1)))
      (fun x => ((hc x).comp (d.continuous.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (fun z => ∏ i, f i (z i)) = ((List.finRange n).map X).prod := by
    refine (integrate_congr_action _ _ _ _ _ hleft hA₁n
      (fun x => (hA₁c x).aestronglyMeasurable) _).trans ?_
    rw [integrate_finProduct n L μloc A₁ hA₁n hA₁c f]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    have hA : A₁.comp (MonoidHom.mulSingle L i) = π.comp (inc i).toMonoidHom := by
      apply MonoidHom.ext
      intro y
      change π (insertFactors inc hpair (Pi.mulSingle i y)) = π (inc i y)
      rw [insertFactors_single]
    exact integrate_congr_action _ _ _ _ _ hA _ _ _
  have hright' : integrate νD (πd.comp (MonoidHom.inr (∀ i, L i) D))
      (fun z => hn (d (1, z)))
      (fun x => ((hc x).comp (d.continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun z => fw (z : D)) = integrate νD A₂ (fun z => hn z)
          (fun x => ((hc x).comp continuous_subtype_val).aestronglyMeasurable)
          (fun z => fw z) :=
    integrate_congr_action _ _ _ _ _ hright _ _ _
  exact htrans.trans (hp.trans (congrArg₂ (· * ·) hleft' hright'))

end Generic

section Adelic

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "Adeles" => AdelicGroupPoints F G

/-- An inserted archimedean point, or a point inserted at a place of `places`, has trivial
component at every finite place outside `places`. -/
theorem atPlace_selectedInsertion {places : Finset (Langlands.Global.FinitePlace F)}
    {v : Langlands.Global.FinitePlace F} (hv : v ∉ places) (o : Option places)
    (x : SelectedGroup (G := G) o) : atPlace F G (.inr v) (selectedInsertion o x) = 1 := by
  cases o with
  | none => exact finitePlace_of_infinite F G v x
  | some p =>
    refine atPlace_ofPlace_of_ne F G _ _ (fun h => hv ?_) x
    have h' := Sum.inr_injective h
    subst h'
    exact p.2

variable [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))

open scoped Classical in
/-- **Splitting off the places of `places` and the archimedean component.** Let `G` be affine
and locally of finite type, the `U v` compact and uniformly integral, with every adelic point in
`U v` at almost all `v`, and `μp v`, `μinf`, `ν` Haar measures. For a finite set
`places` of finite places there is `κ > 0` such that the box
`{g | g_∞ ∈ C, g_v ∈ U v for all v}` has measure `μinf C · ∏_{p ∈ places} μp p (U p) · κ`,
and such that for every isometric action `π` with continuous orbit maps the integrated
operator of `finf(g_∞) · ∏_{p ∈ places} w p (g_p) · 1[g_v ∈ U v for v ∉ places]` is
`(∏_{p ∈ places} π(w p)) ∘ π_∞(finf) ∘ κ · tailProjection U π places`, for `μinf`-integrable
`finf` and Schwartz–Bruhat `w p` such that this function is `ν`-integrable. -/
theorem exists_tailSplit
    (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure Adeles) [ν.IsHaarMeasure] (places : Finset (Langlands.Global.FinitePlace F)) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ C : Set (InfiniteAdelicGroupPoints F G),
        ν {g | infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v} =
          μinf C * (∏ p ∈ places, μp p (U p)) * ENNReal.ofReal κ) ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (π : Adeles →* (E →L[ℂ] E)) (hπn : ∀ a x, ‖π a x‖ = ‖x‖)
        (hπc : ∀ x, Continuous fun a => π a x)
        (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (w : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (fun g => finf (infinite F G g) *
            (∏ p : places, w p.1 (atPlace F G (.inr p.1) g)) *
            Set.indicator {g' : Adeles | ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
              (fun _ => (1 : ℂ)) g) ν),
        Analysis.integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) _
            hf =
          (places.toList.map fun p => heckeOperator (μp p) π (ofPlace F G (.inr p)) hπn
              (fun x => (hπc x).comp (continuous_ofPlace F G _)) (w p)).prod ∘L
            (Analysis.integratedIsometricAction μinf (π.comp (ofInfinite F G).toMonoidHom)
                (fun _ x => hπn _ x)
                (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable)
                finf hfinf ∘L
              ((κ : ℂ) • tailProjection U π places)) := by
  -- the selected coordinates
  let key := (Fintype.equivFin (Option places)).symm
  let n := Fintype.card (Option places)
  let proj (k : Fin n) := selectedProjection (G := G) (key k)
  let inc (k : Fin n) := selectedInsertion (G := G) (key k)
  let μp' : ∀ p : places, Measure (PlaceGroupPoints F G (.inr p.1)) := fun p => μp p.1
  let m (k : Fin n) := selectedMeasure μinf μp' (key k)
  have hproj (k) (x : SelectedGroup (G := G) (key k)) (l) :
      proj l (inc k x) = Pi.mulSingle (M := fun j => SelectedGroup (G := G) (key j)) k x l := by
    by_cases eq : l = k
    · subst l
      rw [Pi.mulSingle_eq_same]
      exact selectedProjection_insert _ _
    · rw [Pi.mulSingle_eq_of_ne eq]
      exact selectedProjection_insert_of_ne (fun h => eq (key.injective h)) x
  have haway (k) (x : SelectedGroup (G := G) (key k)) (a : Adeles)
      (ha : proj k a = 1) : Commute (inc k x) a := selectedInsertion_commute_of_one _ _ _ ha
  have hpair := pairwise_commute_inc proj inc hproj haway
  -- the complementary factor and its Haar measure
  let D := awayFactors proj
  have hDc : IsClosed (D : Set Adeles) :=
    isClosed_eq (projectFactors proj).continuous continuous_const
  have : LocallyCompactSpace D := hDc.locallyCompactSpace
  have : SecondCountableTopology D := inferInstanceAs (SecondCountableTopology (D : Set Adeles))
  let d := splitFactors proj inc hpair hproj haway
  obtain ⟨νD, hνD, hmap⟩ := exists_productHaar d (Measure.pi m) ν
  -- membership in `D`
  have hmemD (g : Adeles) :
      g ∈ D ↔ infinite F G g = 1 ∧ ∀ p ∈ places, atPlace F G (.inr p) g = 1 := by
    rw [mem_awayFactors]
    constructor
    · intro h
      refine ⟨?_, fun p hp => ?_⟩
      · have hgen : ∀ o : Option places, o = none →
            selectedProjection (G := G) o g = 1 → infinite F G g = 1 := by
          rintro o rfl h0
          exact h0
        exact hgen _ (key.apply_symm_apply none) (h (key.symm none))
      · have hgen : ∀ o : Option places, o = some ⟨p, hp⟩ →
            selectedProjection (G := G) o g = 1 → atPlace F G (.inr p) g = 1 := by
          rintro o rfl h0
          exact h0
        exact hgen _ (key.apply_symm_apply _) (h (key.symm (some ⟨p, hp⟩)))
    · rintro ⟨h1, h2⟩ k
      have hall : ∀ o : Option places, selectedProjection (G := G) o g = 1 := by
        rintro (_ | p)
        · exact h1
        · exact h2 p.1 p.2
      exact hall (key k)
  have hKD : compactTail U places ≤ D := fun g hg => by
    obtain ⟨h1, h2, -⟩ := (mem_compactTail U).mp hg
    exact (hmemD g).mpr ⟨h1, h2⟩
  let KD : Subgroup D := (compactTail U places).subgroupOf D
  have hmemKD (z : D) : z ∈ KD ↔ ∀ v, v ∉ places → atPlace F G (.inr v) (z : Adeles) ∈ U v := by
    change (z : Adeles) ∈ compactTail U places ↔ _
    obtain ⟨h1, h2⟩ := (hmemD z).mp z.2
    rw [mem_compactTail]
    exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
  -- the measure of the compact tail inside `D`
  have hKDc : (KD : Set D) = Subtype.val ⁻¹' (compactTail U places : Set Adeles) :=
    Subgroup.coe_subgroupOf _ _
  have hKDt : (KD : Set D) = Subtype.val ⁻¹' (tail U places : Set Adeles) := by
    ext z
    exact hmemKD z
  have hKDopen : IsOpen (KD : Set D) := by
    rw [hKDt]
    exact (isOpen_tail U hev places).preimage continuous_subtype_val
  have hKDcpt : IsCompact (KD : Set D) := by
    rw [hKDc]
    exact hDc.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_compactTail U hUc hint places)
  have hKDpos : 0 < νD (KD : Set D) := hKDopen.measure_pos νD ⟨1, KD.one_mem⟩
  have hKDfin : νD (KD : Set D) ≠ ⊤ := hKDcpt.measure_lt_top.ne
  -- inserted points have trivial components outside `places`
  have hins (z : ∀ k, SelectedGroup (G := G) (key k)) (v : Langlands.Global.FinitePlace F)
      (hv : v ∉ places) : atPlace F G (.inr v) (insertFactors inc hpair z) = 1 := by
    have h : (atPlace F G (.inr v)).toMonoidHom.comp (insertFactors inc hpair).toMonoidHom = 1 := by
      apply MonoidHom.pi_ext
      intro k x
      change atPlace F G (.inr v) (insertFactors inc hpair (Pi.mulSingle k x)) = 1
      rw [insertFactors_single]
      exact atPlace_selectedInsertion hv (key k) x
    exact DFunLike.congr_fun h z
  refine ⟨νD.real (KD : Set D), ?_, ?_, ?_⟩
  · rw [measureReal_def]
    exact ENNReal.toReal_pos hKDpos.ne' hKDfin
  · -- the box identity
    intro C
    let B : (o : Option places) → Set (SelectedGroup (G := G) o)
      | none => C
      | some p => (U p.1 : Set (PlaceGroupPoints F G (.inr p.1)))
    have hsel (g : Adeles) : (∀ o : Option places, selectedProjection (G := G) o g ∈ B o) ↔
        infinite F G g ∈ C ∧ ∀ p ∈ places, atPlace F G (.inr p) g ∈ U p := by
      constructor
      · intro h
        exact ⟨h none, fun p hp => h (some ⟨p, hp⟩)⟩
      · rintro ⟨h1, h2⟩ (_ | p)
        · exact h1
        · exact h2 p.1 p.2
    have hbox (g : Adeles) : (infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v) ↔
        (∀ o : Option places, selectedProjection (G := G) o g ∈ B o) ∧
          ∀ v, v ∉ places → atPlace F G (.inr v) g ∈ U v := by
      rw [hsel g]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun p _ => h2 p⟩, fun v _ => h2 v⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun v => if hv : v ∈ places then h2 v hv else h3 v hv⟩
    have hpre : d ⁻¹' {g | infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v} =
        (Set.univ.pi fun k => B (key k)) ×ˢ (KD : Set D) := by
      ext ⟨z, r⟩
      have hdz (k : Fin n) : selectedProjection (G := G) (key k) (d (z, r)) = z k :=
        congrFun (project_splitFactors proj inc hpair hproj haway z r) k
      have hout (v : Langlands.Global.FinitePlace F) (hv : v ∉ places) :
          atPlace F G (.inr v) (d (z, r)) = atPlace F G (.inr v) (r : Adeles) := by
        rw [splitFactors_apply, map_mul, hins z v hv, one_mul]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ_pi,
        SetLike.mem_coe]
      rw [hbox, hmemKD r]
      refine and_congr ?_ (forall₂_congr fun v hv => by rw [hout v hv])
      refine key.symm.forall_congr_left.trans (forall_congr' fun k => ?_)
      change selectedProjection (G := G) (key k) (d (z, r)) ∈ B (key k) ↔ _
      rw [hdz k]
    have hmeasure : ν {g | infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v} =
        ((Measure.pi m).prod νD)
          (d ⁻¹' {g | infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v}) := by
      rw [← hmap]
      exact MeasurableEquiv.map_apply d.toHomeomorph.toMeasurableEquiv _
    have hprodm : (∏ k, m k (B (key k))) = μinf C * ∏ p ∈ places, μp p (U p) := by
      refine (key.prod_comp (fun o => selectedMeasure μinf μp' o (B o))).trans
        ((Fintype.prod_option _).trans ?_)
      exact congrArg (μinf C * ·) (Finset.prod_coe_sort places fun p => μp p (U p))
    rw [hmeasure, hpre, Measure.prod_prod, Measure.pi_pi, hprodm, ofReal_measureReal hKDfin]
  · -- the operator identity
    intro E _ _ _ π hπn hπc finf hfinf w hf
    let weights : (o : Option places) → SelectedGroup (G := G) o → ℂ
      | none => finf
      | some p => w p.1
    let S : Set Adeles := {g' | ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
    let fw : Adeles → ℂ := S.indicator fun _ => (1 : ℂ)
    have hprod (g : Adeles) : (∏ k, weights (key k) (proj k g)) =
        finf (infinite F G g) * ∏ p : places, w p.1 (atPlace F G (.inr p.1) g) :=
      (key.prod_comp (fun o => weights o (selectedProjection o g))).trans (Fintype.prod_option _)
    have hfw (g : Adeles) (k : Fin n) (x : SelectedGroup (G := G) (key k)) :
        fw (g * inc k x) = fw g := by
      have hset : g * inc k x ∈ S ↔ g ∈ S := by
        refine forall₂_congr fun v hv => ?_
        rw [map_mul, show atPlace F G (.inr v) (inc k x) = 1 from
          atPlace_selectedInsertion hv (key k) x, mul_one]
      by_cases hg : g ∈ S
      · simp only [fw]
        rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hset.mpr hg)]
      · simp only [fw]
        rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun h => hg (hset.mp h))]
    have hweight : (fun g => (∏ k, weights (key k) (proj k g)) * fw g) = fun g =>
        finf (infinite F G g) * (∏ p : places, w p.1 (atPlace F G (.inr p.1) g)) *
          S.indicator (fun _ => (1 : ℂ)) g :=
      funext fun g => congrArg (· * fw g) (hprod g)
    have hOp : Analysis.integratedIsometricAction ν π hπn
        (fun x => (hπc x).aestronglyMeasurable) _ hf =
        integrate ν π hπn (fun x => (hπc x).aestronglyMeasurable)
          (fun g => (∏ k, weights (key k) (proj k g)) * fw g) := by
      rw [hweight, integrate_eq ν π hπn _ _ hf]
    have hsplit := integrate_split proj inc hproj haway m ν νD hmap π hπn hπc
      (fun k => weights (key k)) fw hfw
    -- the complementary factor gives the tail projection
    have hcongr : ∀ (M N : Submodule ℂ E) [M.HasOrthogonalProjection]
        [N.HasOrthogonalProjection], M = N → M.starProjection = N.starProjection := by
      rintro M N _ _ rfl
      rfl
    have htail : integrate νD (π.comp (awayFactors proj).subtype) (fun z => hπn z)
        (fun x => ((hπc x).comp continuous_subtype_val).aestronglyMeasurable)
        (fun z => fw z) = ((νD.real (KD : Set D) : ℝ) : ℂ) • tailProjection U π places := by
      have hfwD : (fun z : D => fw z) = (KD : Set D).indicator fun _ => (1 : ℂ) := by
        funext z
        by_cases hz : z ∈ KD
        · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hz)]
          simp only [fw]
          exact Set.indicator_of_mem (show (z : Adeles) ∈ S from (hmemKD z).mp hz) _
        · rw [Set.indicator_of_notMem (fun h => hz (SetLike.mem_coe.mp h))]
          simp only [fw]
          exact Set.indicator_of_notMem (fun h : (z : Adeles) ∈ S => hz ((hmemKD z).mpr h)) _
      have hmeasKD : MeasurableSet (KD : Set D) := hKDopen.measurableSet
      have hintKD : Integrable ((KD : Set D).indicator fun _ => (1 : ℂ)) νD :=
        (integrable_indicator_iff hmeasKD).mpr (integrableOn_const hKDfin)
      rw [hfwD, integrate_eq _ _ _ _ _ hintKD,
        integratedIsometricAction_indicator_subgroup νD _ _ _ KD hmeasKD hintKD]
      have hsub : fixedSubspace ((π.comp (awayFactors proj).subtype).comp KD.subtype) =
          fixedSubspace (π.comp (compactTail U places).subtype) := by
        ext x
        simp only [mem_fixedSubspace]
        constructor
        · intro h k
          exact h ⟨⟨k, hKD k.2⟩, k.2⟩
        · intro h k
          exact h ⟨(k : D), k.2⟩
      have hP : fixedProjection ((π.comp (awayFactors proj).subtype).comp KD.subtype) =
          tailProjection U π places := hcongr _ _ hsub
      rw [hP]
      ext x
      rw [smul_apply, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    -- the local operators
    let Xo : Option (Langlands.Global.FinitePlace F) → E →L[ℂ] E
      | none => integrate μinf (π.comp (ofInfinite F G).toMonoidHom) (fun g x => hπn _ x)
          (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable) finf
      | some p => integrate (μp p) (π.comp (ofPlace F G (.inr p))) (fun y x => hπn _ x)
          (fun x => ((hπc x).comp (continuous_ofPlace F G _)).aestronglyMeasurable) (w p)
    have hXo : ∀ o : Option places, integrate (selectedMeasure μinf μp' o)
        (π.comp (selectedInsertion o).toMonoidHom) (fun g => hπn (selectedInsertion o g))
        (fun x => ((hπc x).comp (selectedInsertion o).continuous).aestronglyMeasurable)
        (weights o) = Xo (o.map Subtype.val) := by
      rintro (_ | p)
      · rfl
      · rfl
    have hcommXo : ∀ a b : Option (Langlands.Global.FinitePlace F), a ≠ b →
        Commute (Xo a) (Xo b) := by
      have hinf (q : Langlands.Global.FinitePlace F) :
          Commute (Xo none) (Xo (some q)) :=
        commute_integrate_integrate _ _ _ _ _ _ _ _ (fun x y =>
          (commute_infinite_of_projection_one F G x _ (infinite_of_finitePlace F G q y)).map π)
          _ _
      rintro (_ | p) (_ | q) hab
      · exact (hab rfl).elim
      · exact hinf q
      · exact (hinf p).symm
      · have hpq : p ≠ q := fun h => hab (congrArg some h)
        exact commute_integrate_integrate _ _ _ _ _ _ _ _ (fun x y =>
          (show Commute (ofPlace F G (.inr p) x) (ofPlace F G (.inr q) y) from
            IsotypicTrace.ofPlace_mul_comm F G p x
              (atPlace_ofPlace_of_ne F G (.inr q) (.inr p)
                (fun h => hpq (Sum.inr_injective h)) y)).map π) _ _
    have hperm : ((List.finRange n).map fun k => Xo ((key k).map Subtype.val)).prod =
        (places.toList.map fun p => Xo (some p)).prod * Xo none := by
      let l₁ := (List.finRange n).map fun k => (key k).map Subtype.val
      let l₂ := places.toList.map some ++ [none]
      have hl₁ : l₁.Nodup := (List.nodup_finRange n).map
        ((Option.map_injective Subtype.val_injective).comp key.injective)
      have hl₂ : l₂.Nodup := by
        refine List.Nodup.append (places.nodup_toList.map (Option.some_injective _))
          (List.nodup_singleton _) ?_
        intro a ha hb
        simp only [List.mem_singleton] at hb
        subst hb
        simp at ha
      have hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂ := by
        intro a
        simp only [l₁, l₂, List.mem_map, List.mem_finRange, true_and, List.mem_append,
          Finset.mem_toList, List.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩
          cases h : key k with
          | none => simp
          | some p => simp
        · rintro (⟨p, hp, rfl⟩ | rfl)
          · exact ⟨key.symm (some ⟨p, hp⟩), by simp⟩
          · exact ⟨key.symm none, by simp⟩
      have hp : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup hl₁ hl₂).mpr hmem
      have hpc : (l₁.map Xo).Pairwise Commute :=
        List.pairwise_map.mpr (hl₁.imp fun {a b} hab => hcommXo a b hab)
      have e1 : ((List.finRange n).map fun k => Xo ((key k).map Subtype.val)) = l₁.map Xo :=
        by simp only [l₁, List.map_map, Function.comp_def]
      have e2 : (l₂.map Xo).prod = (places.toList.map fun p => Xo (some p)).prod * Xo none := by
        simp only [l₂, List.map_append, List.map_map, List.prod_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rfl
      rw [e1, (hp.map Xo).prod_eq' hpc, e2]
    have hXinf : Xo none = Analysis.integratedIsometricAction μinf
        (π.comp (ofInfinite F G).toMonoidHom) (fun g x => hπn _ x)
        (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable) finf hfinf :=
      integrate_eq _ _ _ _ _ hfinf
    have hXp (p : Langlands.Global.FinitePlace F) : Xo (some p) = heckeOperator (μp p) π
        (ofPlace F G (.inr p)) hπn (fun x => (hπc x).comp (continuous_ofPlace F G _)) (w p) :=
      integrate_eq _ _ _ _ _ ((w p).integrable (μp p))
    rw [hOp, hsplit, htail, List.map_congr_left (fun k _ => hXo (key k)), hperm, hXinf,
      List.map_congr_left (fun p _ => hXp p), mul_assoc]
    rfl

open scoped Classical in
/-- **A uniform splitting constant with its box identity.** Under the hypotheses of
`exists_tailSplit`, if `μp p (U p) = 1` for all `p ∉ Ebad`, one constant `κ > 0` satisfies the
box identity of `exists_tailSplit` for `Ebad`,
`ν {g | g_∞ ∈ C, g_v ∈ U v for all v} = μinf C · ∏_{p ∈ Ebad} μp p (U p) · κ` for every set
`C`, and the operator identity of `exists_tailSplit` for all finite sets `places ⊇ Ebad`. The
constant is that of `exists_tailSplit` for `Ebad`; the proof compares the box identities for
`places` and for `Ebad` on a compact neighbourhood of `1` in `G(F_∞)`. -/
theorem exists_uniformTailSplit_box
    (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure Adeles) [ν.IsHaarMeasure] (Ebad : Finset (Langlands.Global.FinitePlace F))
    (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ C : Set (InfiniteAdelicGroupPoints F G),
        ν {g | infinite F G g ∈ C ∧ ∀ v, atPlace F G (.inr v) g ∈ U v} =
          μinf C * (∏ p ∈ Ebad, μp p (U p)) * ENNReal.ofReal κ) ∧
      ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ places →
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (π : Adeles →* (E →L[ℂ] E)) (hπn : ∀ a x, ‖π a x‖ = ‖x‖)
        (hπc : ∀ x, Continuous fun a => π a x)
        (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (w : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (fun g => finf (infinite F G g) *
            (∏ p : places, w p.1 (atPlace F G (.inr p.1) g)) *
            Set.indicator {g' : Adeles | ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
              (fun _ => (1 : ℂ)) g) ν),
        Analysis.integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) _
            hf =
          (places.toList.map fun p => heckeOperator (μp p) π (ofPlace F G (.inr p)) hπn
              (fun x => (hπc x).comp (continuous_ofPlace F G _)) (w p)).prod ∘L
            (Analysis.integratedIsometricAction μinf (π.comp (ofInfinite F G).toMonoidHom)
                (fun _ x => hπn _ x)
                (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable)
                finf hfinf ∘L
              ((κ : ℂ) • tailProjection U π places)) := by
  obtain ⟨κ₀, hκ₀, hbox₀, -⟩ := exists_tailSplit.{u, uE} U hUc hint hev μp μinf ν Ebad
  refine ⟨κ₀, hκ₀, hbox₀, fun places hsub => ?_⟩
  obtain ⟨κ, hκ, hbox, hop⟩ := exists_tailSplit U hUc hint hev μp μinf ν places
  obtain ⟨C, hCc, hC1⟩ := exists_compact_mem_nhds (1 : InfiniteAdelicGroupPoints F G)
  have hprod : (∏ p ∈ places, μp p (U p)) = ∏ p ∈ Ebad, μp p (U p) :=
    (Finset.prod_subset hsub fun p _ hp => hμU p hp).symm
  have hpos : ∀ p, μp p (U p) ≠ 0 := fun p =>
    ((U p).isOpen.measure_pos (μp p) ⟨1, (U p).one_mem⟩).ne'
  have hfin : ∀ p, μp p (U p) ≠ ⊤ := fun p => ((hUc p).measure_lt_top).ne
  have hX0 : μinf C * (∏ p ∈ Ebad, μp p (U p)) ≠ 0 :=
    mul_ne_zero (MeasureTheory.Measure.measure_pos_of_mem_nhds μinf hC1).ne'
      (Finset.prod_ne_zero_iff.mpr fun p _ => hpos p)
  have hXt : μinf C * (∏ p ∈ Ebad, μp p (U p)) ≠ ⊤ :=
    ENNReal.mul_ne_top hCc.measure_lt_top.ne (ENNReal.prod_ne_top fun p _ => hfin p)
  have heq : ENNReal.ofReal κ = ENNReal.ofReal κ₀ := by
    have h1 := hbox C
    rw [hbox₀ C, hprod] at h1
    exact ((ENNReal.mul_right_inj hX0 hXt).mp h1).symm
  have hκeq : κ = κ₀ := (ENNReal.ofReal_eq_ofReal_iff hκ.le hκ₀.le).mp heq
  subst hκeq
  exact hop

open scoped Classical in
/-- **A uniform splitting constant.** Under the hypotheses of `exists_tailSplit`, if
`μp p (U p) = 1` for all `p ∉ Ebad`, one constant `κ > 0` satisfies the operator identity of
`exists_tailSplit` for all finite sets `places ⊇ Ebad` (the operator part of
`exists_uniformTailSplit_box`). -/
theorem exists_uniformTailSplit
    (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure]
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure Adeles) [ν.IsHaarMeasure] (Ebad : Finset (Langlands.Global.FinitePlace F))
    (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ places : Finset (Langlands.Global.FinitePlace F), Ebad ⊆ places →
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (π : Adeles →* (E →L[ℂ] E)) (hπn : ∀ a x, ‖π a x‖ = ‖x‖)
        (hπc : ∀ x, Continuous fun a => π a x)
        (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
        (w : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (fun g => finf (infinite F G g) *
            (∏ p : places, w p.1 (atPlace F G (.inr p.1) g)) *
            Set.indicator {g' : Adeles | ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
              (fun _ => (1 : ℂ)) g) ν),
        Analysis.integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) _
            hf =
          (places.toList.map fun p => heckeOperator (μp p) π (ofPlace F G (.inr p)) hπn
              (fun x => (hπc x).comp (continuous_ofPlace F G _)) (w p)).prod ∘L
            (Analysis.integratedIsometricAction μinf (π.comp (ofInfinite F G).toMonoidHom)
                (fun _ x => hπn _ x)
                (fun x => ((hπc x).comp (ofInfinite F G).continuous).aestronglyMeasurable)
                finf hfinf ∘L
              ((κ : ℂ) • tailProjection U π places)) := by
  obtain ⟨κ, hκ, -, hop⟩ := exists_uniformTailSplit_box.{u, uE} U hUc hint hev μp μinf ν Ebad hμU
  exact ⟨κ, hκ, hop⟩

end Adelic

end Langlands.TraceFormula.RestrictedTensor
