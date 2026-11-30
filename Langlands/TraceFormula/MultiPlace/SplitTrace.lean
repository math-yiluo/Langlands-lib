import Langlands.TraceFormula.MultiPlace.AdelicSplitting
import Langlands.TraceFormula.MultiPlace.FiniteProductIntegration
import Langlands.TraceFormula.MultiPlace.TraceReplacement

/-! # Trace factorization for the integrated action on a split group -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.MultiPlace

universe uL uA uE

set_option backward.isDefEq.respectTransparency false

/-- Composition of the local trace replacements after splitting the integrated product weight.
The complementary Haar measure is chosen once, so the trace functional works for all local
weights. -/
theorem exists_splitTraceFunctional {n : ℕ} {L : Fin n → Type uL}
    [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]
    [∀ i, T2Space (L i)] [∀ i, LocallyCompactSpace (L i)] [∀ i, SecondCountableTopology (L i)]
    [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)]
    {G : Type uA} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (proj : ∀ i, G →ₜ* L i) (inc : ∀ i, L i →ₜ* G)
    (hproj : ∀ i (x : L i) j, proj j (inc i x) = Pi.mulSingle i x j)
    (haway : ∀ i (x : L i) (z : G), proj i z = 1 → Commute (inc i x) z)
    (μloc : ∀ i, Measure (L i)) [∀ i, (μloc i).IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure]
    (π : G →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : ∀ x, Continuous (fun g => π g x)) (Q : Fin n → E →L[ℂ] E)
    (hQ : ∀ i Y, (∀ g, Commute Y (π (inc i g))) → Commute (Q i) Y) :
    ∃ C : (G → ℂ) → ℂ, ∀ (f : ∀ i, L i → ℂ) (t : Fin n → ℂ) (fw : G → ℂ),
      (∀ i, ReplacesLocalTrace (μloc i) (π.comp (inc i).toMonoidHom)
        (fun g => hn (inc i g)) (fun x => (hc x).comp (inc i).continuous) (Q i) (f i) (t i)) →
      (∀ g i x, fw (g * inc i x) = fw g) →
      let T := integrate ν π hn (fun x => (hc x).aestronglyMeasurable)
        (fun g => (∏ i, f i (proj i g)) * fw g)
      IsTraceClass T → operatorTrace T = (∏ i, t i) * C fw := by
  classical
  have hpair : Pairwise fun i j => ∀ x y, Commute (inc i x) (inc j y) := by
    intro i j hij x y
    apply haway
    rw [hproj, Pi.mulSingle_eq_of_ne hij]
  let D := awayFactors proj
  have hDc : IsClosed (D : Set G) := isClosed_eq (projectFactors proj).continuous continuous_const
  let : LocallyCompactSpace D := hDc.locallyCompactSpace
  let : SecondCountableTopology D := inferInstanceAs (SecondCountableTopology (D : Set G))
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let d := splitFactors proj inc hpair hproj haway
  let μX := Measure.pi μloc
  let A₁ := π.comp (insertFactors inc hpair).toMonoidHom
  let A₂ := π.comp (awayFactors proj).subtype
  have hA₁n (z : ∀ i, L i) (x : E) : ‖A₁ z x‖ = ‖x‖ := hn _ x
  have hA₂n (z : D) (x : E) : ‖A₂ z x‖ = ‖x‖ := hn _ x
  have hA₁c (x : E) : Continuous fun z => A₁ z x := (hc x).comp (insertFactors inc hpair).continuous
  have hA₂c (x : E) : Continuous fun z => A₂ z x := (hc x).comp continuous_subtype_val
  obtain ⟨νD, hνD, hmap⟩ := exists_productHaar d μX ν
  let Y (fw : G → ℂ) := integrate νD A₂ hA₂n (fun x => (hA₂c x).aestronglyMeasurable)
    (fun z : D => fw z)
  let l := List.finRange n
  refine ⟨fun fw => operatorTrace ((l.map Q).prod * Y fw), ?_⟩
  intro f t fw hrep hfw T hTC
  let X (i : Fin n) := integrate (μloc i) (π.comp (inc i).toMonoidHom) (fun g => hn (inc i g))
    (fun x => ((hc x).comp (inc i).continuous).aestronglyMeasurable) (f i)
  have hYcomm (i : Fin n) (x : L i) : Commute (Y fw) (π (inc i x)) :=
    (commute_integrate νD A₂ hA₂n _ (π (inc i x))
      (fun z => (haway i x z ((mem_awayFactors proj z).mp z.2 i)).map π) _).symm
  have hXcomm : Pairwise fun i j => ∀ g, Commute (X i) (π (inc j g)) := by
    intro i j hij g
    exact (commute_integrate (μloc i) (π.comp (inc i).toMonoidHom) _ _ (π (inc j g))
      (fun y => (hpair hij y g).symm.map π) (f i)).symm
  let k : G → ℂ := fun g => (∏ i, f i (proj i g)) * fw g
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
    change π (insertFactors inc hpair z * ((1 : D) : G)) = π (insertFactors inc hpair z)
    simp
  have hright : πd.comp (MonoidHom.inr (∀ i, L i) D) = A₂ := by
    ext z : 1
    change π (insertFactors inc hpair 1 * (z : G)) = π z
    simp
  have hleft' : integrate μX (πd.comp (MonoidHom.inl (∀ i, L i) D))
      (fun z => hn (d (z, 1)))
      (fun x => ((hc x).comp (d.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (fun z => ∏ i, f i (z i)) = (l.map X).prod := by
    refine (integrate_congr_action _ _ _ _ _ hleft hA₁n (fun x => (hA₁c x).aestronglyMeasurable) _).trans ?_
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
      (fun x => ((hc x).comp (d.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun z => fw (z : D)) = Y fw :=
    integrate_congr_action _ _ _ _ _ hright _ _ _
  have hT : T = (l.map X).prod * Y fw := htrans.trans (hp.trans (congrArg₂ (· * ·) hleft' hright'))
  rw [hT] at hTC ⊢
  have hresult := trace_prod_of_replacement (fun i => π.comp (inc i).toMonoidHom) X Q t
    (fun _ _ hij x y => (hpair hij x y).map π) hXcomm hQ hrep l (List.nodup_finRange n)
    (Y fw) (fun i _ => hYcomm i) hTC
  simpa only [l, ← List.prod_toFinset t (List.nodup_finRange n), List.toFinset_finRange] using hresult

end Langlands.TraceFormula.MultiPlace
