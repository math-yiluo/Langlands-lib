import Langlands.TraceFormula.CyclicInductionLocalCentralizer
import Langlands.TraceFormula.WeightedOrbitalFullFactor
import Langlands.BaseChange.WeightedOrbitalEquiv
import Langlands.BaseChange.ConjugationBoxOrbitalIntegral

/-!
# Local matching of orbital integrals read in other coordinates

`AreWeightedTransferMatching` (module `Langlands.BaseChange.CyclicInductionAlgebraMatching`) is
stated on `GL_m(E)` and `GL_{md}(F)`. This file reads it through isomorphisms of topological groups
`P : X ≃ₜ* GL_m(E)` and `Q : Y ≃ₜ* GL_{md}(F)`, for instance on the local points of the Weil
restriction and of `GL_{md}`. Suppose `P δX = γ` and `Q δY = ι γ`, with an isomorphism `e` of their
centralizers compatible with `ι`, and assume `ω ∘ Q` is trivial on the centralizer of `δY`.
For every source centralizer Haar measure `mX`, its transport by `e`, and compatible quotient
measures, `orbitalIntegral_comp_eq_of_weightedTransferMatchAt` identifies the orbital integral
of `f ∘ P` at `δX` with `Δ(γ)` times the `ω ∘ Q`-weighted orbital integral of `φ ∘ Q` at `δY`.
Under the same hypotheses, `orbitalIntegral_comp_eq_orbitWeight` writes this weighted integral
as an ordinary orbital integral of the orbit-weighted function.

`centralizerTransport` builds the isomorphism of centralizers in the coordinates from one in
`GL_m(E)` and `GL_{md}(F)`. See `CyclicInductionLocalMatching.md`.
-/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration Langlands.BaseChange

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Transport

variable {X G Y H : Type*} [Group X] [Group G] [Group Y] [Group H]
  [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace H]

/-- An isomorphism of centralizers in `G` and `H`, read in coordinates `P : X ≃ₜ* G` and
`Q : Y ≃ₜ* H`. -/
def centralizerTransport (P : X ≃ₜ* G) (Q : Y ≃ₜ* H) (δX : X) (δY : Y) (γ : G) (γ' : H)
    (hP : P δX = γ) (hQ : Q δY = γ')
    (e0 : twistedCentralizer (MonoidHom.id G) γ ≃ₜ* twistedCentralizer (MonoidHom.id H) γ') :
    twistedCentralizer (MonoidHom.id X) δX ≃ₜ* twistedCentralizer (MonoidHom.id Y) δY := by
  subst hP hQ
  exact (WeightedOrbitalEquiv.centralizerEquiv P δX).trans
    (e0.trans (WeightedOrbitalEquiv.centralizerEquiv Q δY).symm)

theorem centralizerTransport_apply (P : X ≃ₜ* G) (Q : Y ≃ₜ* H) (δX : X) (δY : Y) (γ : G)
    (γ' : H) (hP : P δX = γ) (hQ : Q δY = γ')
    (e0 : twistedCentralizer (MonoidHom.id G) γ ≃ₜ* twistedCentralizer (MonoidHom.id H) γ')
    (c : twistedCentralizer (MonoidHom.id X) δX) (hc : P c ∈ twistedCentralizer (MonoidHom.id G) γ) :
    Q (centralizerTransport P Q δX δY γ γ' hP hQ e0 c : Y) = (e0 ⟨P c, hc⟩ : H) := by
  subst hP hQ
  change Q (Q.symm (e0 ⟨P c, _⟩ : H)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]

end Transport

section Matching

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type*} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] {d m : ℕ}
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  {X Y : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X]
  [BorelSpace X] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [MeasurableSpace Y]
  [BorelSpace Y]

theorem map_symm_map {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B] (P : A ≃ₜ* B)
    (μ : Measure B) : (μ.map P.symm).map P = μ := by
  rw [Measure.map_map (map_continuous P).measurable (map_continuous P.symm).measurable]
  have : (P ∘ P.symm : B → B) = id := by
    funext x
    exact P.apply_symm_apply x
  rw [this, Measure.map_id]

/-- An orbital integral transported along an isomorphism of topological groups. -/
theorem orbitalIntegral_map_quotientEquiv {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (P : A ≃ₜ* B) (δ : A)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id A) δ))) (f : B → ℂ) :
    orbitalIntegral (P δ) (ν.map (WeightedOrbitalEquiv.quotientEquiv P δ)) f =
      orbitalIntegral δ ν (f ∘ P) := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [show ν.map (WeightedOrbitalEquiv.quotientEquiv P δ) =
    ν.map (WeightedOrbitalEquiv.quotientEquiv P δ).toMeasurableEquiv from rfl,
    integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change twistedOrbitFunction (MonoidHom.id B) (P δ) f (Quotient.mk _ (P x)) = _
    simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, Function.comp_apply, map_mul,
      map_inv]

open Classical in
/-- Suppose `P δX = γ` and `Q δY = ι γ`, with an isomorphism `e` of the centralizers satisfying
`Q ∘ e = ι ∘ P`. If `ω ∘ Q` is trivial on the centralizer of `δY`, the orbital integral of
`f ∘ P` at `δX` is `Δ(γ)` times the `ω ∘ Q`-weighted orbital integral of `φ ∘ Q` at `δY`. -/
theorem orbitalIntegral_comp_eq_of_weightedTransferMatchAt
    {ι : GeneralLinear m E →* GeneralLinear (m * d) F} {ω : GeneralLinear (m * d) F →* Circle}
    {Δ : GeneralLinear m E → ℂ} {μG : Measure (GeneralLinear (m * d) F)}
    {μH : Measure (GeneralLinear m E)} {φ : GeneralLinear (m * d) F → ℂ}
    {f : GeneralLinear m E → ℂ} {γ : GeneralLinear m E}
    (hmatch : WeightedTransferMatchAt ι ω Δ μG μH φ f γ)
    (P : X ≃ₜ* GeneralLinear m E) (Q : Y ≃ₜ* GeneralLinear (m * d) F)
    (δX : X) (δY : Y) (hP : P δX = γ) (hQ : Q δY = ι γ)
    (e : twistedCentralizer (MonoidHom.id X) δX ≃ₜ* twistedCentralizer (MonoidHom.id Y) δY)
    (he : ∀ c, Q (e c) = ι (P c))
    [MeasurableSpace (twistedCentralizer (MonoidHom.id X) δX)]
    [BorelSpace (twistedCentralizer (MonoidHom.id X) δX)]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id Y) δY)]
    [BorelSpace (twistedCentralizer (MonoidHom.id Y) δY)]
    (mX : Measure (twistedCentralizer (MonoidHom.id X) δX)) [mX.IsHaarMeasure]
    [mX.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id X) δX)))
    (ν₂ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δY)))
    (h₁ : IsCompatible _ (μH.map P.symm) mX ν₁)
    (h₂ : letI := isMulRightInvariant_map e mX
      IsCompatible _ (μG.map Q.symm) (mX.map e) ν₂)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δY, ω (Q c) = 1) :
    orbitalIntegral δX ν₁ (f ∘ P) =
      Δ γ * weightedOrbitalIntegral (ω.comp (Q : Y →* GeneralLinear (m * d) F)) δY hω ν₂
        (φ ∘ Q) := by
  subst hP
  let := isMulRightInvariant_map e mX
  -- the `H` side in `GL_m(E)`
  let μTH := mX.map (WeightedOrbitalEquiv.centralizerEquiv P δX)
  let : μTH.IsHaarMeasure := (WeightedOrbitalEquiv.centralizerEquiv P δX).isHaarMeasure_map mX
  let : μTH.IsMulRightInvariant :=
    isMulRightInvariant_map (WeightedOrbitalEquiv.centralizerEquiv P δX) mX
  let νH := ν₁.map (WeightedOrbitalEquiv.quotientEquiv P δX)
  have hH : IsCompatible _ μH μTH νH := by
    have := WeightedOrbitalEquiv.isCompatible_map P δX (μH.map P.symm) mX ν₁ h₁
    rwa [map_symm_map P μH] at this
  -- the `G` side in `GL_{md}(F)`
  let : (mX.map e).IsHaarMeasure := e.isHaarMeasure_map mX
  let μC := (mX.map e).map (WeightedOrbitalEquiv.centralizerEquiv Q δY)
  let : μC.IsHaarMeasure :=
    (WeightedOrbitalEquiv.centralizerEquiv Q δY).isHaarMeasure_map (mX.map e)
  let : μC.IsMulRightInvariant :=
    isMulRightInvariant_map (WeightedOrbitalEquiv.centralizerEquiv Q δY) (mX.map e)
  let νG := ν₂.map (WeightedOrbitalEquiv.quotientEquiv Q δY)
  have hG : IsCompatible _ μG μC νG := by
    have := WeightedOrbitalEquiv.isCompatible_map Q δY (μG.map Q.symm) (mX.map e) ν₂ h₂
    rwa [map_symm_map Q μG] at this
  have hmeas : Measure.map (fun t : twistedCentralizer (MonoidHom.id (GeneralLinear m E)) (P δX) =>
      ι (t : GeneralLinear m E)) μTH =
      Measure.map (fun t : glCentralizer (Q δY) => (t : GeneralLinear (m * d) F)) μC := by
    let cP := WeightedOrbitalEquiv.centralizerEquiv P δX
    let cQ := WeightedOrbitalEquiv.centralizerEquiv Q δY
    have hfun : (fun t : twistedCentralizer (MonoidHom.id (GeneralLinear m E)) (P δX) =>
        ι (t : GeneralLinear m E)) =
        fun t => ((cQ (e (cP.symm t)) : glCentralizer (Q δY)) : GeneralLinear (m * d) F) := by
      funext t
      obtain ⟨c, rfl⟩ := cP.surjective t
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact (he c).symm
    rw [hfun]
    change Measure.map _ (Measure.map cP mX) = Measure.map _ (Measure.map cQ (Measure.map e mX))
    rw [Measure.map_map, Measure.map_map, Measure.map_map]
    · congr 1
      funext c
      simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
    all_goals first
      | exact measurable_subtype_coe
      | exact (continuous_subtype_val.comp cQ.continuous).measurable
      | exact cQ.continuous.measurable
      | exact e.continuous.measurable
      | exact cP.continuous.measurable
      | exact (continuous_subtype_val.comp (cQ.continuous.comp
          (e.continuous.comp cP.symm.continuous))).measurable
  have hωG : ∀ c ∈ glCentralizer (Q δY), ω c = 1 := by
    intro c hc
    have hmem : Q.symm c ∈ twistedCentralizer (MonoidHom.id Y) δY := by
      rw [mem_twistedCentralizer, MonoidHom.id_apply]
      apply Q.injective
      have h := (mem_twistedCentralizer (MonoidHom.id _) (Q δY) c).mp hc
      rw [MonoidHom.id_apply] at h
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
      exact h
    have := hω (Q.symm c) hmem
    rwa [ContinuousMulEquiv.apply_symm_apply] at this
  -- apply the matching at `γ`, generalizing `ι γ`
  have key : ∀ (δ' : GeneralLinear (m * d) F) (hδ' : δ' = ι (P δX))
      (μC' : Measure (glCentralizer δ')) [μC'.IsHaarMeasure] [μC'.IsMulRightInvariant]
      (νG' : Measure (LeftQuotient (glCentralizer δ'))),
      IsCompatible (glCentralizer δ') μG μC' νG' →
      Measure.map (fun t : twistedCentralizer (MonoidHom.id (GeneralLinear m E)) (P δX) =>
        ι (t : GeneralLinear m E)) μTH =
        Measure.map (fun t : glCentralizer δ' => (t : GeneralLinear (m * d) F)) μC' →
      Δ (P δX) * (if h : ∀ c ∈ glCentralizer δ', ω c = 1 then
        weightedOrbitalIntegral ω δ' h νG' φ else 0) = orbitalIntegral (P δX) νH f := by
    intro δ' hδ'
    subst hδ'
    intro μC' _ _ νG' hc hm
    exact hmatch μTH μC' νH νG' hH hc hm
  have hk := key (Q δY) hQ μC νG hG hmeas
  rw [dite_eq_left_of_eq_true (eq_true hωG)] at hk
  have hH' : orbitalIntegral (P δX) νH f = orbitalIntegral δX ν₁ (f ∘ P) :=
    orbitalIntegral_map_quotientEquiv P δX ν₁ f
  have hG' := (WeightedOrbitalEquiv.integrable_and_weightedOrbitalIntegral_map Q δY ω hωG ν₂ φ).2
  rw [← hH', ← hk, hG']

omit [IsTopologicalRing F] [IsTopologicalRing E] [BorelSpace (GeneralLinear (m * d) F)]
  [BorelSpace (GeneralLinear m E)] in
/-- The orbital integral of a constant multiple. -/
theorem orbitalIntegral_const_mul {A : Type*} [Group A] (δ : A)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id A) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id A) δ))) (c : ℂ) (g : A → ℂ) :
    orbitalIntegral δ ν (fun x => c * g x) = c * orbitalIntegral δ ν g := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

open Classical in
/-- `orbitalIntegral_comp_eq_of_weightedTransferMatchAt` with the weighted orbital integral written
as an ordinary orbital integral of the orbit-weighted function, multiplied by `Δ(γ)`. -/
theorem orbitalIntegral_comp_eq_orbitWeight
    {ι : GeneralLinear m E →* GeneralLinear (m * d) F} {ω : GeneralLinear (m * d) F →* Circle}
    {Δ : GeneralLinear m E → ℂ} {μG : Measure (GeneralLinear (m * d) F)}
    {μH : Measure (GeneralLinear m E)} {φ : GeneralLinear (m * d) F → ℂ}
    {f : GeneralLinear m E → ℂ} {γ : GeneralLinear m E}
    (hmatch : WeightedTransferMatchAt ι ω Δ μG μH φ f γ)
    (P : X ≃ₜ* GeneralLinear m E) (Q : Y ≃ₜ* GeneralLinear (m * d) F)
    (δX : X) (δY : Y) (hP : P δX = γ) (hQ : Q δY = ι γ)
    (e : twistedCentralizer (MonoidHom.id X) δX ≃ₜ* twistedCentralizer (MonoidHom.id Y) δY)
    (he : ∀ c, Q (e c) = ι (P c))
    [MeasurableSpace (twistedCentralizer (MonoidHom.id X) δX)]
    [BorelSpace (twistedCentralizer (MonoidHom.id X) δX)]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id Y) δY)]
    [BorelSpace (twistedCentralizer (MonoidHom.id Y) δY)]
    (mX : Measure (twistedCentralizer (MonoidHom.id X) δX)) [mX.IsHaarMeasure]
    [mX.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id X) δX)))
    (ν₂ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δY)))
    (h₁ : IsCompatible _ (μH.map P.symm) mX ν₁)
    (h₂ : letI := isMulRightInvariant_map e mX
      IsCompatible _ (μG.map Q.symm) (mX.map e) ν₂)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δY, ω (Q c) = 1) :
    orbitalIntegral δX ν₁ (f ∘ P) =
      orbitalIntegral δY ν₂ (fun y => Δ γ *
        orbitWeight (ω.comp (Q : Y →* GeneralLinear (m * d) F)) δY (φ ∘ Q) y) := by
  rw [orbitalIntegral_comp_eq_of_weightedTransferMatchAt hmatch P Q δX δY hP hQ e he mX ν₁ ν₂ h₁ h₂ hω,
    orbitalIntegral_const_mul, weightedOrbitalIntegral_eq_orbitalIntegral_orbitWeight]

end Matching

end Langlands.TraceFormula
