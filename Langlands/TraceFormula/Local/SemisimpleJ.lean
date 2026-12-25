import Langlands.TraceFormula.Local.SemisimpleJStatement
import Langlands.TraceFormula.Local.FullLevi
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.OrbitIntegrable
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex

/-! # Convergence and relative rank zero for the local geometric weight: proof

Proof of `SemisimpleJStatement`. The hull volume is locally constant on `G(F)`,
because right translation by the common compact open subgroup preserves every
height. The density is then continuous, and its nonzero set lies over the
compact support of the test function under the proper orbit map of
`semisimpleOrbitProper`, so `orbitIntegrable` applies. In relative rank zero the
hull is the whole space and has volume one, which reduces the formula to the
unweighted orbital integral; the two changes of quotient follow by pushforward
and by `centralizerIndex`. The corollary `fullSemisimpleJ_eq_orbital` specializes
the rank-zero formula to the whole group as its own Levi.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

section Orbit

variable {A : Type u} [Group A] {X : Type v} (B : TwistedSpace A X) (p : X)
  {H : Subgroup A} (h : H ≤ B.centralizer p) (ω : A →* ℂˣ) (f : X → ℂ)

private theorem weightedOrbit_mk_of_le (hH : H ≤ ω.ker) (x : A) :
    weightedOrbit B p h ω f (Quotient.mk _ x) = (ω x : ℂ) * f (B.conj x p) := by
  rw [weightedOrbit, dite_eq_left hH]
  rfl

private theorem weightedOrbit_apply_of_not_le (hH : ¬ H ≤ ω.ker) (q : LeftQuotient H) :
    weightedOrbit B p h ω f q = 0 := by
  rw [weightedOrbit, dite_eq_right hH]
  rfl

private theorem cosetOrbit_mem_tsupport [TopologicalSpace X] (q : LeftQuotient H)
    (hq : weightedOrbit B p h ω f q ≠ 0) : cosetOrbit B p h q ∈ tsupport f := by
  by_cases hH : H ≤ ω.ker
  · induction q using Quotient.inductionOn with
    | h x =>
      rw [weightedOrbit_mk_of_le B p h ω f hH] at hq
      exact subset_tsupport _ (right_ne_zero_of_mul hq)
  · exact (hq (weightedOrbit_apply_of_not_le B p h ω f hH q)).elim

private theorem continuous_conj [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace X]
    (hB : B.IsTopological) : Continuous (fun x => B.conj x p) :=
  hB.continuous_right.comp
    ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)

end Orbit

section Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- For the trivial character, the orbital integral over `H \ G(F)` is the twisted
orbital integral for any endomorphism agreeing with the rational twist, taken
against the pushforward of the quotient measure to the twisted centralizer. -/
theorem orbital_one_eq_twistedOrbitalIntegral (θ : G ≅ G) (δ : rationalPoints G)
    (α : rationalPoints G →* rationalPoints G) (hα : ∀ g, α g = rationalPoints.mapEquiv θ g)
    {H : Subgroup (rationalPoints G)} (h : H ≤ (rationalTwist θ).centralizer δ)
    (hαH : H ≤ twistedCentralizer α δ) {dg : Measure (rationalPoints G)}
    (m : OrbitMeasure dg H) (f : SchwartzBruhat (rationalPoints G)) :
    orbital (rationalTwist θ) δ h m 1 f =
      twistedOrbitalIntegral α δ (m.ν.map (leftQuotientProjection hαH)) f := by
  have hconj : Continuous (fun x => (rationalTwist θ).conj x δ) :=
    continuous_conj (rationalTwist θ) δ (rationalTwist_isTopological θ)
  have he (x : rationalPoints G) : x⁻¹ * δ * α x = (rationalTwist θ).conj x δ := by
    rw [hα]
    rfl
  have hcont : Continuous (twistedOrbitFunction α δ (f : rationalPoints G → ℂ)) := by
    apply (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
    change Continuous (fun x => f (x⁻¹ * δ * α x))
    simp only [he]
    exact f.continuous.comp hconj
  have hker : H ≤ (1 : rationalPoints G →* ℂˣ).ker := by
    rw [MonoidHom.ker_one]
    exact le_top
  unfold twistedOrbitalIntegral orbital
  rw [integral_map (continuous_leftQuotientProjection hαH).measurable.aemeasurable
    hcont.aestronglyMeasurable]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbit_mk_of_le _ _ h 1 _ hker x, MonoidHom.one_apply, Units.val_one, one_mul,
      ← he]
    rfl

end Twisted

namespace ParabolicHeights

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {θ : G ≅ G} {τ : M ≅ M} {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (D : ParabolicHeights θ τ I V)

omit [LocallyOfFiniteType G.X.hom] [MeasurableSpace V] [BorelSpace V] in
/-- Right translation by the common compact open subgroup fixes every height. -/
theorem height_mul_of_mem (i : I) (g k : rationalPoints G)
    (hk : k ∈ (D.parabolic D.base).chart.K) : D.height i (g * k) = D.height i g := by
  obtain ⟨a, n, c, rfl⟩ := D.factor i g
  have hk' : k ∈ (D.parabolic i).chart.K := by rw [D.sameCompact i]; exact hk
  have e : (D.parabolic i).chart.i a * n.val * c.val * k =
      (D.parabolic i).chart.i a * n.val * (c * ⟨k, hk'⟩ : (D.parabolic i).chart.K).val :=
    mul_assoc _ _ _
  rw [e, D.height_eq, D.height_eq]

/-- The hull volume is a locally constant function on the ambient rational points. -/
theorem isLocallyConstant_arthurWeight (dV : Measure V) [dV.IsAddHaarMeasure] :
    IsLocallyConstant (fun g : rationalPoints G => arthurWeight dV (fun i => -D.height i g)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hmem : (fun y : rationalPoints G => g⁻¹ * y) ⁻¹'
      ((D.parabolic D.base).chart.K : Set (rationalPoints G)) ∈ nhds g := by
    refine (continuous_const_mul g⁻¹).continuousAt.preimage_mem_nhds
      (D.openCompact.mem_nhds ?_)
    change g⁻¹ * g ∈ (D.parabolic D.base).chart.K
    rw [inv_mul_cancel]
    exact one_mem _
  filter_upwards [hmem] with y hy
  have hh (i : I) : D.height i y = D.height i g := by
    simpa only [mul_inv_cancel_left] using D.height_mul_of_mem i g (g⁻¹ * y) hy
  simp only [hh]

variable (dV : Measure V) [dV.IsAddHaarMeasure]
  {p : rationalPoints M} (S : SemisimpleModel θ (D.point p)) (hs : D.Equisingular S)
  {dg : Measure (rationalPoints G)} (m : OrbitMeasure dg (neutralPoints S.i))
  (ω : rationalPoints G →* ℂˣ)

/-- The density is integrable for every Schwartz–Bruhat function. -/
theorem integrable_density [CharZero F] [IsAffineHom G.X.hom]
    (hω : Continuous (fun g => (ω g : ℂ))) (f : SchwartzBruhat (rationalPoints G)) :
    Integrable (D.density dV S hs ω f) m.ν := by
  have h := (schemeCentralizer G θ (D.point p) S.Z S.i S.represents).2.1
  have hπ := semisimpleOrbitProper G (D.parabolic D.base).reductive θ
    (D.parabolic D.base).finiteOrder (D.point p) S h
  refine orbitIntegrable _ dg m _ hπ _ ?_
    ⟨tsupport (f : rationalPoints G → ℂ), f.hasCompactSupport, ?_⟩
  · have hw := (D.isLocallyConstant_arthurWeight dV).continuous
    have hc : Continuous (fun x : rationalPoints G =>
        weightedOrbit (rationalTwist θ) (D.point p) h ω f (Quotient.mk _ x)) := by
      by_cases hH : neutralPoints S.i ≤ ω.ker
      · simp only [weightedOrbit_mk_of_le _ _ h ω _ hH]
        exact hω.mul (f.continuous.comp (hπ.continuous.comp continuous_quotient_mk'))
      · simp only [weightedOrbit_apply_of_not_le _ _ h ω _ hH]
        exact continuous_const
    exact hc.mul (Complex.continuous_ofReal.comp hw)
  · intro q hq
    exact cosetOrbit_mem_tsupport _ _ h ω _ q (left_ne_zero_of_mul hq)

/-- The weighted integral is a complex linear form in the test function. -/
theorem exists_linearMap_semisimpleJ [CharZero F] [IsAffineHom G.X.hom]
    (hω : Continuous (fun g => (ω g : ℂ))) :
    ∃ L : SchwartzBruhat (rationalPoints G) →ₗ[ℂ] ℂ, ∀ f, L f = D.semisimpleJ dV S hs m ω f := by
  let R : SchwartzBruhat (rationalPoints G) →ₗ[ℂ] (LeftQuotient (neutralPoints S.i) → ℂ) :=
    (LinearMap.mulRight ℂ (fun q => (D.orbitWeight dV S hs q : ℂ))).comp
      (weightedRestriction (rationalTwist θ) (D.point p)
        (schemeCentralizer G θ (D.point p) S.Z S.i S.represents).2.1 ω)
  have hR : ∀ f, Integrable (R f) m.ν := fun f => D.integrable_density dV S hs m ω hω f
  exact ⟨sqrtDiscriminant θ (D.point p) • integrateForms m.ν R hR, fun f => rfl⟩

/-- The weighted integral vanishes if the character is nontrivial on the neutral points. -/
theorem semisimpleJ_eq_zero [IsAffineHom G.X.hom] (hH : ¬ neutralPoints S.i ≤ ω.ker)
    (f : SchwartzBruhat (rationalPoints G)) : D.semisimpleJ dV S hs m ω f = 0 := by
  have hd : D.density dV S hs ω f = 0 := by
    funext q
    rw [density, weightedOrbit_apply_of_not_le _ _ _ ω _ hH q, zero_mul]
    rfl
  rw [semisimpleJ, hd]
  simp

omit [LocallyOfFiniteType G.X.hom] in
/-- In relative rank zero with mass one, the hull volume is one. -/
theorem orbitWeight_eq_one [Subsingleton V] (hV : dV Set.univ = 1)
    (q : LeftQuotient (neutralPoints S.i)) : D.orbitWeight dV S hs q = 1 := by
  induction q using Quotient.inductionOn with
  | h g =>
    change arthurWeight dV (fun i => -D.height i g) = 1
    have hu : convexHull ℝ (Set.range (fun i => -D.height i g)) = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        rw [Subsingleton.elim x (-D.height D.base g)]
        exact subset_convexHull ℝ _ (Set.mem_range_self D.base)
    rw [arthurWeight, hu, measureReal_def, hV, ENNReal.toReal_one]

/-- In relative rank zero with mass one, the weighted integral is the
discriminant times the orbital integral on the neutral quotient. -/
theorem semisimpleJ_eq_orbital [IsAffineHom G.X.hom] [Subsingleton V] (hV : dV Set.univ = 1)
    (f : SchwartzBruhat (rationalPoints G)) :
    D.semisimpleJ dV S hs m ω f = sqrtDiscriminant θ (D.point p) *
      orbital (rationalTwist θ) (D.point p)
        (schemeCentralizer G θ (D.point p) S.Z S.i S.represents).2.1 m ω f := by
  have hd : D.density dV S hs ω f = weightedOrbit (rationalTwist θ) (D.point p)
      (schemeCentralizer G θ (D.point p) S.Z S.i S.represents).2.1 ω f := by
    funext q
    rw [density, D.orbitWeight_eq_one dV S hs hV q, Complex.ofReal_one, mul_one]
  rw [semisimpleJ, hd, orbital]

/-- In relative rank zero with mass one and a commuting full centralizer, dividing
by the component index gives the orbital integral on the full quotient. -/
theorem componentIndex_inv_mul_semisimpleJ [IsAffineHom G.X.hom] [Subsingleton V]
    (hV : dV Set.univ = 1) [dg.IsHaarMeasure] (hω : Continuous (fun g => (ω g : ℂ)))
    (hcomm : ∀ z ∈ (rationalTwist θ).centralizer (D.point p), ∀ a ∈ neutralPoints S.i,
      Commute z a)
    (n : OrbitMeasure dg ((rationalTwist θ).centralizer (D.point p)))
    (hc : Nonempty (Components (schemeCentralizer G θ (D.point p) S.Z S.i S.represents).2.1 m n))
    (f : SchwartzBruhat (rationalPoints G)) :
    (componentIndex (neutralPoints S.i) ((rationalTwist θ).centralizer (D.point p)) : ℂ)⁻¹ *
        D.semisimpleJ dV S hs m ω f =
      sqrtDiscriminant θ (D.point p) * orbital (rationalTwist θ) (D.point p) le_rfl n ω f := by
  have key := ((centralizerIndex (rationalTwist θ) (rationalTwist_isTopological θ) (D.point p)
    _ (schemeCentralizer G θ (D.point p) S.Z S.i S.represents).2.1 hcomm dg m n hc).2
    ω hω f f.continuous).2
  rw [D.semisimpleJ_eq_orbital dV S hs m ω hV f, ← key]
  ring

end ParabolicHeights

open ParabolicHeights in
/-- Convergence, linearity, character vanishing and the rank-zero comparisons
of the semisimple equisingular weighted orbital integral. -/
theorem semisimpleJ : SemisimpleJStatement.{u,v,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ θ τ I _ V _ _ _ _ _ D dV _ p S hs dg _ m ω hω
    B ambientPoint H Z h J
  refine ⟨fun f => D.integrable_density dV S hs m ω hω f,
    D.exists_linearMap_semisimpleJ dV S hs m ω hω,
    fun hH f => D.semisimpleJ_eq_zero dV S hs m ω hH f, fun _ hV => ?_⟩
  refine ⟨fun f => D.semisimpleJ_eq_orbital dV S hs m ω hV f, ?_,
    fun hcomm n hc f => D.componentIndex_inv_mul_semisimpleJ dV S hs m ω hV hω hcomm n hc f⟩
  rintro rfl α hα hαH f
  exact (D.semisimpleJ_eq_orbital dV S hs m 1 hV f).trans
    (congrArg (sqrtDiscriminant θ (D.point p) * ·)
      (orbital_one_eq_twistedOrbitalIntegral θ (D.point p) α hα h hαH m f))

/-- The rank-zero comparison for the whole group as its own Levi: the weighted
integral `fullSemisimpleJ` is the square root of the discriminant times the
orbital integral on the neutral quotient. -/
theorem fullSemisimpleJ_eq_orbital {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (θ : G ≅ G) (hθ : FiniteGeometricOuterOrder θ)
    (K : Subgroup (rationalPoints G)) (hc : IsCompact (K : Set (rationalPoints G)))
    (ho : IsOpen (K : Set (rationalPoints G))) {p : rationalPoints G} (S : SemisimpleModel θ p)
    {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg (neutralPoints S.i)) (ω : rationalPoints G →* ℂˣ)
    (hω : Continuous (fun g => (ω g : ℂ))) (f : SchwartzBruhat (rationalPoints G)) :
    fullSemisimpleJ hG θ hθ K hc ho S m ω f = sqrtDiscriminant θ p *
      orbital (rationalTwist θ) p (schemeCentralizer G θ p S.Z S.i S.represents).2.1 m ω f := by
  let D := fullParabolicHeights hG θ hθ K hc ho
  have hV : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [volume_pi]
    exact Measure.pi_empty_univ _
  have hs : D.Equisingular (p := p) S := by
    refine ⟨identityComponentι S.Z ≫ S.i, ?_⟩
    change (identityComponentι S.Z ≫ S.i) ≫ 𝟙 G ≫ 𝟙 G = _
    simp only [Category.comp_id]
  exact ((semisimpleJ.{u,0,0} D volume (show SemisimpleModel θ (D.point p) from S) hs m ω
    hω).2.2.2 inferInstance hV).1 f

end Langlands.TraceFormula.Local
