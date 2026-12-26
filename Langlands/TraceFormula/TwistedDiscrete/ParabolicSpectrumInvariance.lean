import Langlands.Global.AdelicRelativeSpectralEquivarianceProof
import Langlands.Global.ImaginaryIntertwiningExistenceProof
import Langlands.Global.LocalWavePacketStandardLimitAuxiliary
import Langlands.Global.AdelicRelativeSpectralChartExistenceProof
import Langlands.Global.AdelicRelativeSpectralTransformScaleCharts
import Langlands.Global.AdelicRelativeWavePacketAssociationReduction
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! # Right invariance of the parabolic spectrum -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme ProperLevi

/-- The inducing parabolic `Y` with the chart `x ↦ e(a x)` and the weight
`x ↦ a^{-n} β(a⁻¹ x)` in place of its chart `e` and weight `β`. -/
def rescaledParabolic {F : Type} [Field F] [NumberField F]
    {G N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {D : InductionData F G} (Y : InducingParabolic D N) {a : ℝ} (ha : 0 < a) :
    InducingParabolic D N :=
  { Y with
    e := smulChart Y.e ha.ne'
    β := scaledWeight Y.β a
    hβ := scaledWeight_spec Y.hβ ha }

/-- After rescaling, the chart of an inducing parabolic is adapted to given coordinates `er`
of `(𝔞_M^G)^*` and the coordinates `ambientParameterChart` of `𝔞_G^*`. -/
theorem exists_rescaledParabolic_chart {F : Type} [Field F] [NumberField F]
    {G N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {D : InductionData F G} (Y : InducingParabolic D N) {m : ℕ}
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) Y.p) :
    ∃ (a : ℝ) (ha : 0 < a), IsRelativeParameterChart (rescaledParabolic Y ha).p
      (ambientParameterChart (F := F) (G := G) D.hG) er (rescaledParabolic Y ha).e := by
  let eG := ambientParameterChart (F := F) (G := G) D.hG
  let Θ : ((Fin m → ℝ) × (Fin (Module.finrank ℝ (RealCharacterParameter F G)) → ℝ))
      ≃ₗ[ℝ] (Fin Y.n → ℝ) :=
    (er.prodCongr eG).trans ((relativeAmbientParameterEquiv Y.r D.hG).trans Y.e.symm)
  obtain ⟨a, ha, hamp⟩ := exists_measurePreserving_inv_smul Θ
  refine ⟨a, ha, ?_⟩
  have hfun : (fun x : (Fin m → ℝ) × (Fin (Module.finrank ℝ (RealCharacterParameter F G)) → ℝ)
      => (smulChart Y.e ha.ne').symm ((er x.1 : RealCharacterParameter F Y.P) +
        realCharacterParameterPullback Y.p (eG x.2))) = fun x => a⁻¹ • Θ x := by
    funext x
    simp only [smulChart_symm_apply, Θ, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply, relativeAmbientParameterEquiv_apply]
  show MeasurePreserving
    (fun x : (Fin m → ℝ) × (Fin (Module.finrank ℝ (RealCharacterParameter F G)) → ℝ)
      => (smulChart Y.e ha.ne').symm ((er x.1 : RealCharacterParameter F Y.P) +
        realCharacterParameterPullback Y.p (eG x.2))) volume volume
  rw [hfun]
  exact hamp

/-- An inducing parabolic containing a minimal parabolic, whose chart is adapted to coordinates
`er` and `ambientParameterChart`, carries the data of the relative spectral transform for the
one-element family consisting of itself. -/
theorem nonempty_relativeSpectralData {F : Type} [Field F] [NumberField F]
    {G N P₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom] [IsAffine P₀.X.left]
    {D : InductionData F G} (p₀ : P₀ ⟶ G) [IsClosedImmersion p₀.hom.hom.left]
    (Z : InducingParabolic D N) (hmin : IsMinimalParabolicSubgroup p₀)
    (hK₀ : IsIwasawaCompact p₀ D.K) (hstd : SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range Z.p)
    {m : ℕ} (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) Z.p)
    (hchart : IsRelativeParameterChart Z.p (ambientParameterChart (F := F) (G := G) D.hG) er Z.e) :
    Nonempty (RelativeSpectralData (fun _ : Unit => Z)) := by
  classical
  obtain ⟨κ, hκ, hsplit⟩ :=
    exists_isSplitCentreChart D.hG (ambientParameterChart (F := F) (G := G) D.hG)
  -- an enumeration of the self Weyl set `Ω(P, P)`
  obtain ⟨k, w, c, hw, hinj, hsurj⟩ :=
    exists_weylParameterEnumeration Z.r Z.r.isCompatible.levi Z.hπ Z.hπ
  have hmem : weylParameter Z.l (𝟙 N) Z.π ∈ weylParameterSet Z.p Z.l Z.p Z.l Z.π :=
    ⟨1, 𝟙 N, isWeylConjugation_one, rfl⟩
  have hk : Nonempty (Fin k) := by
    obtain ⟨j, -⟩ := hsurj _ hmem
    exact ⟨j⟩
  -- the Weyl maps on the relative parameters
  have hWE := fun j => exists_relativeWeylParameter_linearEquiv Z.r Z.r Z.hπ (hw j)
  choose WE hWE using hWE
  let τ : Fin k → (Fin m → ℝ) → (Fin m → ℝ) := fun j y => er.symm (WE j (er y))
  have hτ : ∀ j, MeasurePreserving (τ j) volume volume := fun j =>
    measurePreserving_relativeSelfWeyl Z.r Z.hπ (hw j) er (WE j) (hWE j)
  have hcoord : ∀ j y, (er (τ j y) : RealCharacterParameter F Z.P) =
      realWeylParameter Z.l (c j) Z.π (er y) := by
    intro j y
    show ((er (er.symm (WE j (er y))) : RealCharacterParameter F Z.P)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hWE j (er y)
  -- the operators `M(w, λ)` on the imaginary axis
  have hM := fun j => imaginaryIntertwiningExistence F G Z.P N Z.U Z.P N Z.U Z.A Z.A
    Z.p Z.iU Z.l Z.a Z.r Z.hA Z.hT Z.π Z.p Z.iU Z.l Z.a Z.r Z.hA Z.hT Z.π
    D.hG Z.hUR Z.hUR Z.hMul Z.hMul Z.hπ Z.hπ D.K Z.hK Z.hK D.rho D.hsmooth D.hcalc
    D.hmax D.hrho Z.μM Z.μM Z.hμM Z.hμM Z.e Z.e Z.β Z.β Z.hβ Z.hβ (w j) (c j) (hw j)
    (measurePreserving_realWeylParameter Z.r Z.hπ (hw j) Z.e)
  choose Mop hMop using hM
  exact ⟨{ P₀ := P₀
           p₀ := p₀
           minimal := hmin
           iwasawa := hK₀
           standard := fun _ => hstd
           nG := Module.finrank ℝ (RealCharacterParameter F G)
           eG := ambientParameterChart (F := F) (G := G) D.hG
           κ := κ
           hκ := hκ
           m := fun _ => m
           er := fun _ => er
           centre := hsplit
           chart := fun _ => hchart
           T := fun _ _ => Fin k
           w := fun _ _ => w
           cw := fun _ _ => c
           weyl := fun _ _ => hw
           inj := fun _ _ => hinj
           surj := fun _ _ => hsurj
           associated := fun _ _ => hk
           τ := fun _ _ => τ
           coord := fun _ _ => hcoord
           hτ := fun _ _ => hτ
           Mop := fun _ _ => Mop
           hMop := fun _ _ => hMop }⟩

/-- The parabolic spectrum of each member of a family carrying the data of the relative
spectral transform is invariant under right translation on `[G]`. -/
theorem parabolicSpectrum_rightAction_mem_of_relativeSpectralData {F : Type} [fF : Field F]
    [nfF : NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [afG : IsAffineHom G.X.hom] [agG : IsAffine G.X.left] [lfG : LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {I : Type} [fiI : Fintype I]
    {M : I → GroupScheme (Spec (CommRingCat.of F))}
    [maM : ∀ i, IsAffine (M i).X.left] [mlM : ∀ i, LocallyOfFiniteType (M i).X.hom]
    {X : ∀ i, InducingParabolic D (M i)} (S : RelativeSpectralData X) (i : I)
    (g : AdelicGroupPoints F G) {f : Lp ℂ 2 (canonicalMeasure F G)}
    (hf : f ∈ parabolicSpectrum (X i).hK D.rho D.hsmooth D.hcalc (X i).iU (X i).l (X i).r
      (X i).hA (X i).hT) :
    canonicalL2RightAction F G centralSplitTorusCharacter D.hG g f ∈
      parabolicSpectrum (X i).hK D.rho D.hsmooth D.hcalc (X i).iU (X i).l (X i).r
        (X i).hA (X i).hT := by
  obtain ⟨⟨Ebar, hE⟩, ⟨ρ, hρ⟩, hA⟩ := relativeSpectralEquivariance S
  obtain ⟨A, hAeq⟩ := hA Ebar hE ρ hρ
  -- specialize the structure projections with the instances of the input data
  let rg := @RelativeSpectralData.IsTransform.range
  have hr := @rg F fF nfF G afG agG lfG D I fiI M maM mlM X S Ebar hE i
  let tr := @RelativeSpectralData.IsEquivariant.translate
  have ht := @tr F fF nfF G afG agG lfG D I fiI M maM mlM X S Ebar ρ A hAeq g
  rw [← hr] at hf ⊢
  obtain ⟨Φ, rfl⟩ := hf
  exact ⟨A g Φ, ht Φ⟩

/-- The closed span of the wave packets of a standard parabolic is invariant under right
translation on `[G]`. -/
theorem parabolicSpectrum_rightAction_mem {F : Type} [Field F] [NumberField F]
    {G N P₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom] [IsAffine P₀.X.left]
    {D : InductionData F G} (p₀ : P₀ ⟶ G) [IsClosedImmersion p₀.hom.hom.left]
    (Y : InducingParabolic D N) (hmin : IsMinimalParabolicSubgroup p₀)
    (hK₀ : IsIwasawaCompact p₀ D.K) (hstd : SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range Y.p)
    (g : AdelicGroupPoints F G) {f : Lp ℂ 2 (canonicalMeasure F G)}
    (hf : f ∈ parabolicSpectrum Y.hK D.rho D.hsmooth D.hcalc Y.iU Y.l Y.r Y.hA Y.hT) :
    canonicalL2RightAction F G centralSplitTorusCharacter D.hG g f ∈
      parabolicSpectrum Y.hK D.rho D.hsmooth D.hcalc Y.iU Y.l Y.r Y.hA Y.hT := by
  classical
  have : FiniteDimensional ℝ (RealCharacterParameter F Y.P) := Y.e.finiteDimensional
  let er : (Fin (Module.finrank ℝ (relativeParameterSpace (F := F) Y.p)) → ℝ) ≃ₗ[ℝ]
      relativeParameterSpace (F := F) Y.p :=
    (Module.finBasis ℝ (relativeParameterSpace (F := F) Y.p)).equivFun.symm
  obtain ⟨a, ha, hchart⟩ := exists_rescaledParabolic_chart Y er
  obtain ⟨S⟩ := nonempty_relativeSpectralData p₀ (rescaledParabolic Y ha) hmin hK₀ hstd er hchart
  exact parabolicSpectrum_rightAction_mem_of_relativeSpectralData S () g hf

end Langlands.TraceFormula.TwistedDiscrete
