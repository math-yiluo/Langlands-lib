import Langlands.Stabilization.TwistedElliptic.SemisimpleCuspidalKernel
import Langlands.Stabilization.TwistedElliptic.DomainTraceClass
import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalSpectralProof
import Langlands.Stabilization.Geometric.Descent.GlobalLocalization
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Global.AdelicParabolicModulusProof
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Trace class of a semisimple adelic kernel with vanishing radical integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.TorusExistence Global AdelicGroupPoints PositiveRealTorus
open Automorphic.GroupSchemeFunctions Analysis Analysis.OperatorIdeals
open Geometric.Descent.TrivialQuotient

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

section Quotient

variable (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f Measure.haar)

/-- Factor the full convolution through its restriction to the closed
cuspidal space, using the vanishing of all translated radical integrals. -/
private theorem traceClass_quotient_cuspidal (ht : IsAdelicTestFunction F G f)
    (hv : ∀ (P : ProperRationalParabolic G) (x y : AdelicGroupPoints F G),
      ∫ n, f (x * (n : AdelicGroupPoints F G) * y)
        ∂properParabolicHaarMeasure F G parabolicDynamic hG P = 0) :
    IsTraceClass (haarQuotientL2IntegratedAction F G T i hi I e hc Measure.haar f hf) := by
  let S := fullAEL2CuspidalSubmodule F G parabolicDynamic hG T i hi I e hc
  let incl := (fullAEL2CuspidalInclusionLI F G parabolicDynamic hG T i hi I e hc).toContinuousLinearMap
  let P := fullAEL2CuspidalOrthogonalProjection F G parabolicDynamic hG T i hi I e hc
  let R := haarQuotientL2IntegratedAction F G T i hi I e hc Measure.haar f hf
  let Rc := fullAEL2CuspidalIntegratedAction F G parabolicDynamic hG T i hi I e hc Measure.haar f hf
  have hfactor : R = (incl.comp Rc).comp P := by
    refine ContinuousLinearMap.ext fun v => ?_
    let w : S := ⟨R v, TraceFormula.groupSchemeCuspidalImage F G parabolicDynamic hG T i hi I e hc
      f hf hv v⟩
    have hPw : P (R v) = w :=
      fullAEL2CuspidalOrthogonalProjection_inclusion F G parabolicDynamic hG T i hi I e hc w
    have hw : Rc (P v) = w :=
      (fullAEL2CuspidalOrthogonalProjection_integratedAction F G parabolicDynamic hG T i hi I e hc
        Measure.haar f hf v).symm.trans hPw
    change R v = incl (Rc (P v))
    rw [hw]
    rfl
  change IsTraceClass R
  rw [hfactor]
  exact isTraceClass_sandwich Rc incl P
    ((groupSchemeFullAEL2CuspidalSpectral F G parabolicDynamic hG T i hi I e hc).2.1 f hf ht)

/-- Pointwise integral formula on the positive rational quotient, with
absolute convergence for almost every base point. -/
private theorem quotient_cuspidal_formula :
    let Γ := positiveRationalSubgroup F G T i
    let ν := positiveRationalQuotientHaarMeasure F G T i
    let R := haarQuotientL2IntegratedAction F G T i hi I e hc Measure.haar f hf
    ∀ ψ : Lp ℂ 2 ν,
      (∀ᵐ q ∂ν, Integrable (fun g => f g * ψ (LeftCosetSpace.rightTranslate Γ g q)) Measure.haar) ∧
      (R ψ : LeftCosetSpace Γ → ℂ) =ᵐ[ν]
        fun q => ∫ g, f g * ψ (LeftCosetSpace.rightTranslate Γ g q) ∂Measure.haar := by
  intro Γ ν R ψ
  let Q := LeftCosetSpace Γ
  let : BorelSpace Q := positiveRationalQuotient_borelSpace F G T i hi I e hc
  let : IsLocallyFiniteMeasure ν :=
    positiveRationalQuotientHaarMeasure_isLocallyFiniteMeasure F G T i hi I e hc
  let act (q : Q) (g : AdelicGroupPoints F G) := LeftCosetSpace.rightTranslate Γ g q
  have hact : Continuous (Function.uncurry act) := by
    let hq := LeftCosetSpace.isOpenQuotientMap_mk Γ
    rw [(hq.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff]
    exact hq.continuous.comp (continuous_fst.mul continuous_snd)
  have hp := haarQuotientMeasureRightInvariant F G T i hi I e hc
  exact integratedTranslationPointwise Q ν (AdelicGroupPoints F G) Measure.haar act
    hact.measurable hp (haarQuotientL2BoundedRightAction F G T i hi I e hc)
    (norm_haarQuotientL2BoundedRightAction F G T i hi I e hc)
    (haarQuotientL2Orbit_aestronglyMeasurable F G T i hi I e hc Measure.haar)
    (coeFn_quotientL2RightTranslate F G T i ν hp) f hf ψ

end Quotient

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem positiveRational_trivial :
    positiveRationalSubgroup F G (trivialTorus F) (trivialTorusHom G) = rationalSubgroup F G := by
  apply sup_eq_right.mpr
  rintro _ ⟨x, _, rfl⟩
  have h : x = 1 := (subsingleton_points _).elim _ _
  rw [h, map_one]
  exact Subgroup.one_mem _

/-- A semisimple group needs no additional positive centre quotient.
Use trace class on its rational quotient and transfer to the supplied domain. -/
theorem semisimpleCuspidalKernel : SemisimpleCuspidalKernelStatement.{u} := by
  intro F _ _ G _ _ hG m _ D hD f ht hv dm U hU
  let T := trivialTorus F
  let i := trivialTorusHom G
  let e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) PEmpty.{u + 1} := Iso.refl _
  have hi : Function.Injective (characterRestrict i) := fun _ _ _ =>
    hG.subsingleton_rationalCharacters.elim _ _
  have hc : IsCentral i := central
  have : Subsingleton (rationalCharacters T.toGrp) :=
    ⟨fun x y => congrArg Additive.ofMul (hom_ext x.toMul y.toMul)⟩
  have : (characterRestrict i).range.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  let h := hG.isConnectedReductive
  have := normOneHaarRightInvariant F G h.smooth h.connectedSpace
  have := Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (modularCharacter_eq_one_of_isConnectedReductive F G h) m
  have hf : Integrable f Measure.haar := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hΓ := isDiscrete_rationalSubgroup F G
  rw [← positiveRational_trivial] at hΓ hD hU
  let := positiveRationalQuotient_borelSpace F G T i hi PEmpty e hc
  let := positiveRationalSubgroupHaarMeasure_isHaarMeasure F G T i hi PEmpty e hc
  let := positiveRationalSubgroupHaarMeasure_isMulRightInvariant F G T i hi PEmpty e hc
  exact traceClass_domain_of_quotient hΓ hD
    (positiveRationalQuotientHaarMeasure_isCompatible F G T i hi PEmpty e hc) f _
    (traceClass_quotient_cuspidal h T i hi PEmpty e hc f hf ht hv)
    (quotient_cuspidal_formula T i hi PEmpty e hc f hf) U hU

end Langlands.Stabilization.TwistedElliptic
