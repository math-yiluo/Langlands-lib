import Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaStatement
import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.Norm

/-!
# Comparison of the weighted simple trace formula for `GL_{ml}` with the simple trace formula
for `GL_m` over a cyclic extension

For a cyclic extension `L/K` of number fields of degree `l`, a `K`-basis `b` of `L` and the
embedding `GL_m(L) → GL_{ml}(K)` that `b` defines, this statement gives
`tr R_H(f) = l · c · tr (R_G(φ) ∘ M_ω)`: on the left the simple trace formula for
`H = GL_m` over `L`, on the right the simple trace formula for `G = GL_{ml}` over `K` weighted
by a character `ω`. Its hypotheses compare the terms of the two geometric sides, the volume
times the orbital integral, at rational elements that correspond under the embedding, with a
scalar `c`, require the weighted terms of `G` at classes that do not meet `GL_m(L)` to
vanish, and require the averaged function on `H` to vanish on the classes of rational elements
whose image is not regular semisimple.

This is derived from the comparison of the geometric sides of the two simple trace formulas in
Henniart–Herb 1995, 7.7 (printed pp. 167–168), with Lemma 7.4 (printed pp. 165–166), in the
setting without central character of the Library's simple trace formulas. See
`GeneralLinearInductionTraceComparisonStatement.md`.
-/

noncomputable section

universe uK uL

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange

namespace Langlands.TraceFormula

local instance generalLinearInductionComparisonIsAffine (K : Type*) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance generalLinearInductionComparisonSmooth (K : Type*) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
/-- The `GL_m` group scheme over `L`, for the bound variables `L` and `m`. -/
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)

set_option hygiene false in
/-- The `GL_{ml}` group scheme over `K`, for the bound variables `K`, `m` and `l`. -/
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

open Classical in
/-- Comparison of the simple trace formula for `H = GL_m` over `L` with the simple trace
formula for `G = GL_{ml}` over `K` weighted by a character `ω`, for a cyclic extension `L/K`
of number fields with `IsCyclicAlgebra σ l` and a `K`-basis `b` of `L`.

The data on the side of `H` are those of `GeneralLinearSimpleTraceFormulaStatement` for `GL_m`
over `L`: the central split torus `iH`, `f = f₁ * f₂` with `R_cusp(f₁)`, `R_cusp(f₂)`
Hilbert–Schmidt, `f₂` integrating to zero along the two-sided translates of the unipotent
radicals of the proper rational parabolics, and `f` regular elliptic at the finite place `w` of
`L` on its support. The data on the side of `G` are those of
`GeneralLinearSimpleWeightedTraceFormulaStatement` for `GL_{ml}` over `K`: the central split
torus `iG`, the continuous character `ω` of `G(𝔸_K)` trivial on `G(K)` and on the positive
real points, the function `ωQ` it induces on `[G]`, the multiplication operator `M` by `ωQ`,
and `φ = φ₁ * φ₂` with the same conditions, regular elliptic at the finite place `v` of `K`.
Let `f¹` and `φ¹` be the averages of `f` and `φ` over the positive real points of the two tori,
and `ω¹` the restriction of `ω` to `G(𝔸_K)¹`. For rational points `r` of `H(𝔸_L)¹` and `q` of
`G(𝔸_K)¹`, let `r'` and `q'` be the rational matrices they come from.

Suppose that the following conditions hold for a constant `c`.

* For all such `r`, `q` and every `y ∈ GL_{ml}(K)` with `ι_b(r') y = y q'`, where `ι_b` is
  `restrictionEmbedding b m`, and `r` regular elliptic at `w` or `q` regular elliptic at `v`:
  for all measures on the centralizers and their quotients compatible as in the weighted
  simple trace formula, `vol_r · O(f¹, r) = c · vol_q · O_{ω¹}(φ¹, q)` when `ω¹` is trivial on
  the centralizer of `q`, and `vol_r · O(f¹, r) = 0` otherwise. Here `vol_r` and `vol_q` are the
  volumes of the quotients of the centralizers by their rational points.
* For every such `q` regular elliptic at `v` with `q'` conjugate in `GL_{ml}(K)` to no
  `ι_b(r')`, `r' ∈ GL_m(L)`, and `ω¹` trivial on its centralizer, the weighted orbital integral
  of `φ¹` at `q` vanishes for every right-invariant centralizer measure finite on compacts and
  positive on nonempty open sets and every compatible quotient measure.
* For every such `r` with `ι_b(r')` not regular semisimple, `f¹` vanishes on the
  `H(𝔸_L)¹`-conjugacy class of `r`.

Then `f` and `φ` are integrable, the operators `R_H(f)` and `R_G(φ) ∘ M` are trace class, and
`tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`. -/
def GeneralLinearInductionTraceComparisonStatement : Prop :=
  ∀ (K : Type uK) [Field K] [NumberField K] (L : Type uL) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (b : Module.Basis (Fin l) K L) (m : ℕ) (hPDL : ParabolicDynamicStatement.{uL})
    (hPDK : ParabolicDynamicStatement.{uK})
    (hH : IsConnectedReductive Hₘ)
    (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
    (hiH : Function.Injective (characterRestrict iH))
    [(characterRestrict iH).range.FiniteIndex]
    (IH : Type uL) [Fintype IH]
    (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH) (hcH : IsCentral iH)
    [(Measure.haar : Measure (normOneSubgroup L Hₘ)).IsMulRightInvariant]
    (hG : IsConnectedReductive Gₘₗ)
    (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
    (hiG : Function.Injective (characterRestrict iG))
    [(characterRestrict iG).range.FiniteIndex]
    (IG : Type uK) [Fintype IG]
    (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG) (hcG : IsCentral iG)
    [(Measure.haar : Measure (normOneSubgroup K Gₘₗ)).IsMulRightInvariant],
    let μH : Measure (AdelicGroupPoints L Hₘ) := Measure.haar
    let μG : Measure (AdelicGroupPoints K Gₘₗ) := Measure.haar
    ∀ (ω : AdelicGroupPoints K Gₘₗ →* Circle), Continuous ω →
    (∀ g ∈ positiveRationalSubgroup K Gₘₗ TG iG, ω g = 1) →
    ∀ (ωQ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ),
    (∀ g : AdelicGroupPoints K Gₘₗ,
      ωQ (LeftCosetSpace.mk (positiveRationalSubgroup K Gₘₗ TG iG) g) = (ω g : ℂ)) →
    ∀ (M : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG) →L[ℂ]
        Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG)),
    (∀ ψ : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG),
      (M ψ : PositiveRationalQuotient K Gₘₗ TG iG → ℂ)
        =ᵐ[positiveRationalQuotientHaarMeasure K Gₘₗ TG iG] fun x => ωQ x * ψ x) →
    ∀ f₁ f₂ : C_c(AdelicGroupPoints L Hₘ, ℂ),
      (∀ h₁ : Integrable f₁ μH,
        IsHilbertSchmidt
          (fullAEL2CuspidalIntegratedAction L Hₘ hPDL hH TH iH hiH IH eH hcH μH f₁ h₁)) →
      (∀ h₂ : Integrable f₂ μH,
        IsHilbertSchmidt
          (fullAEL2CuspidalIntegratedAction L Hₘ hPDL hH TH iH hiH IH eH hcH μH f₂ h₂)) →
      (∀ (P : ProperRationalParabolic Hₘ) (x y : AdelicGroupPoints L Hₘ),
        ∫ n, f₂ (x * (n : AdelicGroupPoints L Hₘ) * y)
          ∂properParabolicHaarMeasure L Hₘ hPDL hH P = 0) →
    let f : AdelicGroupPoints L Hₘ → ℂ := fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μH
    ∀ w : Langlands.Global.FinitePlace L,
      (∀ g ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection L m w
        (AdelicGL.finite L m (GeneralLinearGroupPoints.adelicHomeomorph L m g)))) →
    ∀ φ₁ φ₂ : C_c(AdelicGroupPoints K Gₘₗ, ℂ),
      (∀ h₁ : Integrable φ₁ μG,
        IsHilbertSchmidt
          (fullAEL2CuspidalIntegratedAction K Gₘₗ hPDK hG TG iG hiG IG eG hcG μG φ₁ h₁)) →
      (∀ h₂ : Integrable φ₂ μG,
        IsHilbertSchmidt
          (fullAEL2CuspidalIntegratedAction K Gₘₗ hPDK hG TG iG hiG IG eG hcG μG φ₂ h₂)) →
      (∀ (P : ProperRationalParabolic Gₘₗ) (x y : AdelicGroupPoints K Gₘₗ),
        ∫ n, φ₂ (x * (n : AdelicGroupPoints K Gₘₗ) * y)
          ∂properParabolicHaarMeasure K Gₘₗ hPDK hG P = 0) →
    let φ : AdelicGroupPoints K Gₘₗ → ℂ := fun g => ∫ a, φ₁ a * φ₂ (a⁻¹ * g) ∂μG
    ∀ v : Langlands.Global.FinitePlace K,
      (∀ g ∈ tsupport φ, IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
        (AdelicGL.finite K (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g)))) →
    let fOne : normOneSubgroup L Hₘ → ℂ := fun x =>
      ∫ a, f (positivePointMap L Hₘ TH iH a * x)
        ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
    let φOne : normOneSubgroup K Gₘₗ → ℂ := fun x =>
      ∫ a, φ (positivePointMap K Gₘₗ TG iG a * x)
        ∂normalizedPositiveHaarMeasure K Gₘₗ TG iG hiG IG eG hcG
    let ωOne : normOneSubgroup K Gₘₗ →* Circle := ω.comp (normOneSubgroup K Gₘₗ).subtype
    ∀ c : ℂ,
      (∀ r ∈ rationalNormOneSubgroup L Hₘ, ∀ q ∈ rationalNormOneSubgroup K Gₘₗ,
        ∀ (r' : GL (Fin m) L) (q' y : GL (Fin (m * l)) K),
        GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
          AdelicGL.rational L m r' →
        GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (q : AdelicGroupPoints K Gₘₗ) =
          AdelicGL.rational K (m * l) q' →
        restrictionEmbedding b m r' * y = y * q' →
        (IsRegularElliptic (FiniteAdelicGL.localProjection L m w
            (AdelicGL.finite L m (AdelicGL.rational L m r'))) ∨
          IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
            (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) q')))) →
        ∀ [MeasurableSpace (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r))]
          [BorelSpace (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r))]
          [MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup L Hₘ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r)))]
          [BorelSpace (LeftQuotient ((rationalNormOneSubgroup L Hₘ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r)))]
          (μr : Measure (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r))
          [μr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μr] [μr.IsOpenPosMeasure]
          (νr : Measure (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r)))
          (νΓr : Measure (LeftQuotient ((rationalNormOneSubgroup L Hₘ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r)))),
          Langlands.QuotientIntegration.IsCompatible
            (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r)
            (Measure.haar : Measure (normOneSubgroup L Hₘ)) μr νr →
          Langlands.QuotientIntegration.IsCompatible
            ((rationalNormOneSubgroup L Hₘ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup L Hₘ)) r))
            μr Measure.count νΓr →
        ∀ [MeasurableSpace (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))]
          [BorelSpace (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))]
          [MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup K Gₘₗ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q)))]
          [BorelSpace (LeftQuotient ((rationalNormOneSubgroup K Gₘₗ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q)))]
          (μq : Measure (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))
          [μq.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μq] [μq.IsOpenPosMeasure]
          (νq : Measure (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q)))
          (νΓq : Measure (LeftQuotient ((rationalNormOneSubgroup K Gₘₗ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q)))),
          Langlands.QuotientIntegration.IsCompatible
            (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q)
            (Measure.haar : Measure (normOneSubgroup K Gₘₗ)) μq νq →
          Langlands.QuotientIntegration.IsCompatible
            ((rationalNormOneSubgroup K Gₘₗ).subgroupOf
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))
            μq Measure.count νΓq →
          ((νΓr Set.univ).toReal : ℂ) * orbitalIntegral r νr fOne =
            c * if hω : ∀ z ∈ twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q,
                ωOne z = 1 then
              ((νΓq Set.univ).toReal : ℂ) * weightedOrbitalIntegral ωOne q hω νq φOne
            else 0) →
      (∀ q ∈ rationalNormOneSubgroup K Gₘₗ, ∀ q' : GL (Fin (m * l)) K,
        GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (q : AdelicGroupPoints K Gₘₗ) =
          AdelicGL.rational K (m * l) q' →
        IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) v
          (AdelicGL.finite K (m * l) (AdelicGL.rational K (m * l) q'))) →
        (∀ (r' : GL (Fin m) L) (y : GL (Fin (m * l)) K),
          restrictionEmbedding b m r' * y ≠ y * q') →
        ∀ (hω : ∀ z ∈ twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q,
            ωOne z = 1)
          [MeasurableSpace (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))]
          [BorelSpace (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))]
          (μq : Measure (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))
          [μq.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μq] [μq.IsOpenPosMeasure]
          (νq : Measure (LeftQuotient
              (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q))),
          Langlands.QuotientIntegration.IsCompatible
            (twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q)
            (Measure.haar : Measure (normOneSubgroup K Gₘₗ)) μq νq →
          weightedOrbitalIntegral ωOne q hω νq φOne = 0) →
      (∀ r ∈ rationalNormOneSubgroup L Hₘ, ∀ r' : GL (Fin m) L,
        GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
          AdelicGL.rational L m r' →
        ¬ IsRegularSemisimple (restrictionEmbedding b m r') →
        ∀ x : normOneSubgroup L Hₘ, fOne (x⁻¹ * r * x) = 0) →
      ∃ (hf : Integrable f μH) (hφ : Integrable φ μG),
        IsTraceClass (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH μH f hf) ∧
        IsTraceClass
          ((haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG μG φ hφ).comp M) ∧
        operatorTrace (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH μH f hf) =
          (l : ℂ) * c *
            operatorTrace ((haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG μG φ hφ).comp M)

end Langlands.TraceFormula
