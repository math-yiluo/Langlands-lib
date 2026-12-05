import Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaStatement
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.Global.AdelicGaloisTwistMap
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicGroupPointTopology
import Langlands.Global.FiniteAdelicGL.LocalFactor
import Langlands.Global.HeckeCharacterNormKernel
import Langlands.Automorphic.DeterminantMultiplier
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.BaseChange.CyclicInductionAlgebraMatching
import Langlands.JacquetLanglands.RegularElliptic

/-!
# Global matching of orbital integrals from local matching, for cyclic automorphic induction
from `GL_m` over `L` to `GL_{ml}` over `K`

Let `L/K` be a cyclic extension of number fields of degree `l`, `b` a `K`-basis of `L`,
`H = GL_m` over `L` and `G = GL_{ml}` over `K`, embedded by `b`. Let `κ` be a Hecke character of
`K` whose kernel is the norm group of `L`, and `ω = κ ∘ det` on `G(𝔸_K)`. Let `S` be a finite
set of places of `K` containing the infinite places, and let `φ` on `G(𝔸_K)` and `f` on
`H(𝔸_L)` be restricted tensor products of continuous compactly supported local functions
`φ_i` on `GL_{ml}(K_i)` and `f_i` on `GL_m(E_i)`, `E_i = K_i ⊗_K L`, at the places `i ∈ S` and
of the characteristic functions of the integral subgroups outside `S`. Suppose given local
functions `Δ_i` on `GL_m(E_i)` whose product over all places is `1` at the rational elements
with regular semisimple image in `G` and which are invariant under squares of central scalars
at the infinite places; suppose that `φ_i` and `f_i` have matching orbital integrals for `Δ_i`
and the local components `ω_i` of `ω` (`AreWeightedTransferMatching`) at every `i ∈ S`, that
the two characteristic functions match for the Haar measures giving them volume one at every
finite `v ∉ S` (the fundamental lemma for the unit elements), and that at one finite place
`v₀ ∈ S` the functions `φ_{v₀}` and `f_{v₀}` vanish off the elements with regular semisimple
image in `G(K_{v₀})`. Then there is a real constant `c > 0`, chosen before the local
functions, such that the two global hypotheses of `GeneralLinearInductionTraceComparisonFromOrbitalMatchingStatement`
hold for `φ` and `f` with this `c`.

This is the local-to-global step of Henniart–Herb 1995, 7.7 (printed pp. 167–169), with the
product formula of Lemma 7.4 (printed pp. 165–166) and the class field theory argument of the
proof of 7.3 (printed p. 165). See `GeneralLinearInductionGlobalMatchingStatement.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.BaseChange

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

local instance generalLinearInductionMatchingIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance generalLinearInductionMatchingSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

/-- The Borel σ-algebra on `GL_n(K_i)`. -/
local instance generalLinearInductionMatchingPlaceMeasurable (K : Type u) [Field K]
    [NumberField K] (n : ℕ) (i : Place K) :
    MeasurableSpace (GeneralLinear n (placeCompletion K i)) :=
  borel _

local instance generalLinearInductionMatchingPlaceBorel (K : Type u) [Field K]
    [NumberField K] (n : ℕ) (i : Place K) :
    BorelSpace (GeneralLinear n (placeCompletion K i)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(E_i)`, `E_i = K_i ⊗_K L`. -/
local instance generalLinearInductionMatchingLocalMeasurable (K : Type u) [Field K]
    [NumberField K] (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] (n : ℕ)
    (i : Place K) :
    MeasurableSpace (GeneralLinear n (LocalBaseChangeAlgebra K L i)) :=
  borel _

local instance generalLinearInductionMatchingLocalBorel (K : Type u) [Field K]
    [NumberField K] (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] (n : ℕ)
    (i : Place K) :
    BorelSpace (GeneralLinear n (LocalBaseChangeAlgebra K L i)) :=
  ⟨rfl⟩

set_option hygiene false in
/-- The `GL_m` group scheme over `K`, for the bound variables `K` and `m`. -/
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)

set_option hygiene false in
/-- The Weil restriction `Res_{L/K} GL_m`, for the bound variables `K`, `L` and `m`. -/
local notation "Wₘ" => weilGroup K L GLₘ

set_option hygiene false in
/-- The `GL_m` group scheme over `L`, for the bound variables `L` and `m`. -/
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)

set_option hygiene false in
/-- The `GL_{ml}` group scheme over `K`, for the bound variables `K`, `m` and `l`. -/
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

open Classical in
/-- Global matching of orbital integrals for cyclic automorphic induction from `GL_m` over `L`
to `GL_{ml}` over `K`, from local matching at a finite set of places and the fundamental lemma
for the unit elements elsewhere.

Let `L/K` be a cyclic extension of number fields with `IsCyclicAlgebra σ l`, `b` a `K`-basis of
`L` and `m ≥ 0`; let `H = GL_m` over `L` and `G = GL_{ml}` over `K`, with central split tori
`iH`, `iG` as in `GeneralLinearInductionTraceComparisonFromOrbitalMatchingStatement`, and assume that the Haar
measures of `H(𝔸_L)¹` and `G(𝔸_K)¹` are right invariant. Let `κ` be a Hecke character of `K`
with `κ.HasNormKernel L` and `ω` a homomorphism `G(𝔸_K) → S¹` equal to `κ ∘ det`. At a place
`i` of `K`, with `E_i = K_i ⊗_K L`, let `ι_i : GL_m(E_i) → GL_{ml}(K_i)` be the embedding defined
by the basis `1 ⊗ b_j` of `E_i` over `K_i`, `ω_i` the restriction of `ω` to `GL_{ml}(K_i)` (by
the inclusion of a local factor in the adelic group), and `r ↦ r_i` the map
`GL_m(L) → GL_m(E_i)`. Let `S` be a finite set of places of `K` containing the infinite places,
`μG i` and `μH i` measures on `GL_{ml}(K_i)` and `GL_m(E_i)` that are Haar measures for `i ∈ S`,
and `Δ_i` complex functions on `GL_m(E_i)` such that:
* for every `r ∈ GL_m(L)` with `ι_b(r)` regular semisimple, `Δ_i(r_i) = 1` for almost all `i`
  and `∏_i Δ_i(r_i) = 1`;
* at every infinite place `i`, `Δ_i(z² γ) = Δ_i(γ)` for all `z ∈ K_i^×` and `γ ∈ GL_m(E_i)`;
* at every finite place `v ∉ S`, the characteristic functions of `GL_{ml}(O_v)` and
  `GL_m(O_{E_v})` have matching orbital integrals for `ι_v`, `ω_v` and `Δ_v`
  (`AreWeightedTransferMatching`) for every pair of Haar measures giving these two subgroups
  volume one.

Then there is a real `c > 0` such that for all local functions `φ_i` on `GL_{ml}(K_i)` and `f_i`
on `GL_m(E_i)` that are continuous with compact support and match for `ι_i`, `ω_i`, `Δ_i`,
`μG i` and `μH i` at every `i ∈ S`, and vanish, at some finite place `v₀ ∈ S`, off the regular
semisimple elements of `GL_{ml}(K_{v₀})` and off the elements of `GL_m(E_{v₀})` with regular
semisimple image under `ι_{v₀}`, for all `φ` on `G(𝔸_K)` and `f` on `H(𝔸_L)` that are the
restricted tensor products of these functions at the places of `S` and of the characteristic
functions of the integral subgroups outside `S` (for `f`, read on `Res_{L/K} GL_m (𝔸_K)`), with
averages `φ¹` and `f¹` over the positive real points of the two tori, and for every finite
place `w` of `L` and `v` of `K`, the two hypotheses of
`GeneralLinearInductionTraceComparisonFromOrbitalMatchingStatement` on the orbital integrals hold, verbatim, with
the constant `c`:
* for all rational points `r` of `H(𝔸_L)¹` and `q` of `G(𝔸_K)¹` coming from `r' ∈ GL_m(L)` and
  `q' ∈ GL_{ml}(K)`, and every `y ∈ GL_{ml}(K)` with `ι_b(r') y = y q'`, where `r'` is regular
  elliptic at `w` or `q'` is regular elliptic at `v`, and for all measures on the centralizers
  and their quotients compatible as in the weighted simple trace formula,
  `vol_r · O(f¹, r) = c · vol_q · O_{ω¹}(φ¹, q)` when `ω¹` is trivial on the centralizer of `q`,
  and `vol_r · O(f¹, r) = 0` otherwise;
* for every such `q` regular elliptic at `v` with `q'` conjugate in `GL_{ml}(K)` to no `ι_b(r')`
  and `ω¹` trivial on its centralizer, the weighted orbital integral of `φ¹` at `q` vanishes. -/
def GeneralLinearInductionGlobalMatchingStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (b : Module.Basis (Fin l) K L) (m : ℕ)
    (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
    (hiH : Function.Injective (characterRestrict iH))
    [(characterRestrict iH).range.FiniteIndex]
    (IH : Type u) [Fintype IH]
    (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH) (hcH : IsCentral iH)
    [(Measure.haar : Measure (normOneSubgroup L Hₘ)).IsMulRightInvariant]
    (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
    (hiG : Function.Injective (characterRestrict iG))
    [(characterRestrict iG).range.FiniteIndex]
    (IG : Type u) [Fintype IG]
    (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG) (hcG : IsCentral iG)
    [(Measure.haar : Measure (normOneSubgroup K Gₘₗ)).IsMulRightInvariant]
    (κ : HeckeCharacter K), κ.HasNormKernel L →
    ∀ ω : AdelicGroupPoints K Gₘₗ →* Circle,
    (∀ g : AdelicGroupPoints K Gₘₗ, (ω g : ℂ) =
      (κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) :
        ℂ)) →
    let emb : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) →*
        GeneralLinear (m * l) (placeCompletion K i) := fun i =>
      algebraRestrictionEmbedding
        (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
          b.baseChange (placeCompletion K i)) m
    let ωloc : (i : Place K) → GeneralLinear (m * l) (placeCompletion K i) →* Circle := fun i =>
      ω.comp ((AdelicGroupPoints.ofPlace K Gₘₗ i).comp
        (localGLEquiv K (m * l) i).symm.toMonoidHom)
    let rat : (i : Place K) → GL (Fin m) L →* GeneralLinear m (LocalBaseChangeAlgebra K L i) :=
      fun i => Units.map (show Matrix (Fin m) (Fin m) L →+*
          Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) from
        (Algebra.TensorProduct.includeRight :
          L →ₐ[K] placeCompletion K i ⊗[K] L).toRingHom.mapMatrix).toMonoidHom
    ∀ (S : Finset (Place K)), (∀ w : Langlands.Global.InfinitePlace K, (Sum.inl w : Place K) ∈ S) →
    ∀ (μG : (i : Place K) → Measure (GeneralLinear (m * l) (placeCompletion K i)))
      (μH : (i : Place K) → Measure (GeneralLinear m (LocalBaseChangeAlgebra K L i))),
      (∀ i ∈ S, (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure) →
    ∀ Δ : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ,
      (∀ r' : GL (Fin m) L, IsRegularSemisimple (restrictionEmbedding b m r') →
        (Function.mulSupport fun i => Δ i (rat i r')).Finite ∧
          ∏ᶠ i, Δ i (rat i r') = 1) →
      (∀ (w : Langlands.Global.InfinitePlace K) (z : (placeCompletion K (.inl w))ˣ)
          (x : GeneralLinear m (LocalBaseChangeAlgebra K L (.inl w))),
        Δ (.inl w) (GeneralLinear.scalar (Units.map (algebraMap (placeCompletion K (.inl w))
            (LocalBaseChangeAlgebra K L (.inl w))).toMonoidHom (z * z)) * x) =
          Δ (.inl w) x) →
      (∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S →
        ∀ (μGv : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v))))
          (μHv : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))),
          μGv.IsHaarMeasure → μHv.IsHaarMeasure →
          μGv (Langlands.GeneralLinearGroup.integralSubgroup (Fin (m * l))
            (show Subring (placeCompletion K (.inr v)) from
              (v.adicCompletionIntegers K).toSubring)) = 1 →
          μHv (Langlands.GeneralLinearGroup.integralSubgroup (Fin m)
            (localIntegers K L v)) = 1 →
          AreWeightedTransferMatching (emb (.inr v)) (ωloc (.inr v)) (Δ (.inr v)) μGv μHv
            ((Langlands.GeneralLinearGroup.integralSubgroup (Fin (m * l))
              (show Subring (placeCompletion K (.inr v)) from
                (v.adicCompletionIntegers K).toSubring) :
              Set (GeneralLinear (m * l) (placeCompletion K (.inr v)))).indicator 1)
            ((Langlands.GeneralLinearGroup.integralSubgroup (Fin m) (localIntegers K L v) :
              Set (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))).indicator 1)) →
    let ΦH : AdelicGroupPoints K Wₘ → AdelicGroupPoints L Hₘ := fun g =>
      AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₘ) Hₘ
        (GroupScheme.GeneralLinear.baseChangeIso (Fin m) (Spec.algebraMap K L)).hom
        (AdelicGaloisUnit.weilAdelicEquiv K L GLₘ g)
    let ωOne : normOneSubgroup K Gₘₗ →* Circle := ω.comp (normOneSubgroup K Gₘₗ).subtype
    ∃ c : ℝ, 0 < c ∧
    ∀ (φloc : (i : Place K) → GeneralLinear (m * l) (placeCompletion K i) → ℂ)
      (floc : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ),
      (∀ i ∈ S, Continuous (φloc i) ∧ HasCompactSupport (φloc i)) →
      (∀ i ∈ S, Continuous (floc i) ∧ HasCompactSupport (floc i)) →
      (∀ i ∈ S, AreWeightedTransferMatching (emb i) (ωloc i) (Δ i) (μG i) (μH i) (φloc i)
        (floc i)) →
      (∃ v₀ : Langlands.Global.FinitePlace K, (Sum.inr v₀ : Place K) ∈ S ∧
        (∀ g : GeneralLinear (m * l) (placeCompletion K (.inr v₀)),
          φloc (.inr v₀) g ≠ 0 → IsRegularSemisimple g) ∧
        (∀ h : GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v₀)),
          floc (.inr v₀) h ≠ 0 → IsRegularSemisimple (emb (.inr v₀) h))) →
    ∀ (φ : AdelicGroupPoints K Gₘₗ → ℂ) (f : AdelicGroupPoints L Hₘ → ℂ),
      IsAdelicFactorization K S (fun i p => φloc i (localGLEquiv K (m * l) i p))
        (glIntegralFamily K (m * l)) φ →
      IsAdelicFactorization K S (fun i p => floc i (localPointsEquiv K L m i p))
        (localIntegralFamily K L m) (fun g => f (ΦH g)) →
    let fOne : normOneSubgroup L Hₘ → ℂ := fun x =>
      ∫ a, f (positivePointMap L Hₘ TH iH a * x)
        ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
    let φOne : normOneSubgroup K Gₘₗ → ℂ := fun x =>
      ∫ a, φ (positivePointMap K Gₘₗ TG iG a * x)
        ∂normalizedPositiveHaarMeasure K Gₘₗ TG iG hiG IG eG hcG
    ∀ (w : Langlands.Global.FinitePlace L) (v : Langlands.Global.FinitePlace K),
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
            (c : ℂ) * if hω : ∀ z ∈ twistedCentralizer (MonoidHom.id (normOneSubgroup K Gₘₗ)) q,
                ωOne z = 1 then
              ((νΓq Set.univ).toReal : ℂ) * weightedOrbitalIntegral ωOne q hω νq φOne
            else 0) ∧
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
          weightedOrbitalIntegral ωOne q hω νq φOne = 0)

end Langlands.TraceFormula
