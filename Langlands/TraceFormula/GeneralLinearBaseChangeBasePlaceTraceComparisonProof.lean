import Langlands.TraceFormula.GeneralLinearBaseChangeTermMatching
import Langlands.TraceFormula.SingleOrbitSimpleTrace
import Langlands.TraceFormula.PositiveAverageOrbitSupport
import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearRationalEllipticTwistedTraceFormulaProof
import Langlands.TraceFormula.WeilGeneralLinearRationalSigmaEllipticity
import Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonStatement

/-!
# Proof of the base-place comparison of the simple trace formula for `GL_n` with its twisted form

The simple twisted trace formula for `Res_{L/K} GL_n` with rational σ-elliptic support and the
simple trace formula for `GL_n` express both traces as finite geometric expansions. A rational
point of `Res_{L/K} GL_n` that contributes to the twisted expansion has σ_v-elliptic component at
the finite place `v` of `K`, so it is rationally σ-elliptic, and every rational point of `GL_n`
associated with its norm is regular elliptic at `v`. The terms of the two expansions are then
compared through the norm relation `BaseChangeNormRelated`, and the twisted expansion equals `c`
times the ordinary one.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported TensorProduct
open scoped Langlands.TraceFormula.PlaceCompletion
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.BaseChange Langlands.Global.AdelicFunctoriality

namespace Langlands.TraceFormula

section RationalCoordinates

/-- An entry after the base-change isomorphism is evaluated on the projected point. -/
private theorem basePlace_baseChange_affineEntry {R S : CommRingCat.{u}} (b : Spec S ⟶ Spec R)
    (n : ℕ) (A : CommAlgCat S)
    (x : (algSpec S).obj (op A) ⟶
      ((GroupScheme.baseChange b).obj (GroupScheme.GeneralLinear.groupScheme (Fin n) R)).X)
    (i j : Fin n) :
    GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) S A
        (x ≫ (GroupScheme.GeneralLinear.baseChangeIso (Fin n) b).hom.hom.hom) i j =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((x.left ≫ pullback.fst (GroupScheme.GeneralLinear.groupScheme (Fin n) R).X.hom b).appTop
          (GroupScheme.GeneralLinear.entrySection (Fin n) R i j)) := by
  let T := (algSpec S).obj (op A)
  let y := x ≫ (GroupScheme.GeneralLinear.baseChangeIso (Fin n) b).hom.hom.hom
  have h := congrArg (fun g : GL (Fin n) A => g i j)
    (Corepresented.map_affineSectionsIso_pointsEquiv (GroupScheme.GeneralLinear.functor (Fin n) S)
      (GroupScheme.GeneralLinear.corepresentableBy (Fin n) S) A y)
  change (Corepresented.affineSectionsIso A).hom.hom.toRingHom
      (GroupScheme.GeneralLinear.pointsEquiv (Fin n) S T y i j) =
      GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) S A y i j at h
  rw [← h, Corepresented.affineSectionsIso_hom_ringHom]
  dsimp only [y]
  rw [GroupScheme.GeneralLinear.pointsEquiv_comp_baseChangeIso_hom,
    GroupScheme.GeneralLinear.pointsEquiv_apply_apply, baseChangePointsEquiv_left]
  rfl

variable (K L : Type u) [Field K] [Field L] [Algebra K L] (n : ℕ)

set_option hygiene false in
local notation "GLK" => cyclicBaseGroup K n

set_option hygiene false in
local notation "BC" => AffineWeil.unitBaseChange K L GLK

set_option hygiene false in
local notation "GLiso" => GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)

private local instance basePlaceCyclicBaseGroupIsAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance basePlaceCyclicBaseGroupSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The base-change isomorphism reads the same matrix as the projected ground point. -/
private theorem basePlace_baseChange_rationalMatrix
    (x : (BC).affinePoints (CommAlgCat.of L L)) :
    GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L) (CommAlgCat.of L L)
        ((BC).affinePointsTarget (GLiso).hom (CommAlgCat.of L L) x) =
      GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) (CommAlgCat.of K L)
        ((affinePointsBaseChangeMulEquiv K L L GLK).symm x) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L) (CommAlgCat.of L L)
      (x ≫ (GLiso).hom.hom.hom) i j =
    GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) (CommAlgCat.of K L)
      ((affinePointsBaseChangeMulEquiv K L L GLK).symm x) i j
  rw [basePlace_baseChange_affineEntry, GroupScheme.GeneralLinear.affinePointsEquiv_entry_evaluation,
    affinePointEvaluation, affinePointsBaseChangeMulEquiv_symm_left]
  rfl

variable [NumberField K] [NumberField L] [FiniteDimensional K L]

/-- The adelic matrix coordinate of a principal rational point of `Res_{L/K} GL_n` is the
diagonal image of its rational matrix `rationalWeilGLEquiv K L n q`, the matrix that also
gives its local components (`localPointsEquiv_atPlace_rational`). -/
theorem cyclicWeilAdelicMap_rationalWeilGLEquiv
    (q : RationalGroupPoints K (cyclicWeilGroup K L n)) :
    cyclicWeilAdelicMap K L n (AdelicGroupPoints.rational K (cyclicWeilGroup K L n) q) =
      AdelicGL.rational L n (rationalWeilGLEquiv K L n q) := by
  let upperPoint := AdelicWeilRestriction.rationalPointsEquiv K L BC q
  have hWeil : AdelicGaloisUnit.weilAdelicEquiv K L GLK
      (AdelicGroupPoints.rational K (cyclicWeilGroup K L n) q) =
      AdelicGroupPoints.rational L BC upperPoint :=
    AdelicWeilRestriction.adelicPointsEquiv_rational K L BC q
  have hMap := DFunLike.congr_fun (AdelicGroupPoints.rational_naturality L BC (GLiso).hom) upperPoint
  simp only [MonoidHom.comp_apply] at hMap
  unfold cyclicWeilAdelicMap
  rw [hWeil, AdelicGroupPoints.map_apply, ← hMap, GeneralLinearGroupPoints.adelicHomeomorph_rational]
  apply congrArg (AdelicGL.rational L n)
  rw [GeneralLinearGroupPoints.rationalEquiv, basePlace_baseChange_rationalMatrix]
  let groundPoint := AffineWeil.unitGroundPointsEquiv K L GLK (CommAlgCat.of K K) q
  let rid := (Algebra.TensorProduct.rid K L L).toAlgHom
  have hRid : (affinePointsBaseChangeMulEquiv K L L GLK).symm upperPoint =
      (GLK).affinePointMap (CommAlgCat.ofHom (rid.restrictScalars K)) groundPoint := by
    apply (affinePointsBaseChangeMulEquiv K L L GLK).injective
    rw [MulEquiv.apply_symm_apply, ← affinePointsBaseChangeMulEquiv_naturality]
    change (BC).affinePointMap (CommAlgCat.ofHom rid) (AffineWeil.pointsEquiv K L BC K q) =
      (BC).affinePointMap (CommAlgCat.ofHom rid)
        (affinePointsBaseChangeMulEquiv K L (L ⊗[K] K) GLK
          (AffineWeil.unitGroundPointsEquiv K L GLK (CommAlgCat.of K K) q))
    rw [AffineWeil.unitGroundPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [hRid, GroupScheme.affinePointMap_apply, GroupScheme.GeneralLinear.affinePointsEquiv_naturality]
  rfl

end RationalCoordinates

/-- The geometric side of the simple twisted trace formula, stated with a topological group
automorphism, is a geometric expansion for the underlying monoid homomorphism. -/
private theorem basePlaceGeometricExpansion_toMonoidHom {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (R : Subgroup H) (θ : H ≃ₜ* H) (μH : Measure H) (f : H → ℂ) (t : ℂ)
    {m : ℕ} (r : Fin m → R)
    (h :
      let C (j : Fin m) := twistedCentralizer θ (r j : H)
      let D (j : Fin m) := R.subgroupOf (C j)
      ∀ [∀ j, MeasurableSpace (LeftQuotient (C j))]
        [∀ j, BorelSpace (LeftQuotient (C j))]
        [∀ j, MeasurableSpace (LeftQuotient (D j))]
        [∀ j, BorelSpace (LeftQuotient (D j))]
        (μC : ∀ j, Measure (C j)) [∀ j, (μC j).IsMulRightInvariant]
        [∀ j, IsFiniteMeasureOnCompacts (μC j)] [∀ j, (μC j).IsOpenPosMeasure]
        (νC : ∀ j, Measure (LeftQuotient (C j))) (νD : ∀ j, Measure (LeftQuotient (D j))),
        (∀ j, IsCompatible (C j) μH (μC j) (νC j)) →
        (∀ j, IsCompatible (D j) (μC j) Measure.count (νD j)) →
        (∀ j, νD j Set.univ ≠ ⊤) ∧
        (∀ j, Integrable (twistedOrbitFunction θ (r j : H) f) (νC j)) ∧
        t = ∑ j, ((νD j Set.univ).toReal : ℂ) * twistedOrbitalIntegral θ (r j : H) (νC j) f) :
    SimpleTraceGeometricExpansion R θ.toMonoidHom μH f t r :=
  @h

local instance basePlaceComparisonProofIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance basePlaceComparisonProofSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option hygiene false in
local notation "Θₙ" => normOneAut K (unitGaloisAut K L GLₙ σ)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- When `σ ^ l = 1`, σ-ellipticity is invariant under σ-conjugation: if `x⁻¹ δ σ(x)` is
σ-elliptic, so is `δ`. -/
theorem isSigmaElliptic_of_twistedConj {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {l n : ℕ} (hσ : σ ^ l = 1) {δ x : GeneralLinear n E}
    (h : IsSigmaElliptic σ l (x⁻¹ * δ * entrywiseAut σ n x)) : IsSigmaElliptic σ l δ := by
  obtain ⟨g₀, hg₀, hg₀ell⟩ := h
  refine ⟨g₀, ?_, hg₀ell⟩
  have h' := hg₀.twistedConj hσ x⁻¹ 1
  have e : x⁻¹⁻¹ * (x⁻¹ * δ * entrywiseAut σ n x) * entrywiseAut σ n x⁻¹ = δ := by
    rw [map_inv]
    group
  have e2 : (1 : GeneralLinear n F)⁻¹ * g₀ * 1 = g₀ := by group
  rwa [e, e2] at h'

section Local

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {n l : ℕ} {σ : L ≃ₐ[K] L}

omit [NumberField L] in
/-- The component at `v` of `x⁻¹ r Θ(x)` in `W(𝔸_K)` is the σ_v-conjugate `X⁻¹ R σ_v(X)` of the
components `R` of `r` and `X` of `x`. -/
theorem localPointsEquiv_atPlace_twistedConj (v : Langlands.Global.FinitePlace K)
    (r x : AdelicGroupPoints K Wₙ) :
    localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v)
        (x⁻¹ * r * adelicAut K (unitGaloisAut K L GLₙ σ) x)) =
      (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v) x))⁻¹ *
        localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v) r) *
        entrywiseAut (localGalois K L σ (.inr v)) n
          (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v) x)) := by
  rw [← localPointsEquiv_atPlace_adelicAut,
    map_mul (AdelicGroupPoints.atPlace K Wₙ (.inr v)) (x⁻¹ * r),
    map_mul (AdelicGroupPoints.atPlace K Wₙ (.inr v)) x⁻¹ r,
    map_inv (AdelicGroupPoints.atPlace K Wₙ (.inr v)) x,
    map_mul (localPointsEquiv K L n (.inr v)), map_mul (localPointsEquiv K L n (.inr v)),
    map_inv (localPointsEquiv K L n (.inr v))]

omit [NumberField L] in
/-- σ_v-ellipticity at `v` is invariant under σ-conjugation in `W(𝔸_K)`: if the component
at `v` of `x⁻¹ r Θ(x)` is σ_v-elliptic, so is that of `r`. -/
theorem isSigmaElliptic_atPlace_of_twistedConj (hcyc : IsCyclicAlgebra σ l)
    (v : Langlands.Global.FinitePlace K) (r x : AdelicGroupPoints K Wₙ)
    (h : IsSigmaElliptic (localGalois K L σ (.inr v)) l
      (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v)
        (x⁻¹ * r * adelicAut K (unitGaloisAut K L GLₙ σ) x)))) :
    IsSigmaElliptic (localGalois K L σ (.inr v)) l
      (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v) r)) := by
  rw [localPointsEquiv_atPlace_twistedConj] at h
  exact isSigmaElliptic_of_twistedConj
    (isCyclicAlgebra_localGalois K L σ l (.inr v) hcyc).pow_eq_one h

omit [NumberField L] in
/-- If the average over the positive real points of a function `φ` on `W(𝔸_K)` is nonzero at
`x⁻¹ r θ(x)`, and every point of the closed support of `φ` has σ_v-elliptic component at the
finite place `v`, then the component of `r` at `v` is σ_v-elliptic. -/
theorem isSigmaElliptic_atPlace_of_positiveAverage_ne_zero (hcyc : IsCyclicAlgebra σ l)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ)
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (ρ : Measure (intrinsicSubgroup K T)) (φ : AdelicGroupPoints K Wₙ → ℂ)
    (v : Langlands.Global.FinitePlace K)
    (hφ : ∀ g ∈ tsupport φ, IsSigmaElliptic (localGalois K L σ (.inr v)) l
      (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v) g)))
    (r x : normOneSubgroup K Wₙ)
    (hx : ∫ a, φ (positivePointMap K Wₙ T i a *
        ((x⁻¹ * r * Θₙ x : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ)) ∂ρ ≠ 0) :
    IsSigmaElliptic (localGalois K L σ (.inr v)) l
      (localPointsEquiv K L n (.inr v)
        (AdelicGroupPoints.atPlace K Wₙ (.inr v) (r : AdelicGroupPoints K Wₙ))) := by
  obtain ⟨a, ha⟩ : ∃ a, φ (positivePointMap K Wₙ T i a *
      ((x⁻¹ * r * Θₙ x : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ)) ≠ 0 := by
    by_contra! hne
    exact hx (by simp only [hne, integral_zero])
  have hT : IsSplitTorus T.toGrp := ⟨I, inferInstance, ⟨e⟩⟩
  have h := hφ _ (subset_tsupport _ ha)
  rw [atPlace_positivePointMap_mul K Wₙ T i hT v a] at h
  exact isSigmaElliptic_atPlace_of_twistedConj hcyc v _ _ h

/-- A rational point of `GL_n` related by the norm to a rational point of `Res_{L/K} GL_n`
whose component at `v` is σ_v-elliptic is regular elliptic at `v`. -/
theorem isRegularElliptic_atPlace_of_baseChangeNormRelated (hcyc : IsCyclicAlgebra σ l)
    (v : Langlands.Global.FinitePlace K) (r : rationalNormOneSubgroup K Wₙ)
    (q : rationalNormOneSubgroup K GLₙ)
    (hA : BaseChangeNormRelated σ l (r : normOneSubgroup K Wₙ) (q : normOneSubgroup K GLₙ))
    (hell : IsSigmaElliptic (localGalois K L σ (.inr v)) l
      (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K Wₙ (.inr v)
        ((r : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ)))) :
    IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
        ((q : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)))) := by
  obtain ⟨p, hp⟩ := r.2
  have hr : ((r : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ) =
      AdelicGroupPoints.rational K Wₙ p := by
    rw [← hp]
    rfl
  have ha : cyclicWeilAdelicMap K L n ((r : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ) =
      AdelicGL.rational L n (rationalWeilGLEquiv K L n p) := by
    rw [hr]
    exact cyclicWeilAdelicMap_rationalWeilGLEquiv K L n p
  obtain ⟨b, hb⟩ := (mem_rationalNormOneSubgroup_gl_iff (q : normOneSubgroup K GLₙ)).mp q.2
  have hab := (baseChangeNormRelated_iff σ l _ _ ha hb.symm).mp hA
  rw [hr, localPointsEquiv_atPlace_rational] at hell
  obtain ⟨g₀, hg₀, hg₀ell⟩ := hell
  have hloc := localize_normAssociated K L σ l n (.inr v) _ b hab
  obtain ⟨g, hg⟩ := (cyclicNormLemma (placeCompletion K (.inr v))
      (LocalBaseChangeAlgebra K L (.inr v)) (localGalois K L σ (.inr v)) l n
      (isCyclicAlgebra_localGalois K L σ l (.inr v) hcyc)).2.1 _ _ _ hloc hg₀
  have hpoly : (g₀ : Matrix (Fin n) (Fin n) (placeCompletion K (.inr v))).charpoly =
      (b : Matrix (Fin n) (Fin n) K).charpoly.map (algebraMap K (placeCompletion K (.inr v))) := by
    rw [← hg]
    simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
    change ((b : Matrix (Fin n) (Fin n) K).map
      (algebraMap K (placeCompletion K (.inr v)))).charpoly = _
    exact Matrix.charpoly_map _ _
  rw [← hb]
  have hsep := hg₀ell.1
  have hirr := hg₀ell.2
  change (g₀ : Matrix (Fin n) (Fin n) (placeCompletion K (.inr v))).charpoly.Separable at hsep
  rw [hpoly] at hsep hirr
  refine ⟨?_, ?_⟩
  · change ((b : Matrix (Fin n) (Fin n) K).map
      (algebraMap K (Langlands.Global.FiniteCompletion K v))).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hsep
  · change Irreducible ((b : Matrix (Fin n) (Fin n) K).map
      (algebraMap K (Langlands.Global.FiniteCompletion K v))).charpoly
    rw [Matrix.charpoly_map]
    exact hirr

end Local

section Matching

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {n l : ℕ} {σ : L ≃ₐ[K] L}

/-- The orbital integral matching hypothesis of
`GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`, with the identifications `Φ`, `N`
and `ΦG` written out: `BaseChangeOrbitalMatching` with the single premise that `q` is regular
elliptic at the finite place `v` of `K`. -/
def BaseChangeBasePlaceOrbitalMatching {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l n : ℕ)
    (v : Langlands.Global.FinitePlace K)
    (φOne : normOneSubgroup K Wₙ → ℂ) (fOne : normOneSubgroup K GLₙ → ℂ) (c : ℂ) : Prop :=
  ∀ r ∈ rationalNormOneSubgroup K Wₙ, ∀ q ∈ rationalNormOneSubgroup K GLₙ,
    ∀ y : GL (Fin n) L,
    cyclicWeilAdelicMap K L n (((List.range l).map fun k =>
        adelicAut K (unitGaloisAut K L GLₙ σ ^ k) (r : AdelicGroupPoints K Wₙ)).prod) *
        AdelicGL.rational L n y =
      AdelicGL.rational L n y *
        Matrix.GeneralLinearGroup.map (adeleInclusion (K := K) (L := L))
          (GeneralLinearGroupPoints.adelicHomeomorph K n (q : AdelicGroupPoints K GLₙ)) →
    IsRegularElliptic (FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
          (q : AdelicGroupPoints K GLₙ)))) →
    ∀ (e : twistedCentralizer (Θₙ) r ≃*
        twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ)) q),
      (∀ x : twistedCentralizer (Θₙ) r,
        Matrix.GeneralLinearGroup.map (adeleInclusion (K := K) (L := L))
            (GeneralLinearGroupPoints.adelicHomeomorph K n
              ((e x : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)) =
          (AdelicGL.rational L n y)⁻¹ *
            cyclicWeilAdelicMap K L n ((x : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ) *
              AdelicGL.rational L n y) →
    ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (Θₙ) r))]
      [BorelSpace (LeftQuotient (twistedCentralizer (Θₙ) r))]
      (μr : Measure (twistedCentralizer (Θₙ) r))
      [μr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μr] [μr.IsOpenPosMeasure]
      (νr : Measure (LeftQuotient (twistedCentralizer (Θₙ) r))),
      IsCompatible (twistedCentralizer (Θₙ) r)
        (Measure.haar : Measure (normOneSubgroup K Wₙ)) μr νr →
    ∀ [MeasurableSpace (LeftQuotient
          (twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ)) q))]
      [BorelSpace (LeftQuotient
          (twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ)) q))]
      (μq : Measure (twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ)) q))
      [μq.IsMulRightInvariant]
      (νq : Measure (LeftQuotient
          (twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ)) q))),
      μr.map e = μq →
      IsCompatible (twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ)) q)
        (Measure.haar : Measure (normOneSubgroup K GLₙ)) μq νq →
      twistedOrbitalIntegral (Θₙ) r νr φOne = c * orbitalIntegral q νq fOne

private theorem basePlace_mul_comm_of_mulEquiv {A B : Type*} [Mul A] [Mul B] (e : A ≃* B)
    (h : ∀ b b' : B, b * b' = b' * b) (x x' : A) : x * x' = x' * x :=
  e.injective (by rw [map_mul, map_mul]; exact h _ _)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- For rational norm-one points `r` of `Res_{L/K} GL_n` and `q` of `GL_n` with
`Φ(N(r)) y = y ι(q)` and `q` regular elliptic at a finite place `v` of `K`, there is a
topological group isomorphism of the `θ`-centralizer of `r` onto the centralizer of `q` given
by `x ↦ y⁻¹ x y` in adelic matrix coordinates; it matches rational points, and both
centralizers are commutative. -/
theorem exists_baseChangeCentralizerEquiv_of_related_basePlace (hcyc : IsCyclicAlgebra σ l)
    (r : rationalNormOneSubgroup K Wₙ) (q : rationalNormOneSubgroup K GLₙ)
    (y : GeneralLinear n L)
    (hy : cyclicWeilAdelicMap K L n (((List.range l).map fun k =>
        adelicAut K (unitGaloisAut K L GLₙ σ ^ k)
          ((r : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ)).prod) *
        AdelicGL.rational L n y =
      AdelicGL.rational L n y *
        Matrix.GeneralLinearGroup.map (adeleInclusion (K := K) (L := L))
          (GeneralLinearGroupPoints.adelicHomeomorph K n
            ((q : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)))
    (v : Langlands.Global.FinitePlace K)
    (hreg : IsRegularElliptic (FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
          ((q : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ))))) :
    ∃ e : twistedCentralizer (Θₙ).toMonoidHom (r : normOneSubgroup K Wₙ) ≃ₜ*
        twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ)) (q : normOneSubgroup K GLₙ),
      (∀ x : twistedCentralizer (Θₙ).toMonoidHom (r : normOneSubgroup K Wₙ),
        Matrix.GeneralLinearGroup.map (adeleInclusion (K := K) (L := L))
            (GeneralLinearGroupPoints.adelicHomeomorph K n
              ((e x : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ)) =
          (AdelicGL.rational L n y)⁻¹ *
            cyclicWeilAdelicMap K L n ((x : normOneSubgroup K Wₙ) : AdelicGroupPoints K Wₙ) *
              AdelicGL.rational L n y) ∧
      (∀ x : twistedCentralizer (Θₙ).toMonoidHom (r : normOneSubgroup K Wₙ),
        (e x : normOneSubgroup K GLₙ) ∈ rationalNormOneSubgroup K GLₙ ↔
          (x : normOneSubgroup K Wₙ) ∈ rationalNormOneSubgroup K Wₙ) ∧
      (∀ x x' : twistedCentralizer (Θₙ).toMonoidHom (r : normOneSubgroup K Wₙ),
        x * x' = x' * x) ∧
      (∀ x x' : twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ))
        (q : normOneSubgroup K GLₙ), x * x' = x' * x) := by
  obtain ⟨a, ha⟩ := (mem_rationalNormOneSubgroup_weil_iff (r : normOneSubgroup K Wₙ)).mp r.2
  obtain ⟨b, hb⟩ := (mem_rationalNormOneSubgroup_gl_iff (q : normOneSubgroup K GLₙ)).mp q.2
  have hbreg : IsRegularSemisimple b := by
    rw [← hb] at hreg
    exact isRegularSemisimple_of_localProjection_rational K n v b hreg
  obtain ⟨e, hcoord, hrat⟩ := exists_baseChangeCentralizerEquiv hcyc _ _ ha.symm hb.symm hy hbreg
  have hq := centralizer_commutative_of_isRegularSemisimple (q : normOneSubgroup K GLₙ)
    hb.symm hbreg
  refine ⟨e, fun x => ?_, hrat, basePlace_mul_comm_of_mulEquiv e.toMulEquiv hq, hq⟩
  rw [← adelicCoefficientExtension_apply]
  exact hcoord x

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- A rational norm-one point of `Res_{L/K} GL_n` related by the norm to a rational norm-one
point of `GL_n` regular elliptic at a finite place of `K` admits measures for its geometric
term. -/
theorem nonempty_twistedGeometricMeasures_baseChange_basePlace (hcyc : IsCyclicAlgebra σ l)
    [(Measure.haar : Measure (normOneSubgroup K Wₙ)).IsMulRightInvariant]
    (v : Langlands.Global.FinitePlace K)
    (r : rationalNormOneSubgroup K Wₙ) (q : rationalNormOneSubgroup K GLₙ)
    (hA : BaseChangeNormRelated σ l (r : normOneSubgroup K Wₙ) (q : normOneSubgroup K GLₙ))
    (hreg : IsRegularElliptic (FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
          ((q : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ))))) :
    Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup K Wₙ) (Θₙ).toMonoidHom
      (r : normOneSubgroup K Wₙ) Measure.haar) := by
  obtain ⟨y, hy⟩ := hA
  obtain ⟨e, -, -, hcr, -⟩ :=
    exists_baseChangeCentralizerEquiv_of_related_basePlace hcyc r q y hy v hreg
  exact nonempty_twistedGeometricMeasures_of_commutative
    (isDiscrete_rationalNormOneSubgroup K Wₙ) (Θₙ).continuous hcr

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
/-- Matching of the geometric terms at related rational points when the point of `GL_n` is
regular elliptic at a finite place `v` of `K`, from the matching hypothesis
`BaseChangeBasePlaceOrbitalMatching`: every choice of measures for the term at `r` has a choice
for the term at `q` with the same rational covolume and matching orbital integrals, and every
choice for the term at `q` has a choice for the term at `r` with matching orbital integrals. -/
theorem baseChange_termMatch_basePlace (hcyc : IsCyclicAlgebra σ l)
    [(Measure.haar : Measure (normOneSubgroup K Wₙ)).IsMulRightInvariant]
    [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
    (v : Langlands.Global.FinitePlace K)
    (φOne : normOneSubgroup K Wₙ → ℂ) (fOne : normOneSubgroup K GLₙ → ℂ) (c : ℂ)
    (hM : BaseChangeBasePlaceOrbitalMatching σ l n v φOne fOne c)
    (r : rationalNormOneSubgroup K Wₙ) (q : rationalNormOneSubgroup K GLₙ)
    (hA : BaseChangeNormRelated σ l (r : normOneSubgroup K Wₙ) (q : normOneSubgroup K GLₙ))
    (hreg : IsRegularElliptic (FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
          ((q : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ))))) :
    TwistedTermMatchesOrdinaryTerm (rationalNormOneSubgroup K Wₙ)
        (rationalNormOneSubgroup K GLₙ) (Θₙ).toMonoidHom Measure.haar Measure.haar φOne fOne c
        (r : normOneSubgroup K Wₙ) (q : normOneSubgroup K GLₙ) ∧
      OrdinaryTermMatchesTwistedTerm (rationalNormOneSubgroup K Wₙ)
        (rationalNormOneSubgroup K GLₙ) (Θₙ).toMonoidHom Measure.haar Measure.haar φOne fOne c
        (r : normOneSubgroup K Wₙ) (q : normOneSubgroup K GLₙ) := by
  obtain ⟨y, hy⟩ := hA
  obtain ⟨e, hcoord, hrat, hcr, hcq⟩ :=
    exists_baseChangeCentralizerEquiv_of_related_basePlace hcyc r q y hy v hreg
  have hM0 := hM (r : normOneSubgroup K Wₙ) r.2 (q : normOneSubgroup K GLₙ) q.2 y hy hreg
  have hM' := orbitalMatch_toMonoidHom (Θₙ) (r : normOneSubgroup K Wₙ)
      (q : normOneSubgroup K GLₙ) Measure.haar Measure.haar φOne fOne c
      (fun g x => Matrix.GeneralLinearGroup.map (adeleInclusion (K := K) (L := L))
          (GeneralLinearGroupPoints.adelicHomeomorph K n (g : AdelicGroupPoints K GLₙ)) =
        (AdelicGL.rational L n y)⁻¹ * cyclicWeilAdelicMap K L n (x : AdelicGroupPoints K Wₙ) *
          AdelicGL.rational L n y)
      hM0 e.toMulEquiv hcoord
  constructor
  · intro d
    obtain ⟨d', hd'c, hd'r⟩ := exists_twistedGeometricMeasures_map
      (Measure.haar : Measure (normOneSubgroup K GLₙ)) continuous_id e hrat hcq d
    refine ⟨d', hd'r.symm, ?_⟩
    have := d.rightInvariant
    have := d.finiteOnCompacts
    have := d.openPos
    have := d'.rightInvariant
    exact hM' d.centralizer d.orbital d.orbital_compatible d'.centralizer d'.orbital hd'c.symm
      d'.orbital_compatible
  · intro d'
    have hrat' (z : twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ))
        (q : normOneSubgroup K GLₙ)) :
        (e.symm z : normOneSubgroup K Wₙ) ∈ rationalNormOneSubgroup K Wₙ ↔
          (z : normOneSubgroup K GLₙ) ∈ rationalNormOneSubgroup K GLₙ := by
      rw [← hrat (e.symm z), e.apply_symm_apply]
    obtain ⟨d, hdc, -⟩ := exists_twistedGeometricMeasures_map
      (Measure.haar : Measure (normOneSubgroup K Wₙ)) (Θₙ).continuous e.symm hrat' hcr d'
    refine ⟨d, ?_⟩
    have := d.rightInvariant
    have := d.finiteOnCompacts
    have := d.openPos
    have := d'.rightInvariant
    have hmap : d.centralizer.map e.toMulEquiv = d'.centralizer := by
      change d.centralizer.map e = d'.centralizer
      have hm1 : Measurable ⇑e := e.continuous.measurable
      have hm2 : Measurable ⇑e.symm := e.symm.continuous.measurable
      ext s hs
      rw [hdc, Measure.map_apply hm1 hs, Measure.map_apply hm2 (hm1 hs)]
      congr 1
      ext z
      simp only [Set.mem_preimage, ContinuousMulEquiv.apply_symm_apply]
    exact hM' d.centralizer d.orbital d.orbital_compatible d'.centralizer d'.orbital hmap
      d'.orbital_compatible

end Matching

set_option maxRecDepth 4000 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison of the simple twisted trace formula for `Res_{L/K} GL_n` with the simple
trace formula for `GL_n` when both test functions are elliptic at the same finite place `v` of
`K`: `tr (R(φ) ∘ I_θ) = c · tr R(f)`. -/
theorem generalLinearBaseChangeBasePlaceTraceComparison :
    GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} := by
  intro K _ _ L _ _ _ _ σ l hσ n hPD hW TW iW hiW _ IW _ eW hcW _ hFix
    hG TG iG hiG _ IG _ eG hcG _ μW μG Θ θ Φ N incl ΦG
    φ₁ φ₂ hφ₁ hφ₂ hφP φ v hφEll f₁ f₂ hf₁ hf₂ hfP f hfEll φOne fOne c hMatch hOff
  dsimp only [μW] at hφ₁ hφ₂
  dsimp only [μG] at hf₁ hf₂
  -- a contributing twisted point has σ_v-elliptic component at `v`
  have hContrib (r : normOneSubgroup K Wₙ)
      (hr : ∃ x : normOneSubgroup K Wₙ, φOne (x⁻¹ * r * θ x) ≠ 0) :
      IsSigmaElliptic (localGalois K L σ (.inr v)) l
        (localPointsEquiv K L n (.inr v)
          (AdelicGroupPoints.atPlace K Wₙ (.inr v) (r : AdelicGroupPoints K Wₙ))) := by
    obtain ⟨x, hx⟩ := hr
    exact isSigmaElliptic_atPlace_of_positiveAverage_ne_zero hσ TW iW IW eW _ φ v hφEll r x hx
  have hTW := generalLinearRationalEllipticTwistedTraceFormula K L σ l hσ n hPD hW TW iW hiW IW
    eW hcW hFix φ₁ φ₂ (by with_reducible exact hφ₁) (by with_reducible exact hφ₂)
    (fun P x y => hφP P x y)
    (fun q hq hcon => weilGeneralLinearRationalSigmaEllipticity K L σ l hσ n v
      (q : AdelicGroupPoints K Wₙ) (rationalNormOneSubgroupInclusion K Wₙ ⟨q, hq⟩).property
      (hContrib q hcon))
  obtain ⟨hΘ, hΘμ, hφ, hClassW, m, r, hrD, hrS, hrC, hrSum⟩ := hTW
  have hTG := generalLinearSimpleTraceFormula K n hPD hG TG iG hiG IG eG hcG f₁ f₂
    (by with_reducible exact hf₁) (by with_reducible exact hf₂)
    (fun P x y => hfP P x y) v (by with_reducible exact hfEll)
  obtain ⟨hf, hClassG, m', q, hqD, hqReg, hqC, hqSum⟩ := hTG
  refine ⟨hΘ, hΘμ, hφ, hf, hClassW, hClassG, ?_⟩
  have hBlockW := @basePlaceGeometricExpansion_toMonoidHom _ _ _ _ _ _ _ _ _ _ _ m r (@hrSum)
  have hBlockG : SimpleTraceGeometricExpansion (rationalNormOneSubgroup K GLₙ)
      (MonoidHom.id (normOneSubgroup K GLₙ)) Measure.haar fOne
      (operatorTrace (haarQuotientL2IntegratedAction K GLₙ TG iG hiG IG eG hcG μG f hf)) q :=
    hqSum
  have hT := fun d => (bundledGeometricTraceSum _ _ _ _ _ r hBlockW d).2
  have hU := fun d => (bundledGeometricTraceSum _ _ _ _ _ q hBlockG d).2
  let regG : rationalNormOneSubgroup K GLₙ → Prop := fun y =>
    IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
        ((y : normOneSubgroup K GLₙ) : AdelicGroupPoints K GLₙ))))
  let regW : rationalNormOneSubgroup K Wₙ → Prop := fun x =>
    ∀ y : rationalNormOneSubgroup K GLₙ,
      BaseChangeNormRelated σ l (x : normOneSubgroup K Wₙ) (y : normOneSubgroup K GLₙ) → regG y
  have hrReg' : ∀ j, regW (r j) := fun j y hy =>
    isRegularElliptic_atPlace_of_baseChangeNormRelated hσ v (r j) y hy
      (hContrib _ (hrS j).1)
  have hqReg' : ∀ k, regG (q k) := hqReg
  have hrM (j : Fin m) : Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup K Wₙ)
      (Θₙ).toMonoidHom ((r j : rationalNormOneSubgroup K Wₙ) : normOneSubgroup K Wₙ)
      Measure.haar) := by
    obtain ⟨y, hy⟩ := exists_baseChangeNormRelated σ l hσ (r j)
    exact nonempty_twistedGeometricMeasures_baseChange_basePlace hσ v (r j) y hy (hrReg' j y hy)
  have hqM (k : Fin m') : Nonempty (TwistedGeometricMeasures (rationalNormOneSubgroup K GLₙ)
      (MonoidHom.id (normOneSubgroup K GLₙ))
      ((q k : rationalNormOneSubgroup K GLₙ) : normOneSubgroup K GLₙ) Measure.haar) :=
    nonempty_twistedGeometricMeasures_of_commutative (isDiscrete_rationalNormOneSubgroup K GLₙ)
      continuous_id (generalLinearRegularCentralizerCommutative K n v (q k) (hqReg k))
  have hMatch' := baseChange_termMatch_basePlace hσ v φOne fOne c hMatch
  have hOff' := baseChange_orbitalIntegral_eq_zero σ l v fOne hOff
  have hregG (x : rationalNormOneSubgroup K Wₙ) (y : rationalNormOneSubgroup K GLₙ)
      (hA : BaseChangeNormRelated σ l (x : normOneSubgroup K Wₙ) (y : normOneSubgroup K GLₙ))
      (hreg : regW x ∨ regG y) : regG y :=
    hreg.elim (fun h => h y hA) id
  refine geometricExpansion_eq_mul_of_termPairing_continuousMulEquiv
    (rationalNormOneSubgroup K Wₙ) (rationalNormOneSubgroup K GLₙ) (Θₙ) Measure.haar
    Measure.haar φOne fOne c _ _
    (fun x y => BaseChangeNormRelated σ l (x : normOneSubgroup K Wₙ)
      (y : normOneSubgroup K GLₙ))
    regW regG r q ?hT ?hU ?hrD ?hqD ?hrC ?hqC ?hrReg ?hqReg ?hrM ?hqM ?hNorm ?hAW ?hAG ?hUW
    ?hUG ?hMatchW ?hMatchG ?hOff
  case hT =>
    exact hT
  case hU =>
    exact hU
  case hrD =>
    exact hrD
  case hqD =>
    exact hqD
  case hrC =>
    exact hrC
  case hqC =>
    exact hqC
  case hrReg =>
    exact hrReg'
  case hqReg =>
    exact hqReg'
  case hrM =>
    exact hrM
  case hqM =>
    exact hqM
  case hOff =>
    exact fun y hy hnone => hOff' y hy hnone
  case hMatchG =>
    exact fun x y hA hreg => (hMatch' x y hA (hregG x y hA hreg)).2
  case hMatchW =>
    exact fun x y hA hreg => (hMatch' x y hA (hregG x y hA hreg)).1
  case hNorm =>
    exact fun x _ => exists_baseChangeNormRelated σ l hσ x
  case hAG =>
    exact baseChangeNormRelated_of_conj_right σ l hσ
  case hUG =>
    exact isConjugate_of_baseChangeNormRelated σ l hσ
  case hAW =>
    exact baseChangeNormRelated_of_twistedConj_left σ l hσ
  case hUW =>
    exact isTwistedConjugate_of_baseChangeNormRelated σ l hσ

end Langlands.TraceFormula
