import Langlands.Stabilization.TwistedElliptic.CriterionCentralLevel
import Langlands.Stabilization.TwistedElliptic.CriterionTorsionHasse
import Langlands.Stabilization.TwistedElliptic.InnerImageCoversProof
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingReduction
import Langlands.GroupScheme.Torus.SplitCoverCocycleVanishing

/-! # Reduction of the Langlands criterion to a maximal torus with local conditions -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisCocycle GroupScheme.TorusPointsTensorGalois
open ClassFieldTheory.Global FundamentalClass Tate Adelic
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

/-- Local lattice hypotheses for trivializing factor sets defined on the
Galois group of an intermediate field. -/
def LocalLatticeConditions (F L E : Type u) [Field F] [NumberField F]
    [Field L] [NumberField L] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [Algebra F L] [Algebra L E] [IsScalarTower F L E] [IsGalois F L]
    (X : Rep.{u} IntegralScalar.{u} Gal(E/F)) : Prop :=
  ∃ (w : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 L))
    (q : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E))
    (i : InfinitePlace F → InfinitePlace E) (v₀ : HeightOneSpectrum (𝓞 F)),
    (∀ v, (i v).comap (algebraMap F E) = v) ∧
    (∀ v, (w v).asIdeal.LiesOver v.asIdeal) ∧
    (∀ v, (q v).asIdeal.LiesOver (w v).asIdeal) ∧
    (∃ hq : ∀ v, (q v).asIdeal.LiesOver v.asIdeal,
      letI := hq
      ∀ v, (v = v₀ ∨ (w v).asIdeal.ramificationIdx (𝓞 F) ≠ 1) →
        ∀ x : X, (∀ d : CompletionGalois v (q v), X.ρ (decompositionHom v (q v) d) x = x) →
          x = 0) ∧
    (∀ v, ∀ s : MulAction.stabilizer Gal(E/F) (i v), s ≠ 1 → ∀ x : X,
      X.ρ s.val x = x → ∃ y : X, y + X.ρ s.val y = x)

/-- A maximal torus split by a sufficiently large finite Galois field,
with vanishing decomposition invariants at designated finite places and
surjective norms on invariants at infinity. -/
def TorusChoiceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsSimplyConnected G → ∀ L D : FiniteGaloisIntermediateField F (AlgebraicClosure F),
    ∃ E : FiniteGaloisIntermediateField F (AlgebraicClosure F), D ≤ E ∧ ∃ h : L.1 ≤ E.1,
      letI : Algebra L E := (IntermediateField.inclusion h).toAlgebra
      haveI : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : NumberField L := NumberField.of_module_finite F L
      haveI : NumberField E := NumberField.of_module_finite F E
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G), IsMaximalTorus t ∧
        IsSplitTorus (baseChanged F E T).toGrp ∧
        LocalLatticeConditions F L E (latticeRepresentation F E T)

namespace Adelic

variable {F L E : Type u} [Field F] [NumberField F] [Field L] [NumberField L]
  [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  [Algebra F L] [Algebra L E] [IsScalarTower F L E] [IsGalois F L]

/-- Under the local conditions on the cocharacter lattice, factor sets
with values in the actual torus points admit trivializations. -/
theorem solves_torus (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsSplitTorus (baseChanged F E T).toGrp)
    (h : LocalLatticeConditions F L E (latticeRepresentation F E T)) :
    SolvesFactorSets F L E (pointRepresentation (k := F) (L := E) (G := T.toGrp)) := by
  let X := latticeRepresentation F E T
  have : Module.Free IntegralScalar.{u} X := latticeRepresentation_free F E T hT
  have : Module.Finite IntegralScalar.{u} X :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T hT
  obtain ⟨w,q,i,v₀,hi,hw,hwq,⟨hq,hf⟩,hr⟩ := h
  exact torsionHasse w q i hi X v₀ hf hr _ (tensorPointIso F E T hT)

set_option maxHeartbeats 800000 in
/-- Simultaneous torus choice gives geometric realization of the central defect. -/
theorem realization_of_torusChoice (h : TorusChoiceStatement.{u}) :
    CentralDefectRealizationStatement.{u} := by
  intro F _ _ G hG z hz m hm hd
  let K := AlgebraicClosure F
  obtain ⟨L,hl⟩ := central_arguments hG.isSemisimple z m hm hd
  obtain ⟨n,D,hn,ht,hD⟩ := central_level hG.isSemisimple
  obtain ⟨E,hDE,hLE,hs⟩ := h G hG L D
  let : Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : NumberField L := NumberField.of_module_finite F L
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨T,t,hmax,hT,hX⟩ := hs
  let B := pointRepresentation (k := F) (L := E) (G := T.toGrp)
  let p : Multiplicative B →* Geom G :=
    (Lie.affineMap G (IsScalarTower.toAlgHom F E K)).comp
      (affinePointsTarget T.toGrp t (CommAlgCat.of F E))
  have hi : Function.Injective p := by
    have := hG.isSemisimple.isConnectedReductive.isAffineHom
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    have : IsClosedImmersion t.hom.hom.left := hmax.2.1
    have : Mono t.hom.hom := Over.mono_of_mono_left _
    intro a b e
    exact (cancel_mono t.hom.hom).mp (CocharacterDatum.affineMap_injective (G := G)
      (IsScalarTower.toAlgHom F E K) (RingHom.injective _) e)
  have he (σ : Gal F) (x : B) : p (Multiplicative.ofAdd (B.ρ (σ.restrictNormal E) x)) =
      σ • p (Multiplicative.ofAdd x) := by
    let y : Lie.AffinePoints T.toGrp E := (@Additive.toMul (Lie.AffinePoints T.toGrp E) x)
    change coverMap F E K ≫ (arrow F E (σ.restrictNormal E) ≫ y) ≫ t.hom.hom =
      arrow F K σ ≫ coverMap F E K ≫ y ≫ t.hom.hom
    rw [Category.assoc, ← Category.assoc (arrow F K σ), arrow_coverMap, Category.assoc]
  refine realize_on_module L E B p hi he (solves_torus T hT hX) z ?_
    (central_cocycle hG.isSemisimple z hz m hd) hl hn (fun σ τ => ht _ (hz σ τ))
  intro σ τ
  obtain ⟨y,hy⟩ := hD E hDE T t hmax (z σ τ) (hz σ τ)
  exact ⟨Multiplicative.ofAdd (Additive.ofMul y), hy⟩

end Adelic

/-- The Langlands criterion follows from the indicated maximal torus existence theorem. -/
theorem langlandsCriterion_of_torusChoice (h : TorusChoiceStatement.{u}) :
    LanglandsCriterionStatement.{u} :=
  langlandsCriterion_of_realization innerImageCovers (realization_of_torusChoice h)

end Langlands.Stabilization.TwistedElliptic
