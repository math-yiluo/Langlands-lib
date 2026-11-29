import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaStatement

/-!
# Simple trace comparison for a test with a cuspidal factor

The traces on the full canonical automorphic quotients of `GL_n` and the units of a central
`n²`-dimensional division algebra agree under matching of the rational orbital terms, when
the split test is a sum of tensors with local unipotent integral vanishing and regular
elliptic support at a common finite place. The geometric comparison follows the one in
Deligne–Kazhdan–Vignéras 1984, §B.1.a. See
`DivisionAlgebraCuspidalSimpleTraceComparisonStatement.md` for the precise measure conventions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.CentralSimple
open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

attribute [local instance] divisionAlgebraComparisonIsAffine divisionAlgebraComparisonSmooth

set_option hygiene false in
/-- The `GL_n` group scheme over `F`, for the bound variables `F` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `F` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

/-- Full `L²` simple trace comparison between `G = GL_n` and `G' = Aˣ`, where `A` is a central
division algebra of dimension `n²` over a number field `F`. The split test `f` is a finite
sum of `adelicTestTensor` functions. For each summand the finite factor has zero integrals over
all positive two-block unipotent subgroups at a finite place of its own, after every left and
right translation. At a common finite place every point of the support of every summand is
regular elliptic. The division-algebra test `f'` satisfies `IsAdelicTestFunction`.

The canonical average `f'¹` vanishes on the norm-one adelic conjugates of rational points
whose reduced characteristic polynomial is inseparable. At rational points with the same
characteristic polynomial and regular ellipticity on the split side the orbital integrals
of the canonical averages agree, for compatible measures giving equal covolumes to the
rational centralizers. The orbital integrals of the split average vanish at rational regular
elliptic points whose characteristic polynomial does not occur in `A`.

Then both tests are integrable and the two canonical integrated actions on the full
quotient `L²` spaces are trace class with equal traces. -/
def DivisionAlgebraCuspidalSimpleTraceComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A : Type) [DivisionRing A] [Algebra F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] (n : ℕ),
    Module.finrank F A = n ^ 2 →
    ∀ (hD : IsConnectedReductive Gₐ) (hG : IsConnectedReductive GLₙ)
      (m : ℕ) (a : Fin m → ArchimedeanGL.SmoothCompactKernel F n)
      (b : Fin m → CompactFiniteGLTest F n) (w : Fin m → Langlands.Global.FinitePlace F),
      (∀ j (p q : ℕ) (hpq : p + q = n), 0 < p → 0 < q →
        letI : MeasurableSpace (Matrix (Fin p) (Fin q) (FiniteCompletion F (w j))) := borel _
        ∀ ν : Measure (Matrix (Fin p) (Fin q) (FiniteCompletion F (w j))), ν.IsAddHaarMeasure →
          ∀ x y : FiniteAdelicGL F n,
            ∫ Z, (b j).val (x * FiniteAdelicGL.localInclusion F n (w j) (blockUnipotent hpq Z) * y)
              ∂ν = 0) →
    ∀ v : Langlands.Global.FinitePlace F,
      (∀ j, ∀ g ∈ tsupport (adelicTestTensor F n (a j) (b j)),
        IsRegularElliptic (FiniteAdelicGL.localProjection F n v (AdelicGL.finite F n g))) →
    ∀ f' : AdelicGroupPoints F Gₐ → ℂ, IsAdelicTestFunction F Gₐ f' →
    let f : AdelicGroupPoints F GLₙ → ℂ := fun g =>
      ∑ j, adelicTestTensor F n (a j) (b j) (GeneralLinearGroupPoints.adelicHomeomorph F n g)
    let f'One : normOneSubgroup F Gₐ → ℂ := canonicalNormOneAverage F Gₐ hD f'
    let fOne : normOneSubgroup F GLₙ → ℂ := canonicalNormOneAverage F GLₙ hG f
    let P : RationalGroupPoints F GLₙ → Polynomial F := fun r =>
      ((GeneralLinearGroupPoints.rationalEquiv F n r : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F).charpoly
    let P' : RationalGroupPoints F Gₐ → Polynomial F := fun r' =>
      reducedCharpoly F A (finiteAlgebraRationalUnit r' : A)
    (∀ r' : RationalGroupPoints F Gₐ, ¬ (P' r').Separable →
      ∀ x : normOneSubgroup F Gₐ, f'One (x⁻¹ * rationalNormOne F Gₐ r' * x) = 0) →
    (∀ (r : RationalGroupPoints F GLₙ) (r' : RationalGroupPoints F Gₐ),
      IsRegularElliptic (GeneralLinearGroupPoints.rationalEquiv F n r) → P r = P' r' →
      let q : normOneSubgroup F GLₙ := rationalNormOne F GLₙ r
      let q' : normOneSubgroup F Gₐ := rationalNormOne F Gₐ r'
      ∀ [MeasurableSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))]
        [BorelSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))]
        [MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup F GLₙ).subgroupOf
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q)))]
        [BorelSpace (LeftQuotient ((rationalNormOneSubgroup F GLₙ).subgroupOf
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q)))]
        [MeasurableSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q'))]
        [BorelSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q'))]
        [MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup F Gₐ).subgroupOf
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q')))]
        [BorelSpace (LeftQuotient ((rationalNormOneSubgroup F Gₐ).subgroupOf
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q')))]
        (μC : Measure (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))
        [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
        (μD : Measure (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q'))
        [μD.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μD] [μD.IsOpenPosMeasure]
        (νC : Measure (LeftQuotient
          (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q)))
        (νR : Measure (LeftQuotient ((rationalNormOneSubgroup F GLₙ).subgroupOf
          (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))))
        (νD : Measure (LeftQuotient
          (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q')))
        (νRD : Measure (LeftQuotient ((rationalNormOneSubgroup F Gₐ).subgroupOf
          (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q')))),
        IsCompatible (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q)
          (Measure.haar : Measure (normOneSubgroup F GLₙ)) μC νC →
        IsCompatible ((rationalNormOneSubgroup F GLₙ).subgroupOf
          (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q)) μC Measure.count νR →
        IsCompatible (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q')
          (Measure.haar : Measure (normOneSubgroup F Gₐ)) μD νD →
        IsCompatible ((rationalNormOneSubgroup F Gₐ).subgroupOf
          (twistedCentralizer (MonoidHom.id (normOneSubgroup F Gₐ)) q')) μD Measure.count νRD →
        νR Set.univ = νRD Set.univ →
        orbitalIntegral q νC fOne = orbitalIntegral q' νD f'One) →
    (∀ r : RationalGroupPoints F GLₙ,
      IsRegularElliptic (GeneralLinearGroupPoints.rationalEquiv F n r) →
      (∀ a : A, reducedCharpoly F A a ≠ P r) →
      let q : normOneSubgroup F GLₙ := rationalNormOne F GLₙ r
      ∀ [MeasurableSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))]
        [BorelSpace (LeftQuotient
            (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))]
        (μC : Measure (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))
        [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
        (νC : Measure (LeftQuotient
          (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q))),
        IsCompatible (twistedCentralizer (MonoidHom.id (normOneSubgroup F GLₙ)) q)
          (Measure.haar : Measure (normOneSubgroup F GLₙ)) μC νC →
        orbitalIntegral q νC fOne = 0) →
    ∃ (hf' : Integrable f' (Measure.haar : Measure (AdelicGroupPoints F Gₐ)))
      (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F GLₙ))),
      IsTraceClass (canonicalIntegratedAction F Gₐ hD f' hf') ∧
      IsTraceClass (canonicalIntegratedAction F GLₙ hG f hf) ∧
      operatorTrace (canonicalIntegratedAction F Gₐ hD f' hf') =
        operatorTrace (canonicalIntegratedAction F GLₙ hG f hf)

end Langlands.TraceFormula
