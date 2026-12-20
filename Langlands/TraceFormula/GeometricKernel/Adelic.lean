import Langlands.TraceFormula.GeometricKernel.Basic
import Langlands.TraceFormula.TwistedParabolic.Based
import Langlands.TraceFormula.TwistedParabolic.Cutoff
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicWeilPointTransport
import Langlands.Global.AdelicSubgroupHaarMeasure

/-! # Adelic realization of the geometric kernel in the base point chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G

/-- Rational image of the standard parabolic. -/
def parabolic (J : Set (characterLattice T)) : Subgroup A :=
  (rationalSubgroup F _).map (AdelicGroupPoints.map F _ G (Standard.parabolicHom i ν J)).toMonoidHom

/-- Rational image of the standard Levi. -/
def levi (J : Set (characterLattice T)) : Subgroup A :=
  (rationalSubgroup F _).map (AdelicGroupPoints.map F _ G (Standard.leviHom i ν J)).toMonoidHom

/-- Image of the represented unipotent radical. -/
abbrev radical (J : Set (characterLattice T)) :=
  SubgroupFunctor.range (Standard.unipotentHom i ν J)

/-- Full adelic unipotent radical. -/
abbrev unipotent (J : Set (characterLattice T)) : Subgroup A :=
  AdelicSubgroupPoints.adelicPoints F G (radical i ν J)

/-- The rational lattice in the radical. -/
abbrev lattice (J : Set (characterLattice T)) : Subgroup (unipotent i ν J) :=
  AdelicSubgroupPoints.rationalSubgroup F G (radical i ν J)

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

/-- Integration over the full positive split centre of the ambient group. -/
def average (f : A → ℂ) : A → ℂ :=
  centralAverage (RestrictionSplitCentre.canonicalSubgroup F G)
    (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) f

/-- Parabolic kernel selected by `s` in left coordinates, with `θ` the
algebraic adjoint action of the rational base point. -/
def kernel (J : Set (characterLattice T)) (θ : G ≅ G) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) : A → A → ℂ :=
  haveI : IsClosed (unipotent i ν J : Set A) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)
  parabolicKernel (parabolic i ν J) (unipotent i ν J) (lattice i ν J)
    (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (radical i ν J))
    (adelicPointsIso F θ).toMulEquiv ω (average hG f) s

/-- Levi expression for the full kernel with the corresponding normalized Haar. -/
def unfolded (J : Set (characterLattice T)) (θ : G ≅ G) (ω : A →* Circle)
    (f : A → ℂ) : A → A → ℂ :=
  haveI : IsClosed (unipotent i ν J : Set A) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)
  leviKernel (levi i ν J) (unipotent i ν J)
    (AdelicSubgroupPoints.normalizedHaarMeasure F G (radical i ν J))
    (adelicPointsIso F θ).toMulEquiv ω (average hG f)

variable {i ν} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

/-- The signed geometric sum for `s`, including the orbit dual-cone cutoff. -/
def diagonal (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) : A → ℂ :=
  letI := indices hG hi b.perm
  modifiedDiagonal Γ (fun I => parabolic i ν (roots b.perm I)) (exponent b.perm)
    (fun I x => (tauHat hG hi D b.perm I (height hi hK hρ x - p) : ℂ))
    (fun I => kernel i ν hG (roots b.perm I) θ ω f s)

/-- Evaluation of the geometric diagonal on the canonical quotient
using the chosen representative. -/
def quotientDiagonal (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (q : RestrictionSplitCentre.CanonicalQuotient F G) : ℂ :=
  diagonal hG hi D b hK hρ p ω f s (q.out : A)

end Langlands.TraceFormula.GeometricKernel.Adelic
