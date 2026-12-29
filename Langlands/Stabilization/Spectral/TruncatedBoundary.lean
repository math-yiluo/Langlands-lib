import Langlands.Global.AdelicLeadingCuspidalComponents
import Langlands.Global.ArthurTruncation
import Langlands.Global.AdelicIwasawaStatement

/-! # The norm-one Levi boundary after relative truncation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Spectral

/-- For sufficiently positive truncation parameters in the Levi roots, the truncated
boundary is bounded and square integrable. Cuspidality along the parabolic makes
truncation act as the identity. -/
def TruncatedBoundaryStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    (D : RelativeRootReflectionData fam.i)
    {K : Subgroup (AdelicGroupPoints F G)} (hmax : IsMaximalCompactSubgroup F G K)
    (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
    (_hKP : IsIwasawaCompact (fam.p J) K)
    (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (_hrho : IsClosedSubgroup rho),
    ∃ c : ℝ, ∀ (SR : Finset (characterLattice fam.T)), (SR : Set _) = J.val →
      ∀ Tp : V fam.T, (∀ β ∈ J.val, c < eval fam.T β Tp) →
      ∀ φ : AdelicGroupPoints F G → ℂ,
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J φ →
        let ψ := relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
        let j := AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)
        let R := fun y : normOneSubgroup F (fam.M J) × K => ψ (j y.1.val * y.2.val)
        let dm := (Measure.haar : Measure (normOneSubgroup F (fam.M J))).restrict
          (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F (fam.M J))
            (isDiscrete_rationalNormOneSubgroup F (fam.M J)))
        let dk := compactHaarProbability F G K hmax.1
        Measurable R ∧ (∃ B : ℝ, ∀ y, ‖R y‖ ≤ B) ∧ MemLp R 2 (dm.prod dk) ∧
          (fam.IsCuspidalAlong J φ → ψ = φ)

end Langlands.Stabilization.Spectral
