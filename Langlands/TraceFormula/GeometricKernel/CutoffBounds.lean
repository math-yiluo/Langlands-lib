import Langlands.TraceFormula.TwistedParabolic.Cutoff
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-! # Bounds for the twisted dual cone on rational translates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicGroupPoints
  Global.ArthurParabolicSpaces Global.ArthurTruncation TwistedParabolic

/-- The twisted strict cutoff is measurable, invariant under the positive
split centre, bounded by one, and supported on only finitely many rational
cosets on each compact set. -/
def CutoffBoundsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ)
      (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (p : V T),
    let A := AdelicGroupPoints F G
    let Z := RestrictionSplitCentre.canonicalSubgroup F G
    let cut := fun x : A => (tauHat hG hi D σ I (height hi hK hρ x - p) : ℂ)
    Measurable cut ∧ (∀ x, ‖cut x‖ ≤ 1) ∧
    (∀ z ∈ Z, ∀ x, cut (z * x) = cut x) ∧
    ∀ C : Set A, IsCompact C →
      {c : Cosets σ I | ∃ x ∈ C, cut ((c.out : rationalSubgroup F G).val * x) ≠ 0}.Finite

end Langlands.TraceFormula.GeometricKernel
