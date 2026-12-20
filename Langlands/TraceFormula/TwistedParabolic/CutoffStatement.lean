import Langlands.TraceFormula.TwistedParabolic.Cutoff

/-! # Descent and the ordinary specialization of the twisted cutoff -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicGroupPoints
  Global.ArthurParabolicSpaces Global.ArthurTruncation

/-- Representative independence of the projection and the strict cutoff, and comparison with
Arthur's ordinary indices, powers of `-1` and strict dual cone. -/
def CutoffStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ D : RelativeRootReflectionData i,
    (∀ (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ)
      (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K),
      ∃ hρ : Function.Bijective (restrictToTorus F i ν ∅),
      ∀ (p : V T) (x : AdelicGroupPoints F G) (r : rationalSubgroup F G),
      projectedHeight hG hi D σ hK hρ I p x (Quotient.mk _ r) =
        project hG hi D σ I (height hi hK hρ (r.val * x) - p) ∧
      cutoff hG hi D σ hK hρ I p x (Quotient.mk _ r) =
        tauHat hG hi D σ I (height hi hK hρ (r.val * x) - p)) ∧
    (let σ : Equiv.Perm (simpleRelativeRoots i ν) := 1
     ∃ e : Index σ ≃ ↥((simpleFinset ν hG hi).powerset),
       ∀ I : Index σ, (↑(e I).val : Set (characterLattice T)) = roots σ I ∧
       exponent σ I = (simpleFinset ν hG hi).card - (e I).val.card ∧
       ∀ v : V T, tauHat hG hi D σ I v =
         ArthurRelative.tauHat hG hi ν D (roots σ I) (simpleRelativeRoots i ν) v)

end Langlands.TraceFormula.TwistedParabolic
