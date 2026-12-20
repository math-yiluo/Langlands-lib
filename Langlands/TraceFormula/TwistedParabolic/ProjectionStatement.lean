import Langlands.TraceFormula.TwistedParabolic.Character
import Langlands.TraceFormula.TwistedParabolic.Cutoff

/-! # The orbit projection onto the fixed relative space -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace

/-- The coordinate projection is the canonical relative projection. The complementary
orbit count is the dimension of the fixed relative subspace in the minimal space. -/
def ProjectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    Nonempty (RelativeRootReflectionData i) ∧
    ∀ (D : RelativeRootReflectionData i) (θ : G ≅ G) (b : BasedAction i ν θ),
    (θ = Iso.refl G → b.perm = 1 ∧ b.fixedTorus = ⊤) ∧
    ∀ I : Index b.perm,
    let J := roots b.perm I
    let Δ := simpleRelativeRoots i ν
    let W := b.fixedRelative D J Δ
    let L := project hG hi D b.perm I
    (∀ K : Set (characterLattice T), J ⊆ K → K ⊆ Δ → b.image K = K →
      Disjoint (b.fixedA K) (b.fixedRelative D J K) ∧
      b.fixedA K ⊔ b.fixedRelative D J K = b.fixedA J) ∧
    Module.finrank ℝ W = exponent b.perm I ∧
    Function.Bijective (L.domRestrict W) ∧
    LinearMap.ker L = ArthurRelative.corootSubspace D J ⊔ ArthurRelative.aSpace T Δ ⊔
      LinearMap.range (LinearMap.id - cocharacterMapReal b.torus.hom) ∧
    ∀ v : V T, ∀ w ∈ W, L w = L v →
      (∀ a : Δ, a.val ∉ J → ArthurRelative.weight hG hi ν D Δ a.val w =
        orbitWeight hG hi D b.perm (orbit b.perm a) v) ∧
      tauHat hG hi D b.perm I v = ArthurRelative.tauHat hG hi ν D J Δ w ∧
      (v ∈ b.fixedTorus → w = ArthurRelative.levelProjection hG hi ν D J v -
        ArthurRelative.levelProjection hG hi ν D Δ v)

end Langlands.TraceFormula.TwistedParabolic
