import Langlands.Stabilization.TwistedElliptic.GeometricCharacter

/-! # Enlarging the splitting field of the Tate cochain -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global

universe u

/-- Let `F ⊆ E ⊆ E' ⊆ F̄` be finite Galois extensions of a number field `F` with `U` split
by `E`. For a norm-zero cocharacter `x` over `E`, lifts `b`, `b'` of cocycles representing
the normalized fundamental classes of `E/F` and `E'/F`, the inflated Tate cochain of `x`
over `E` and the inflated Tate cochain of the extension of `x` to `E'` are cohomologous
cocycles of `Gal(F̄/F)` with values in the adelic classes of `U`. -/
def TateCochainEnlargeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (E : Type u) [Field E] [NumberField E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
    [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E] [Fintype Gal(E/F)]
    (E' : Type u) [Field E'] [NumberField E'] [Algebra F E'] [Algebra E' (AlgebraicClosure F)]
    [IsScalarTower F E' (AlgebraicClosure F)] [IsGalois F E'] [Fintype Gal(E'/F)]
    [Algebra E E'] [IsScalarTower F E E'] [IsScalarTower E E' (AlgebraicClosure F)],
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp →
    ∀ (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
      (a : RelativeIdeleCocycle F E) (b : Gal(E/F) × Gal(E/F) → Ideles E)
      (a' : RelativeIdeleCocycle F E') (b' : Gal(E'/F) × Gal(E'/F) → Ideles E'),
      (∑ g : Gal(E/F), cocharacterLattice.galoisRepresentation F E U g x) = 0 →
      a.cohomologyClass = fundamentalClasses F E → (∀ p, QuotientGroup.mk (b p) = a p) →
      a'.cohomologyClass = fundamentalClasses F E' → (∀ p, QuotientGroup.mk (b' p) = a' p) →
      ∃ m : Classes U, ∀ σ : Gal F,
        tateCochain U E' (cocharacterLattice.towerExtension F E E' U x) b'
            (σ.restrictNormal E') =
          m⁻¹ * tateCochain U E x b (σ.restrictNormal E) * σ • m

end Langlands.Stabilization.TwistedElliptic.Adelic
