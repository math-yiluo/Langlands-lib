import Langlands.TraceFormula.GeometricKernel.Adelic

/-! # Rational decomposition and normalizers for the geometric kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global Global.AdelicGroupPoints Global.ArthurTruncation TwistedParabolic

/-- The hypotheses on the parabolic, Levi and radical in descent and
unfolding, at every index fixed by the based automorphism. -/
def StructureStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left],
    IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ (θ : G ≅ G) (b : BasedAction i ν θ), b.Transports → ∀ I : Index b.perm,
    let J := roots b.perm I
    let U := Standard.unipotentScheme i ν J
    let P := parabolic i ν J
    let M := levi i ν J
    let N := unipotent i ν J
    let Λ := lattice i ν J
    let Z := RestrictionSplitCentre.canonicalSubgroup F G
    let τ := adelicPointsIso F θ
    Smooth U.X.hom ∧ ConnectedSpace U.X.left ∧ IsUnipotent U ∧
    P ≤ rationalSubgroup F G ∧ (∀ r : Λ, r.val.val ∈ P) ∧
    (∀ t ∈ P, ∀ n ∈ N, t * n * t⁻¹ ∈ N) ∧
    (∀ t ∈ P, ∀ r : Λ, ∃ r' : Λ, r'.val.val = t * r.val.val * t⁻¹) ∧
    (∀ p, τ p ∈ P ↔ p ∈ P) ∧ (∀ z, τ z ∈ Z ↔ z ∈ Z) ∧
    (∃ e : M × Λ ≃ P, ∀ m r, (e (m, r)).val = m.val * r.val.val) ∧
    ∀ m : M, ∃ a : N ≃ₜ* N, (∀ n : N, (a n).val = m.val * τ n.val * m.val⁻¹) ∧
      ∀ n, n ∈ Λ ↔ a n ∈ Λ

end Langlands.TraceFormula.GeometricKernel.Adelic
