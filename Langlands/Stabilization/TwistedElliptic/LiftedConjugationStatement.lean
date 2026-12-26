import Langlands.Stabilization.TwistedElliptic.ObstructionClass

/-! # Lifted conjugation on simply connected covers over the geometric adeles

Labesse, *Stable twisted trace formula: elliptic terms*, I.1–I.2 and IV.1–IV.2;
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §1.2.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

/-- Lifted conjugation through `ρ` modulo `Z` defines an action of the subgroup `K` of
geometric adelic points: for `h ∈ K` the relation `LiftedConjugation ρ Z h` is the graph of
a group endomorphism of `C(F̄ ⊗ 𝔸)`, these endomorphisms compose like `h`, conjugation by
`X` is the one attached to `h = ρ(X)`, and the relation commutes with the Galois action. -/
def LiftedConjugation.IsAction {F : Type u} [Field F] [NumberField F]
    {C H : GroupScheme (Spec (CommRingCat.of F))}
    (ρ : C ⟶ H) (Z : SubgroupFunctor H) (K : Subgroup (WidePoints H)) : Prop :=
  (∀ h ∈ K, ∀ x : WidePoints C, ∃! y : WidePoints C, LiftedConjugation ρ Z h x y) ∧
  (∀ h ∈ K, ∀ x x' y y' : WidePoints C,
    LiftedConjugation ρ Z h x y → LiftedConjugation ρ Z h x' y' →
      LiftedConjugation ρ Z h (x * x') (y * y')) ∧
  (∀ h ∈ K, ∀ h' ∈ K, ∀ x y y' : WidePoints C,
    LiftedConjugation ρ Z h' x y → LiftedConjugation ρ Z h y y' →
      LiftedConjugation ρ Z (h * h') x y') ∧
  (∀ X x : WidePoints C, LiftedConjugation ρ Z (wideMap ρ X) x (X * x * X⁻¹)) ∧
  (∀ σ : Gal F, ∀ h ∈ K, ∀ x y : WidePoints C, LiftedConjugation ρ Z h x y →
    LiftedConjugation ρ Z (action H σ h) (action C σ x) (action C σ y))

/-- Existence, uniqueness and the conjugation laws of lifted conjugation over the geometric
adeles, in three forms.

1. A connected reductive closed subgroup `a : A ⟶ H` with the simply connected cover
   `π : C ⟶ D` of its derived subgroup `d : D ⟶ A`: points of `A` act through
   `π ≫ d ≫ a` modulo the centralizer of `A`.
2. A central enlargement: `j : G ⟶ H` closed, `z : Z ⟶ H` central, with multiplication
   `Z × G ⟶ H` flat, surjective and locally of finite presentation: all points of `H` act on
   the simply connected cover of the derived subgroup of `G` modulo the center of `H`.
3. The stable form: `i : I ⟶ G` closed, `G` centrally enlarged to `H` by a torus `Z`, and a
   connected reductive closed `a : A ⟶ H` containing `Z` with `j⁻¹(A) = I`: points of `A`
   act on the simply connected cover `CI` of the derived subgroup of `I°`, mapped to `H`
   through any `ℓ : CI ⟶ CG` lifting `I° ⟶ G` to simply connected covers, modulo the
   centralizer of `A`. -/
def LiftedConjugationStatement : Prop :=
  (∀ {F : Type u} [Field F] [NumberField F]
      {A H D C : GroupScheme (Spec (CommRingCat.of F))}
      (a : A ⟶ H) (d : D ⟶ A) (π : C ⟶ D),
      IsClosedSubgroup a → IsSimplyConnectedDerivedCover d π →
        LiftedConjugation.IsAction (π ≫ d ≫ a) (SubgroupFunctor.range a).centralizer
          (wideMap a).range) ∧
  (∀ {F : Type u} [Field F] [NumberField F]
      {G H Z D C : GroupScheme (Spec (CommRingCat.of F))}
      (j : G ⟶ H) (z : Z ⟶ H) (d : D ⟶ G) (π : C ⟶ D),
      IsSimplyConnectedDerivedCover d π → IsClosedSubgroup j →
      SubgroupFunctor.range z ≤ center H →
      Flat (subgroupMultiplication z j).left →
      Surjective (subgroupMultiplication z j).left →
      LocallyOfFinitePresentation (subgroupMultiplication z j).left →
        LiftedConjugation.IsAction (π ≫ d ≫ j) (center H) ⊤) ∧
  (∀ {F : Type u} [Field F] [NumberField F]
      {I G H A Z DI CI DG CG : GroupScheme (Spec (CommRingCat.of F))}
      [Smooth I.X.hom] [IsAffineHom I.X.hom]
      (i : I ⟶ G) (j : G ⟶ H) (z : Z ⟶ H) (a : A ⟶ H)
      (dI : DI ⟶ identityComponent I) (πI : CI ⟶ DI) (dG : DG ⟶ G) (πG : CG ⟶ DG)
      (ℓ : CI ⟶ CG),
      IsSimplyConnectedDerivedCover dI πI →
      ℓ ≫ πG ≫ dG = πI ≫ dI ≫ identityComponentι I ≫ i →
      IsClosedSubgroup i → IsClosedSubgroup j → IsTorus Z →
      SubgroupFunctor.range z ≤ center H →
      Flat (subgroupMultiplication z j).left →
      Surjective (subgroupMultiplication z j).left →
      LocallyOfFinitePresentation (subgroupMultiplication z j).left →
      IsConnectedReductive A → IsClosedSubgroup a →
      SubgroupFunctor.range z ≤ SubgroupFunctor.range a →
      (SubgroupFunctor.range a).comap j = SubgroupFunctor.range i →
        LiftedConjugation.IsAction (ℓ ≫ πG ≫ dG ≫ j) (SubgroupFunctor.range a).centralizer
          (wideMap a).range)

end Langlands.Stabilization.TwistedElliptic
