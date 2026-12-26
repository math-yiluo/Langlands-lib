import Langlands.Stabilization.TwistedElliptic.AdelicCosets

/-! # Torsors under connected reductive groups over the geometric adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The test scheme `Spec (F̄ ⊗_F 𝔸_F)` for geometric adelic points. -/
abbrev geomAdelicSpec (F : Type u) [Field F] [NumberField F] :=
  (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F)))

variable {F : Type u} [Field F] [NumberField F] {A H : GroupScheme (Spec (CommRingCat.of F))}

/-- A left coset of the subgroup `a : A ⟶ H` over the geometric adeles, given by its local
representatives: for every `U → Spec (F̄ ⊗ 𝔸)` the set of points of `H` over `U` lying in the
coset. The sets pull back, membership descends along faithfully flat maps locally of finite
presentation, a representative exists on such a cover, and two points over the same `U` with
one a representative are both representatives exactly when they differ on the left by a point
of `A`. -/
structure GeomAdelicCoset (a : A ⟶ H) where
  sections : ∀ (U : Over (Spec (CommRingCat.of F))), (U ⟶ geomAdelicSpec F) → Set (U ⟶ H.X)
  localSection : ∃ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ geomAdelicSpec F),
    Flat u.left ∧ Surjective u.left ∧ LocallyOfFinitePresentation u.left ∧
    (sections U u).Nonempty
  pull : ∀ {U V} (u : U ⟶ geomAdelicSpec F) (b : V ⟶ U) (x : U ⟶ H.X),
    x ∈ sections U u → b ≫ x ∈ sections V (b ≫ u)
  descend : ∀ {U V} (u : U ⟶ geomAdelicSpec F) (b : V ⟶ U) (x : U ⟶ H.X),
    Flat b.left → Surjective b.left → LocallyOfFinitePresentation b.left →
    b ≫ x ∈ sections V (b ≫ u) → x ∈ sections U u
  coset : ∀ {U} (u : U ⟶ geomAdelicSpec F) (x y : U ⟶ H.X), x ∈ sections U u →
    (y ∈ sections U u ↔ y * x⁻¹ ∈ (SubgroupFunctor.range a).carrier U)

/-- Torsors under a connected reductive group over a number field are trivial over the
geometric adeles `F̄ ⊗_F 𝔸_F`: every left coset of a closed subgroup `A ⊆ H` with `A`
connected reductive, given by local representatives over `F̄ ⊗_F 𝔸_F`, has a representative
over `F̄ ⊗_F 𝔸_F` itself. -/
def GeomAdelicTorsorStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A H : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive A → ∀ {a : A ⟶ H}, IsClosedSubgroup a →
    ∀ c : GeomAdelicCoset a, (c.sections (geomAdelicSpec F) (𝟙 _)).Nonempty

end Langlands.Stabilization.TwistedElliptic
