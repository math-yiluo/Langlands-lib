import Langlands.TraceFormula.TwistedDiscrete.ProjectedWalls
import Langlands.Global.AdelicCharacterLog
import Langlands.GroupScheme.Rational.ParabolicGallery
import Langlands.GroupScheme.Rational.SubgroupRelativeRoots
import Langlands.GroupScheme.Rational.RootReflectionAssembly
import Langlands.GroupScheme.Rational.StandardParabolic
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel

/-! Ordinary parabolic chambers and the projected simple coroot convention. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open GroupScheme GroupScheme.RelativeRoot Global.AdelicGroupPoints

namespace OrdinaryCoroots

variable {F : Type} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : M ⟶ G) (a : A.toGrp ⟶ M)

/-- Images of rational parabolics with exactly the specified embedded Levi. -/
abbrev Par := {P : SubgroupFunctor G // IsRationalParabolicWithLevi j P}

variable [IsAffineHom G.X.hom]

/-- Membership in the shortest-root system on the split component of `M`. -/
def Reduced (α : characterLattice A) : Prop :=
  α ∈ relativeRoots (a ≫ j) ∧ ∀ β ∈ relativeRoots (a ≫ j), ∀ m n : ℕ,
    0 < m → 0 < n → m • α = n • β → n ≤ m

/-- The positive reduced labels at the base parabolic. -/
abbrev Labels (P : Par j) := {α : characterLattice A //
  Reduced j a α ∧ α ∈ subgroupRelativeRoots (a ≫ j) P.val}

/-- Nonzero weights on the parabolic detect positivity because the Levi acts
trivially on its split component by conjugation. -/
def positive (P Q : Par j) (α : Labels j a P) : Prop :=
  α.val ∈ subgroupRelativeRoots (a ≫ j) Q.val

/-- Project a simple coroot from a minimal chamber refining a parabolic with Levi `M`.
The projection is specified on all rational characters of `M`. -/
def IsCoroot (α : characterLattice A) (v : RealCharacterDual F M) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ M) (f : A ⟶ T)
    (_ : CommGroupScheme.groupHom f ≫ i = a) (_ : IsMaximalSplitTorus (i ≫ j))
    (_u : Mono (i ≫ j).hom.hom.left) (D : RelativeRootReflectionData (i ≫ j))
    (ν : cocharacterLattice T) (_ : IsGenericCocharacter (i ≫ j) ν)
    (Q : Par j) (_ : standardParabolic (i ≫ j) ν ∅ ≤ Q.val)
    (β : relativeRoots (i ≫ j)), β.val ∈ simpleRelativeRoots (i ≫ j) ν ∧
    f ≫ β.val = α ∧
    ∀ χ : rationalCharacters M, v χ = (latticePairing T (torusCharacterRestrict i χ) (D.coroot β) : ℝ)

end OrdinaryCoroots

open OrdinaryCoroots

/-- Rational parabolics realize the ordinary arrangement and each selected adjacency
is a rational rank-one wall. -/
def OrdinaryCorootChambersStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (A : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : M ⟶ G) (a : A.toGrp ⟶ M) (P : Par j), IsConnectedReductive G → IsSplitComponent a →
    Finite (Par j) ∧ Finite (Labels j a P) ∧
    (∃ v : Labels j a P → RealCharacterDual F M, ∀ α, IsCoroot j a α.val (v α)) ∧
    (∀ v : Labels j a P → RealCharacterDual F M, (∀ α, IsCoroot j a α.val (v α)) →
      ProjectedWalls.Chambers v (positive j a P) P) ∧
    ∀ α Q R, ProjectedWalls.Adjacent (positive j a P) α Q R → IsRationalRankOneWall j Q.val R.val

end Langlands.TraceFormula.TwistedDiscrete
