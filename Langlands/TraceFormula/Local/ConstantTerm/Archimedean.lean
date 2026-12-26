import Langlands.TraceFormula.Local.ConstantTerm.Basic
import Langlands.Endoscopy.Transfer.ArchimedeanMatching
import Langlands.GroupScheme.Rational.LeviSubgroup

/-! # Archimedean parabolic coordinates and discriminants -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean Langlands.GroupScheme
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean

universe u

/-- An archimedean twisted Levi with an algebraic Levi decomposition, the action on the
radical, and a compact subgroup giving Iwasawa factorization on rational points. -/
structure ArchLevi {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] (α : G ≅ G) (β : M ≅ M) where
  P : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  [affineU : IsAffineHom U.X.hom]
  [finiteU : LocallyOfFiniteType U.X.hom]
  incl : P ⟶ G
  levi : M ⟶ P
  radical : U ⟶ P
  parabolic : IsParabolicSubgroup incl
  rational : IsRationalLeviSubgroup levi
  unipotent : LeviSubgroup.IsGeometricUnipotentRadical radical
  decomposition : IsIso (subgroupMultiplication levi radical)
  z : rationalPoints G
  twist : β.hom ≫ levi ≫ incl = (levi ≫ incl) ≫ (adjointAt α z).hom
  action : rationalPoints M → (U ≅ U)
  square : ∀ m, (action m).hom ≫ radical ≫ incl =
    (radical ≫ incl) ≫ (adjointAt α (rationalPoints.map (levi ≫ incl) m * z)).hom
  K : Subgroup (rationalPoints G)
  compact : IsCompact (K : Set (rationalPoints G))
  factor : ∀ g : rationalPoints G, ∃ m : rationalPoints M, ∃ u : rationalPoints U,
    ∃ k ∈ K, g = rationalPoints.map (levi ≫ incl) m * rationalPoints.map (radical ≫ incl) u * k

attribute [instance] ArchLevi.affineU ArchLevi.finiteU

namespace ArchLevi

variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : ArchLevi α β)

/-- The inclusion of groups on rational points. -/
def i := rationalPoints.map (L.levi ≫ L.incl)

/-- The twisted inclusion in the chosen rational coordinates. -/
def j (m : rationalPoints M) := L.i m * L.z

/-- The determinant of the radical action in Haar normalization. -/
def modulus (m : rationalPoints M) : ℝ≥0 :=
  Real.toNNReal (absF (LinearMap.det (Lie.targetMapLinear (L.action m).hom F)))

/-- The absolute determinant of `1 - Ad(j(m))⁻¹` on the radical Lie algebra. -/
def jac (m : rationalPoints M) : ℝ≥0 :=
  Real.toNNReal (absF (LinearMap.det (LinearMap.id - Lie.targetMapLinear (L.action m).inv F)))

end ArchLevi

/-- Analytic chart with exactly the specified groups, inclusions and compact factor. -/
def ArchRealizes {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : ArchLevi α β)
    (P : LeviChart (rationalTwist α) (rationalTwist β)) : Prop :=
  (∀ m, P.i m = L.i m) ∧ P.j = L.j ∧
    P.U = (rationalPoints.map (L.radical ≫ L.incl)).range ∧ P.K = L.K

/-- The algebraic coordinates give an analytic Levi chart. Its Haar modulus is the absolute
Lie determinant. At common strongly regular points the commutator has the stated Jacobian
and the discriminants satisfy the normalization identity. -/
def ArchFactorsStatement : Prop :=
  ∀ {F : Type u} [RCLike F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M), IsConnectedReductive G → IsConnectedReductive M →
    FiniteGeometricOuterOrder α → FiniteGeometricOuterOrder β → ∀ L : ArchLevi α β,
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_locallyCompactSpace F G
    (∃ P, ArchRealizes L P) ∧
    ∀ P, ArchRealizes L P →
      (∀ y, P.modulus y = L.modulus y) ∧
      ∀ (p : Regular β) (q : Regular α), L.j p.val = q.val →
        P.Jacobian p.val (L.jac p.val) ∧
        targetRoot q = targetRoot p * Real.sqrt (L.modulus p.val : ℝ) * (L.jac p.val : ℝ)

end Langlands.TraceFormula.Local.ConstantTerm
