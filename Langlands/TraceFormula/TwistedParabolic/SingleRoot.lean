import Langlands.TraceFormula.TwistedParabolic.Based
import Langlands.TraceFormula.TwistedParabolic.Cutoff

/-! # The twisted standard data of a group with a single simple root -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace

/-- The twisted data of a group whose only simple root is `α`: the standard parabolic of all
simple roots is the whole group, the identity fixes the minimal pair and restricts to the
torus, and for every based action of every automorphism the permutation is trivial, there is a
single orbit, the index has the two members `∅` and `univ` with signs `-1` and `1`, and the
twisted cutoff of `∅` is the ordinary `τ̂` of the minimal parabolic. -/
def SingleRootTable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T) (α : characterLattice T) : Prop :=
  simpleRelativeRoots i ν = {α} ∧
  standardParabolic i ν {α} = ⊤ ∧
  FixesPair i ν (Iso.refl G) ∧ Nonempty (BasedAction i ν (Iso.refl G)) ∧
  ∀ (θ : G ≅ G) (b : BasedAction i ν θ),
    b.perm = 1 ∧ Nat.card (Orbit b.perm) = 1 ∧
    (∀ I : Index b.perm, I = ∅ ∨ I = Set.univ) ∧
    roots b.perm ∅ = ∅ ∧ roots b.perm Set.univ = {α} ∧
    exponent b.perm ∅ = 1 ∧ exponent b.perm Set.univ = 0 ∧
    (-1 : ℤ) ^ exponent b.perm ∅ = -1 ∧ (-1 : ℤ) ^ exponent b.perm Set.univ = 1 ∧
    ∀ (D : RelativeRootReflectionData i) (v : V T),
      tauHat hG hi D b.perm ∅ v =
        (if 0 < ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) α v then 1 else 0) ∧
      tauHat hG hi D b.perm ∅ v =
        ArthurRelative.tauHat hG hi ν D ∅ (simpleRelativeRoots i ν) v ∧
      tauHat hG hi D b.perm Set.univ v = 1

end Langlands.TraceFormula.TwistedParabolic
