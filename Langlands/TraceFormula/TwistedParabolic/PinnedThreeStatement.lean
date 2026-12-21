import Langlands.TraceFormula.TwistedParabolic.Based
import Langlands.TraceFormula.TwistedParabolic.Cutoff
import Langlands.Endoscopy.Truncation.PinnedBlocks
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.GroupScheme.Rational.GeneralLinearProof
import Langlands.GroupScheme.Rational.GeneralLinearIndexing

/-! # Twisted standard parabolics, signs and cutoffs on pinned GL₃ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace

/-- Split `GL₃` with a pinned involution: it fixes the minimal pair, the stable standard
parabolics are the minimal one and the whole group, the two maximal standard parabolics are
exchanged, every based action exchanges the two simple roots, so there is a single orbit with
signs `-1` and `1` instead of the two orbits of the identity, and the twisted cutoff of `∅`
tests the sum of the two fundamental weights. -/
def PinnedThreeStatement : Prop :=
  ∀ (F : Type u) [Field F]
    (e : GeneralLinear.groupScheme (Fin 3) (CommRingCat.of F) ≅
      GeneralLinear.groupScheme (Fin 3) (CommRingCat.of F)),
    Endoscopy.Truncation.IsPinned e →
    let i := GeneralLinear.diagonalTorus (Fin 3) (CommRingCat.of F)
    let ν := Aubert.General.RationalPointFamily.GL.upperCocharacter F 3
    let hG := isConnectedReductive_generalLinear F (Fin 3)
    let hi := GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin 3) F
    let Δ := simpleRelativeRoots i ν
    let a := GeneralLinear.simpleRootCharacter F (N := 3) 0
    let b := GeneralLinear.simpleRootCharacter F (N := 3) 1
    Δ = {a, b} ∧ a ≠ b ∧
    FixesPair i ν e ∧ Nonempty (BasedAction i ν e) ∧
    (∀ J ⊆ Δ, Preserves e (standardParabolic i ν J) ↔ J = ∅ ∨ J = Δ) ∧
    (standardParabolic i ν {b}).comap e.hom = standardParabolic i ν {a} ∧
    (standardParabolic i ν {a}).comap e.hom = standardParabolic i ν {b} ∧
    standardParabolic i ν Δ = ⊤ ∧
    Nat.card (Orbit (1 : Equiv.Perm Δ)) = 2 ∧ exponent (1 : Equiv.Perm Δ) ∅ = 2 ∧
    ∀ β : BasedAction i ν e,
      characterLattice.congr β.torus a = b ∧ characterLattice.congr β.torus b = a ∧
      β.perm ≠ 1 ∧ Nat.card (Orbit β.perm) = 1 ∧
      (∀ I : Index β.perm, I = ∅ ∨ I = Set.univ) ∧
      roots β.perm ∅ = ∅ ∧ roots β.perm Set.univ = Δ ∧
      exponent β.perm ∅ = 1 ∧ exponent β.perm Set.univ = 0 ∧
      (-1 : ℤ) ^ exponent β.perm ∅ = -1 ∧ (-1 : ℤ) ^ exponent β.perm Set.univ = 1 ∧
      ∀ (D : RelativeRootReflectionData i)
        (v : V (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin 3)))),
        tauHat hG hi D β.perm ∅ v =
          (if 0 < ArthurRelative.weight hG hi ν D Δ a v + ArthurRelative.weight hG hi ν D Δ b v
            then 1 else 0) ∧
        tauHat hG hi D β.perm Set.univ v = 1

end Langlands.TraceFormula.TwistedParabolic
