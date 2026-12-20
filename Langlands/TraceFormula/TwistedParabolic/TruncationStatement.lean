import Langlands.TraceFormula.TwistedParabolic.Character
import Langlands.TraceFormula.TwistedParabolic.Cutoff

/-! # The index, sign and projected cutoff for a rational twisted space -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicGroupPoints
  Global.ArthurParabolicSpaces Global.ArthurTruncation

/-- Given the rational point preserving a minimal pair, the complete index and cutoff
are available without supplying an action on the roots or any height comparison. -/
def TruncationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (X : Type v) (B : RationalSpace G X), FixesPair i ν B.theta →
    Finite (B.StandardSubsets i ν) ∧
    ∃ (b : BasedAction i ν B.theta) (D : RelativeRootReflectionData i)
      (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅))
      (e : Index b.perm ≃o B.StandardSubsets i ν),
    ∀ I : Index b.perm,
      let J := roots b.perm I
      let Δ := simpleRelativeRoots i ν
      let W := b.fixedRelative D J Δ
      let L := project hG hi D b.perm I
      (e I).val = B.parabolic i ν J ∧
      (e I).val = B.translate (standardParabolicPoints i ν J) ∧
      exponent b.perm I = Module.finrank ℝ (b.fixedA J) - Module.finrank ℝ (b.fixedA Δ) ∧
      ∃ π : V T →ₗ[ℝ] W, (∀ w : W, π w.val = w) ∧
        (∀ v : V T, L (π v).val = L v) ∧
        ∀ (p : V T) (x : AdelicGroupPoints F G) (r : rationalSubgroup F G),
          let c : Cosets b.perm I := Quotient.mk _ r
          let v := height hi hK hρ (r.val * x) - p
          projectedHeight hG hi D b.perm hK hρ I p x c = L (π v).val ∧
          cutoff hG hi D b.perm hK hρ I p x c =
            ArthurRelative.tauHat hG hi ν D J Δ (π v).val

end Langlands.TraceFormula.TwistedParabolic
