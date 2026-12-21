import Langlands.TraceFormula.GeometricKernel.Adelic
import Langlands.Global.ArthurSiegelSets

/-! # The relative expansion of the modified diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)

/-- The coefficient of `P` for a fixed ordinary `Q` before applying the sign and `F^Q`. -/
def relativeCoefficient (Q : Finset (characterLattice T)) (I : Index b.perm) (v : V T) : ℤ :=
  if (Q : Set (characterLattice T)) ⊆ roots b.perm I then
    ArthurRelative.tau hG hi ν D Q (roots b.perm I) v * tauHat hG hi D b.perm I v
  else 0

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G

/-- At one point of the `Q`-quotient, sum the terms for all twisted `P` above `Q`
with their signs, before multiplying by the common Siegel indicator. -/
def relativeKernel (Q : Finset (characterLattice T)) (p : V T) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x : A) : ℂ :=
  letI := indices hG hi b.perm
  ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
    (relativeCoefficient hG hi D b Q I (height hi hK hρ x - p) : ℂ) *
    kernel i ν hG (roots b.perm I) θ ω f s x x

end Langlands.TraceFormula.GeometricKernel.Adelic
