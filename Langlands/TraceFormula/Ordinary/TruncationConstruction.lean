import Langlands.TraceFormula.Ordinary.FiniteWeylCompact
import Langlands.TraceFormula.Ordinary.InfiniteWeylCompact
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.Global.ArthurParabolicSpacesProof

/-! # Truncation data for a prescribed minimal pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme Global AdelicGroupPoints ArthurParabolicSpaces ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

include hG hi hν in
/-- A maximal adelic Iwasawa compact compatible with all rational Weyl representatives. -/
theorem exists_weylCompact :
    ∃ K : Subgroup (AdelicGroupPoints F G), IsParabolicIwasawaCompact F G
      (Standard.parabolicScheme i ν ∅) (Standard.parabolicHom i ν ∅) K ∧
      HasLeviRepresentatives i ν K := by
  apply exists_weylCompact_of_local hG hi hν
  rintro (v | v)
  · exact exists_infiniteWeylCompact hG hi hν v
  · exact exists_finiteWeylCompact hG hi hν v

variable [Mono i.hom.hom.left]

/-- A choice with the input torus, embedding and cocharacter unchanged, and origin
computed as a finite average of inverse normalizer heights. -/
def Data.ofGeneric (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) : Data F G :=
  let h := exists_weylCompact hG hi hν
  let hK := h.choose_spec.1.isIwasawaCompact
  let hρ := bijective_restrictToTorus_empty parabolicSpacesComparison F G hG T i hi ν hν
  { reductive := hG
    torus := T
    i := i
    maximal := hi
    ν := ν
    generic := hν
    reflections := (relativeRootReflectionExistence F G hG T i hi).choose
    K := h.choose
    maximalCompact := h.choose_spec.1.1
    iwasawa := hK
    restriction := hρ
    origin := weylOrigin hG hi hK hρ
    origin_eq := weylOrigin_eq hG hi hν hK hρ h.choose_spec.2 }

theorem Data.ofGeneric_hasLeviRepresentatives :
    HasLeviRepresentatives i ν (Data.ofGeneric hG hi hν).K :=
  (exists_weylCompact hG hi hν).choose_spec.2

end Langlands.TraceFormula.Ordinary.Truncation
