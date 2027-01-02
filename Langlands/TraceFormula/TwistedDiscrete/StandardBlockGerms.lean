import Langlands.TraceFormula.TwistedDiscrete.StandardWallParameters
import Langlands.TraceFormula.TwistedDiscrete.InducedLevelBlocks
import Langlands.TraceFormula.TwistedDiscrete.IntertwiningGerms

/-! Standard operators on a common finite-level isotypic block. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete
open GroupScheme Global Global.AdelicGroupPoints OrdinaryCoroots ProperLevi
  StandardWallParameters IntertwiningGerms NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {j : M ⟶ G}

/-- Induction models for the parabolics with fixed embedded Levi, with actions
and mutually compatible measures. -/
structure ParabolicModels (D : InductionData F G) (j : M ⟶ G) where
  X : Par j → InducingParabolic D M
  image : ∀ Q, SubgroupFunctor.range (X Q).p = Q.val
  levi : ∀ Q, (X Q).l ≫ (X Q).p = j
  compatible : ∀ Q R, (X Q).Compatible (X R)
  ρ : ∀ Q, RealCharacterParameter F (X Q).P → Representation ℂ (AdelicGroupPoints F G) (X Q).Space
  induced : ∀ Q, IsImaginaryInducedAction (X Q) (ρ Q)

namespace ParabolicModels

variable (Y : ParabolicModels D j) (K : OpenSubgroup (FiniteAdelicGroupPoints F G))

/-- The joint label is taken from the base parabolic. -/
abbrev Types (P : Par j) := (Y.X P).OccurringType (Y.ρ P 0) K

/-- The same label in any parabolic, with all multiplicities. -/
abbrev Block (i : SpectralType D M) (Q : Par j) :=
  (Y.X Q).jointBlock (Y.ρ Q 0) K i

abbrev Charts := ∀ Q, Parameter F M ≃ₗ[ℂ] ComplexCharacterParameter F (Y.X Q).P

abbrev Operators (i : SpectralType D M) :=
  ∀ Q R, Parameter F M → Y.Block K i R →L[ℂ] Y.Block K i Q

/-- Analyticity in the finite-dimensional coordinates of the common Levi. -/
def AnalyticFamily {I : Type*} [Fintype I] (d : Basis I ℝ (RealCharacterDual F M))
    (E : Par j → Type) [∀ Q, NormedAddCommGroup (E Q)] [∀ Q, NormedSpace ℂ (E Q)]
    (T : ∀ Q R, Parameter F M → E R →L[ℂ] E Q) : Prop :=
  ∀ Q R z, Imaginary z → AnalyticAt ℂ (fun x : I → ℂ => T Q R (z + d.constr ℝ x)) 0

/-- A continuation of the actual full-space standard intertwiner, tested on the
whole source block. The complex values are required to be analytic near every
imaginary parameter. -/
structure Standard {I : Type*} [Fintype I] (d : Basis I ℝ (RealCharacterDual F M))
    (C : Y.Charts) (i : SpectralType D M) (T : Y.Operators K i) : Prop where
  analytic : AnalyticFamily d (fun Q => ↥(Y.Block K i Q)) T
  restriction : ∀ Q R,
    let X := Y.X R
    let Z := Y.X Q
    ∃ U : (Fin X.n → ℝ) → X.Space →L[ℂ] Z.Space,
      IsImaginaryIntertwiningOperator X.hK Z.hK D.rho D.hsmooth D.hcalc
        X.iU X.l X.a X.r X.hA X.hT Z.iU Z.l Z.π 1 (𝟙 M) X.μM Z.μM X.e Z.e X.β Z.β U ∧
      ∀ z x, C R z = imaginaryParameter F X.P (X.e x) → ∀ h : Y.Block K i R,
        (T Q R z h : Z.Space) = U x h

/-- Real-valued sections of the adjacent coordinates. -/
def Normalized {Idx : Type*} (v : Idx → RealCharacterDual F M) (ω : Idx → Parameter F M) : Prop :=
  ∀ α, ω α (v α) = 1 ∧ ∀ x, (ω α x).im = 0

/-- The operators evaluated on the lines chosen for each wall. -/
abbrev along {Idx : Type*} {i : SpectralType D M} (T : Y.Operators K i) (ω : Idx → Parameter F M)
    (α : Idx) (Q R : Par j) (s : ℂ) := T Q R (s • ω α)

end ParabolicModels

open ParabolicModels

/-- Standard intertwiners restrict to the same joint blocks, continue analytically
and satisfy the functional equations and rank-one dependence there. -/
def StandardBlockGermsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {j : M ⟶ G} (Y : ParabolicModels D j)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
    (P : Par j) (v : Labels j a P → RealCharacterDual F M),
    IsSplitComponent a → (∀ α, IsCoroot j a α.val (v α)) →
    ∀ {I : Type*} [Fintype I] (d : Basis I ℝ (RealCharacterDual F M))
      (K : OpenSubgroup (FiniteAdelicGroupPoints F G)),
      IsCompact (K : Set (FiniteAdelicGroupPoints F G)) → finiteLevel K ≤ D.K →
      (∃ C : Y.Charts, ∀ Q, Chart (Y.X Q) (C Q)) ∧ (∃ ω, Normalized v ω) ∧
      ∀ (C : Y.Charts), (∀ Q, Chart (Y.X Q) (C Q)) → ∀ i : Y.Types K P,
        (∀ Q, FiniteDimensional ℂ (Y.Block K i.val Q)) ∧
        (∃ T, Y.Standard K d C i.val T) ∧
        ∀ T, Y.Standard K d C i.val T → ∀ ω, Normalized v ω →
          ∀ z, Imaginary z → RegularAt (E := fun Q => ↥(Y.Block K i.val Q))
            v T (Y.along K T ω) z d (positive j a P)

end Langlands.TraceFormula.TwistedDiscrete
