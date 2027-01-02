import Langlands.TraceFormula.TwistedDiscrete.StandardBlockGerms
import Langlands.TraceFormula.TwistedDiscrete.InducedCorootFan
import Langlands.TraceFormula.TwistedDiscrete.OperatorExpansion

/-! The projected ordered expansion of the standard intertwining family. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry Module Filter Classical
open scoped CategoryTheory.MonObj Topology

namespace Langlands.TraceFormula.TwistedDiscrete
open GroupScheme Global Global.AdelicGroupPoints OrdinaryCoroots ProperLevi
  StandardWallParameters ParabolicModels NormalizedDiscrete TwistedParabolic InducedCorootFan
  TwistedCoroots ProjectedWalls CompatibleFan IntertwiningGerms OperatorExpansion

namespace BlockExpansion

/-- The conclusion for a fixed simultaneous choice and a fixed block. All
imaginary parameters are allowed, including intersections of root hyperplanes. -/
def OnAxis {H V Idx J C I : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup V] [Module ℝ V] [Fintype Idx] [Fintype C] [Fintype I]
    (E : J → Type*) [∀ Q, NormedAddCommGroup (E Q)] [∀ Q, NormedSpace ℂ (E Q)]
    (S : Submodule ℝ V) (t : Module.End ℝ V) (π : H →ₗ[ℝ] V) (v : Idx → H)
    (b : Basis (Fin (degree S t)) ℝ (V ⧸ relations S t)) (P : J)
    (T : ∀ Q R, (H →ₗ[ℝ] ℂ) → E R →L[ℂ] E Q) (Φ : Idx → ∀ Q R, ℂ → E R →L[ℂ] E Q)
    (d : Basis I ℝ H) (r : C → J) (w : C → Basis (Fin (degree S t)) ℝ (V ⧸ relations S t))
    (X : Choices S t π v J) : Prop :=
  (∀ z : H →ₗ[ℝ] ℂ, (∀ x, (z x).re = 0) →
    Tendsto (chamberSum S t π b w r (family T z P)) (regular S t b w)
      (𝓝 (orderedSum S t π v b P T Φ X z)) ∧
    AnalyticAt ℂ (fun x : I → ℂ => orderedSum S t π v b P T Φ X (z + d.constr ℝ x)) 0 ∧
    (degree S t = 0 → orderedSum S t π v b P T Φ X z = 1)) ∧
  ∀ ℓ, (∀ β, term S t π v b P T Φ X β (axis S t π ℓ) = axisTerm S t π v b P T Φ X β ℓ) ∧
    Tendsto (chamberSum S t π b w r (family T (axis S t π ℓ) P)) (regular S t b w)
      (𝓝 (∑ β, axisTerm S t π v b P T Φ X β ℓ))

variable {F : Type} [Field F] [NumberField F]
    {G L M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom L.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {Z A B : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : M ⟶ L} {j : L ⟶ G}

/-- One choice of the twist and its lift on the outer Levi. The selector is
chosen before the inducing type, the standard operators or the parameter. -/
def ForTwist (Y : ParabolicModels D (i ≫ j)) (θ : G ≅ G) (e : L ≅ L)
    (c : Z.toGrp ⟶ L) (a : A.toGrp ⟶ M) (b : B.toGrp ⟶ L) (P : Par (i ≫ j))
    (v : Labels (i ≫ j) a P → RealCharacterDual F M)
    {I : Type*} [Fintype I] (d : Basis I ℝ (RealCharacterDual F M))
    (K : OpenSubgroup (FiniteAdelicGroupPoints F G)) : Prop :=
  let S := centre c
  let t := action e
  let π := realCharacterDualMap F M L i
  let W := RealCharacterDual F L ⧸ relations S t
  let Refines := fun r : Stable j θ → Par (i ≫ j) => ∀ Q, (r Q).val ≤ Q.val.val
  let SimpleBases := fun w : Stable j θ → Basis (Fin (degree S t)) ℝ W =>
    ∀ Q, Set.range (w Q) = Normals j e c b Q.val
  Volumes i j e c v ∧ Finite (Stable j θ) ∧ (∃ r, Refines r) ∧ (∃ w, SimpleBases w) ∧
  (∃ shift, GeneralPosition S t π v shift) ∧
  ∀ shift, GeneralPosition S t π v shift →
    (∃! X, Selects S t π v (positive (i ≫ j) a P) shift X) ∧
    ∀ X, Selects S t π v (positive (i ≫ j) a P) shift X →
    ∀ [Fintype (Labels (i ≫ j) a P)] [Fintype (Stable j θ)]
      (u : Basis (Fin (degree S t)) ℝ W) r w, Refines r → SimpleBases w →
      (regular S t u w).NeBot ∧
      ∀ C : Y.Charts, (∀ Q, Chart (Y.X Q) (C Q)) →
      ∀ ω, Normalized v ω → ∀ h : Y.Types K P, ∀ T, Y.Standard K d C h.val T →
        OnAxis (fun Q => ↥(Y.Block K h.val Q)) S t π v u P T (Y.along K T ω) d r w X

end BlockExpansion

open BlockExpansion

/-- Müller–Wakatsuki's ordered formula on the joint blocks of a compatible
system of induction models, including the identity automorphism. -/
def BlockExpansionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G L M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom L.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {Z A B : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : M ⟶ L} {j : L ⟶ G} (Y : ParabolicModels D (i ≫ j)) (θ : G ≅ G) (e : L ≅ L)
    (c : Z.toGrp ⟶ L) (a : A.toGrp ⟶ M) (b : B.toGrp ⟶ L) (P : Par (i ≫ j)),
    IsSplitComponent (c ≫ j) → IsSplitComponent a → IsSplitComponent b →
    Restricts θ j e → Nonempty (Stable j θ) → Nonempty (Par i) →
    ∀ {I : Type*} [Fintype I] (d : Basis I ℝ (RealCharacterDual F M))
      (K : OpenSubgroup (FiniteAdelicGroupPoints F G)),
      IsCompact (K : Set (FiniteAdelicGroupPoints F G)) → finiteLevel K ≤ D.K →
      Finite (Labels (i ≫ j) a P) ∧
      (∃ v : Labels (i ≫ j) a P → RealCharacterDual F M, ∀ α, IsCoroot (i ≫ j) a α.val (v α)) ∧
      (∃ C : Y.Charts, ∀ Q, Chart (Y.X Q) (C Q)) ∧
      (∀ C : Y.Charts, (∀ Q, Chart (Y.X Q) (C Q)) → ∀ h : Y.Types K P,
        (∀ Q, FiniteDimensional ℂ (Y.Block K h.val Q)) ∧ ∃ T, Y.Standard K d C h.val T) ∧
      ∀ v : Labels (i ≫ j) a P → RealCharacterDual F M, (∀ α, IsCoroot (i ≫ j) a α.val (v α)) →
        (∃ ω, Normalized v ω) ∧ ForTwist Y θ e c a b P v d K ∧
        (action (Iso.refl L) = 1 ∧ relations (centre c) 1 = centre c ∧
          (∀ Q : Par j, Preserves (Iso.refl G) Q.val) ∧
          ForTwist Y (Iso.refl G) (Iso.refl L) c a b P v d K)

end Langlands.TraceFormula.TwistedDiscrete
