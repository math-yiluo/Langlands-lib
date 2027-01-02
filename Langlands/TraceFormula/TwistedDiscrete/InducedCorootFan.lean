import Langlands.TraceFormula.TwistedDiscrete.OrdinaryCoroots
import Langlands.TraceFormula.TwistedDiscrete.CompatibleFan
import Langlands.TraceFormula.TwistedParabolic.Character

/-! The relative fixed space and the chambers for a twisted Levi. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open GroupScheme GroupScheme.RelativeRoot Global.AdelicGroupPoints
open TwistedParabolic TwistedCoroots OrdinaryCoroots ProjectedWalls

namespace InducedCorootFan

variable {F : Type} [Field F] {G L M : GroupScheme (Spec (CommRingCat.of F))}
    {Z A B : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : M ⟶ L) (j : L ⟶ G) (θ : G ≅ G) (e : L ≅ L) (c : Z.toGrp ⟶ L)

/-- Parabolics defining twisted parabolics for the specified lift of the twist. -/
abbrev Stable := {Q : Par j // Preserves θ Q.val}

/-- Central heights coming from the ambient split component. -/
abbrev centre := LinearMap.range (realCharacterDualMap F Z.toGrp L c)

/-- Action on Levi heights induced by the automorphism. -/
abbrev action := realCharacterDualMap F L L e.hom

/-- The relative heights fixed by the twist, inside the full Levi height space. -/
abbrev relative := fixed (action e) ⊓ LinearMap.ker (realCharacterDualMap F L G j)

/-- A simple root on the split component of `L` for the indicated ordinary chamber. -/
def Simple [IsAffineHom G.X.hom] (b : B.toGrp ⟶ L) (Q : Par j) (α : characterLattice B) : Prop :=
  let roots := subgroupRelativeRoots (b ≫ j) Q.val
  α ∈ roots ∧ ¬ ∃ β ∈ roots, ∃ δroot ∈ roots, α = β + δroot

/-- Images of simple coroots of the ordinary chamber. Coincident images count once. -/
def Normals [IsAffineHom G.X.hom] (b : B.toGrp ⟶ L) (Q : Par j) :
    Set (RealCharacterDual F L ⧸ relations (centre c) (action e)) :=
  {u | ∃ α, Simple j b Q α ∧ ∃ v, IsCoroot j b α v ∧
    (relations (centre c) (action e)).mkQ v = u}

/-- Transport of all the projected normals and volumes from the quotient to fixed heights. -/
def Volumes {Idx : Type*} (v : Idx → RealCharacterDual F M) : Prop :=
  let S := centre c
  let t := action e
  let π := realCharacterDualMap F M L i
  ∃ (n : ℕ) (_ : 0 < n) (f : relative j e ≃ₗ[ℝ] (RealCharacterDual F L ⧸ relations S t)),
    (∀ x, f x = (relations S t).mkQ x.val) ∧
    (∀ x ∈ LinearMap.ker (realCharacterDualMap F L G j), (t ^ n) x = x) ∧
    (∀ α, (f.symm ((relations S t).mkQ (π (v α)))).val = average t n (π (v α))) ∧
    ∀ (u : Basis (Fin (degree S t)) ℝ (relative j e)) (β : Tuples S t π v),
      covolume S t π v (u.map f) β =
        |u.det (fun k => f.symm ((relations S t).mkQ (π (v (β.val k)))))|

end InducedCorootFan

open InducedCorootFan

/-- The induced arrangement is the fan indexed by stable parabolics of the larger Levi. -/
def InducedCorootFanStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G L M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom L.X.hom]
    (Z A B : CommGroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ L) (j : L ⟶ G)
    (θ : G ≅ G) (e : L ≅ L) (c : Z.toGrp ⟶ L) (a : A.toGrp ⟶ M) (b : B.toGrp ⟶ L)
    (P : Par (i ≫ j)), IsConnectedReductive G → IsSplitComponent (c ≫ j) →
    IsSplitComponent a → IsSplitComponent b → Restricts θ j e → Nonempty (Stable j θ) →
    Nonempty (Par i) → ∀ v : Labels (i ≫ j) a P → RealCharacterDual F M,
    (∀ α, IsCoroot (i ≫ j) a α.val (v α)) →
    let S := centre c
    let t := action e
    let π := realCharacterDualMap F M L i
    Volumes i j e c v ∧ Finite (Stable j θ) ∧
    (∃ r : Stable j θ → Par (i ≫ j), ∀ Q, (r Q).val ≤ Q.val.val) ∧
    (∃ w : Stable j θ → Basis (Fin (degree S t)) ℝ (RealCharacterDual F L ⧸ relations S t),
      ∀ Q, Set.range (w Q) = Normals j e c b Q.val) ∧
    ∀ (r : Stable j θ → Par (i ≫ j))
      (w : Stable j θ → Basis (Fin (degree S t)) ℝ (RealCharacterDual F L ⧸ relations S t)),
      (∀ Q, (r Q).val ≤ Q.val.val) → (∀ Q, Set.range (w Q) = Normals j e c b Q.val) →
      CompatibleFan.Induced S t π v (positive (i ≫ j) a P) r w

end Langlands.TraceFormula.TwistedDiscrete
