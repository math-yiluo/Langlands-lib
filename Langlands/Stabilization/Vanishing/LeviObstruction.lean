import Langlands.Stabilization.Vanishing.CentreSplitting
import Langlands.Stabilization.Vanishing.LocalComponent
import Langlands.Stabilization.Geometric.GlobalMaps
import Langlands.Endoscopy.Weighted.DualTorusPlacementProof
import Mathlib.Algebra.BigOperators.Finprod

/-! # The obstruction character for a Levi without global correspondence -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Vanishing

universe u

/-- A rational Levi of a quasi-split component has a rational transport to
some component of the original multiple group. -/
def HasTransport {K : Type u} [Field K] [CharZero K] {G : MultipleGroup K}
    (t : QuasiSplitTwist G) {R : GroupScheme (Spec (CommRingCat.of K))} (r : R ⟶ t.star.G) : Prop :=
  ∃ j : G.Index, some j ∈ t.enlarged.leviIndices none r

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {R : GroupScheme (Spec (CommRingCat.of F))} {D : BasedDatum.{0,0,0}}
  {Γ : Type} [Group Γ] {I : Type*}

/-- Global correspondence for a Levi of the quasi-split inner twist. -/
def ComesFrom (t : GlobalQuasiSplitTwist G) (r : R ⟶ t.star.G) : Prop :=
  HasTransport t.toQuasiSplitTwist r

/-- The ambient group in its own torus. -/
def ambientDual (s : Γ →* basedAutomorphisms D.datum D.base) : TorusPlacedDual D Γ :=
  ⟨D, ⟨AddMonoidHom.id _, Function.surjective_id⟩, s⟩

/-- Common torus coordinates for the duals in a tuple of Levi chains.
The action on the fixed centre of the smallest Levi agrees with the ambient one. -/
structure LeviCentres (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] (I : Type*) where
  action : Γ →* basedAutomorphisms D.datum D.base
  small : TorusPlacedDual D Γ
  mid : I → TorusPlacedDual D Γ
  ambientMid : ∀ i, (ambientDual (D := D) action).CorootSubsystem (mid i)
  midSmall : ∀ i, (mid i).CorootSubsystem small
  stable : ∀ z ∈ small.fixed, ∀ g, dualAction D (action g).val z = z

namespace LeviCentres

variable (A : LeviCentres D Γ I)

abbrev common := pinnedFixedCentre D A.action
abbrev central (i : I) := (A.mid i).fixed
abbrev quotient := LeviCharacterQuotient A.central A.common

theorem common_le (i : I) : A.common ≤ A.central i := by
  intro z hz
  apply dualTorusPlacementStatement D Γ _ _ (A.ambientMid i)
  exact ⟨z, hz, rfl⟩

theorem central_le (i : I) : A.central i ≤ A.small.fixed :=
  dualTorusPlacementStatement D Γ _ _ (A.midSmall i)

/-- The splitting condition in coordinates on the fixed centre of the smallest Levi. -/
def Splits (E : Type*) [AddCommGroup E] [Module ℝ E] (c : E →ₗ[ℝ] DualDirections D) : Prop :=
  LinearMap.range c = torusDirections D A.small.fixed ∧
  ∃ inc : ∀ i, (torusDirections D A.common).comap c ≤ (torusDirections D (A.central i)).comap c,
    Function.Bijective (splittingDiagonal ((torusDirections D A.common).comap c)
      (fun i => (torusDirections D (A.central i)).comap c) inc)

end LeviCentres

/-- Finite quotient of the global Galois group used for all based actions. -/
structure SplittingAction (F : Type u) [Field F] (Γ : Type) [Group Γ] where
  quotient : Field.absoluteGaloisGroup F →* Γ
  onto : Function.Surjective quotient
  finite : Finite Γ
  openKernel : IsOpen (quotient.ker : Set (Field.absoluteGaloisGroup F))

/-- Restriction determined by the closure maps of the global family. -/
def atPlace (G : GlobalKGroup F) (q : SplittingAction F Γ) (v : Place F) :
    Field.absoluteGaloisGroup (AtPlace F v) →* Γ :=
  q.quotient.comp (G.localization v).closure.res.toMonoidHom

variable {V : Finset (Place F)} (A : LeviCentres D Γ V) (q : SplittingAction F Γ)

/-- Local fixed centre of the ambient group. -/
abbrev localCentre (G : GlobalKGroup F) (v : Place F) :=
  pinnedFixedCentre D (A.action.comp (atPlace G q v))

def diagonalPoint (G : GlobalKGroup F) (z : A.common) (v : Place F) : localCentre A q G v :=
  ⟨z.val, z.property.1, fun σ => z.property.2 (atPlace G q v σ)⟩

/-- External arithmetic inputs for a given rational Levi and tuple of duals.
The product here ranges over all places and uses the ambient local characters. -/
structure LeviArithmetic (t : GlobalQuasiSplitTwist G) (r : R ⟶ t.star.G) where
  ambient : ∀ v, localCentre A q G v →* ℂˣ
  outside : ∀ v, v ∉ V → ambient v = 1
  reciprocity : ∀ z : A.common, ∏ᶠ v, ambient v (diagonalPoint A q G z v) = 1
  classification : ComesFrom t r ↔ ∀ v (z : localCentre A q G v),
    z.val ∈ dualNeutral D A.small.fixed → ambient v z = 1

/-- Local component characters with the pullback property on the local ambient centre. -/
structure LeviPullbacks {t : GlobalQuasiSplitTwist G} {r : R ⟶ t.star.G}
    (B : LeviArithmetic A q t r) where
  character : ∀ i : V, PinnedComponents (A.mid i).datum
    ((A.mid i).action.comp (atPlace G q i.val)) →* ℂˣ
  pullback : ∀ (i : V) (z : localCentre A q G i.val)
    (x : pinnedFixedCentre (A.mid i).datum ((A.mid i).action.comp (atPlace G q i.val))),
    (A.mid i).placement.onTorus x.val = z.val →
      character i (pinnedComponent _ _ x) = B.ambient i.val z

/-- Evaluation on the full globally fixed centre of the corresponding Levi. -/
def localValue {t : GlobalQuasiSplitTwist G} {r : R ⟶ t.star.G} {B : LeviArithmetic A q t r}
    (P : LeviPullbacks A q B) (i : V) : A.central i →* ℂˣ :=
  restrictLocalCharacter (A.mid i).placement (A.mid i).action (atPlace G q i.val) (P.character i)

/-- Arthur's obstruction argument on the simply connected dual cover, including
finiteness of (9.3), the product rule, nontriviality and character cancellation. -/
def LeviObstructionStatement {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    (t : GlobalQuasiSplitTwist G) {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ t.star.G)
    (_hr : IsLeviIn r) (_missing : ¬ ComesFrom t r) (V : Finset (Place F)) (_hv : V.Nonempty)
    {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] (A : LeviCentres D Γ V) (q : SplittingAction F Γ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E →ₗ[ℝ] DualDirections D) (_hs : A.Splits E c)
    (B : LeviArithmetic A q t r) (P : LeviPullbacks A q B) : Prop :=
  Finite A.quotient ∧
  (∀ z : A.common, ∏ i : V, localValue A q P i ⟨z.val, A.common_le i z.property⟩ = 1) ∧
  (∃ i : V, ∃ z : A.common, z.val ∈ dualNeutral D A.small.fixed ∧
    localValue A q P i ⟨z.val, A.common_le i z.property⟩ ≠ 1) ∧
  ∃ ψ : A.quotient →* ℂˣ, ψ ≠ 1 ∧
    (∀ x : ↥(⨅ i, A.central i : Subgroup (DualTorus D)),
      ψ (QuotientGroup.mk x) = ∏ i, localValue A q P i ⟨x.val, (iInf_le A.central i) x.property⟩) ∧
    ∀ [Fintype A.quotient] (f : A.quotient → ℂ),
      (∀ s, f s = (ψ s : ℂ) * f 1) → ∑ s, f s = 0

end Langlands.Stabilization.Vanishing
