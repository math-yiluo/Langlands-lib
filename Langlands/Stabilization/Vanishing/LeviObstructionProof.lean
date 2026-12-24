import Langlands.Stabilization.Vanishing.LeviObstruction
import Langlands.Stabilization.Vanishing.CentreSplittingProof
import Langlands.Stabilization.Vanishing.LocalComponentProof
import Langlands.Stabilization.Geometric.LeviCharacterProof

/-! # Nontriviality of the product on the simply connected quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Vanishing

universe u

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {I : Type*}
  {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Coroot and fixed point equations give the algebraicity in the splitting calculation. -/
theorem LeviCentres.separation [Nonempty I] (A : LeviCentres D Γ I)
    {c : E →ₗ[ℝ] DualDirections D} (hs : A.Splits E c) :
    Finite A.quotient ∧ ∀ i, dualNeutral D A.small.fixed ≤ dualNeutral D (A.central i) ⊔
      ⨅ j, ⨅ (_ : j ≠ i), dualNeutral D (A.central j) := by
  obtain ⟨hc, inc, hsplit⟩ := hs
  let U := (torusDirections D A.common).comap c
  let W := fun i => (torusDirections D (A.central i)).comap c
  have alg (T : TorusPlacedDual D Γ) : IsTorusKernel D T.fixed :=
    ⟨_, (placedFixedCenter T.placement T.action).2.1⟩
  let C : CentreChart D U W :=
    { G := A.common
      R := A.small.fixed
      L := A.central
      leL := A.common_le
      leR := A.central_le
      algebraicG := ⟨_, pinnedFixedCentre_eq_latticeAnnihilator D A.action⟩
      algebraicR := alg A.small
      algebraicL := fun i => alg (A.mid i)
      coord := c
      directionsR := hc
      directionsG := rfl
      directionsL := fun _ => rfl }
  exact centreSplitting D E I U W inc hsplit C

section Arithmetic

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {R : GroupScheme (Spec (CommRingCat.of F))} {t : GlobalQuasiSplitTwist G} {r : R ⟶ t.star.G}
  {V : Finset (Place F)} {A : LeviCentres D Γ V} {q : SplittingAction F Γ}
  {B : LeviArithmetic A q t r} (P : LeviPullbacks A q B)

/-- Evaluate the local pullback identity at the image of a global central point. -/
theorem LeviPullbacks.diagonal (z : A.common) (i : V) :
    localValue A q P i ⟨z.val, A.common_le i z.property⟩ =
      B.ambient i.val (diagonalPoint A q G z i.val) :=
  P.pullback i (diagonalPoint A q G z i.val)
    (localPoint (A.mid i).placement (A.mid i).action (atPlace G q i.val)
      ⟨z.val, A.common_le i z.property⟩) (onTorus_localPoint _ _ _ _)

/-- The restricted product over the tuple agrees with the all-place ambient product. -/
theorem LeviPullbacks.product (z : A.common) :
    ∏ i : V, localValue A q P i ⟨z.val, A.common_le i z.property⟩ = 1 := by
  let f := fun v => B.ambient v (diagonalPoint A q G z v)
  have h : Function.mulSupport f ⊆ (V : Set (Place F)) := by
    intro v hv
    by_contra hn
    apply hv
    change B.ambient v _ = 1
    rw [B.outside v hn]
    rfl
  calc
    _ = ∏ i : V, f i.val := Finset.prod_congr rfl fun i _ => P.diagonal z i
    _ = ∏ v ∈ V, f v := Finset.prod_coe_sort V f
    _ = ∏ᶠ v, f v := (finprod_eq_prod_of_mulSupport_subset f h).symm
    _ = 1 := B.reciprocity z

/-- The obstruction in Corollary 4.2 occurs in the tuple. Its point belongs to
both the common global denominator and the connected fixed centre of the small Levi. -/
theorem LeviPullbacks.obstruction (missing : ¬ ComesFrom t r) :
    ∃ i : V, ∃ z : A.common, z.val ∈ dualNeutral D A.small.fixed ∧
      localValue A q P i ⟨z.val, A.common_le i z.property⟩ ≠ 1 := by
  classical
  have h := mt B.classification.mpr missing
  push Not at h
  obtain ⟨v, z, hz, hne⟩ := h
  have hv : v ∈ V := by
    by_contra hn
    apply hne
    rw [B.outside v hn]
    rfl
  let d : A.common := ⟨z.val, z.property.1, A.stable z.val (dualNeutral_le D _ hz)⟩
  refine ⟨⟨v, hv⟩, d, hz, ?_⟩
  rw [P.diagonal]
  exact hne

end Arithmetic

theorem leviObstruction {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    (t : GlobalQuasiSplitTwist G) {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ t.star.G)
    (hr : IsLeviIn r) (missing : ¬ ComesFrom t r) (V : Finset (Place F)) (hv : V.Nonempty)
    {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] (A : LeviCentres D Γ V) (q : SplittingAction F Γ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E →ₗ[ℝ] DualDirections D) (hs : A.Splits E c)
    (B : LeviArithmetic A q t r) (P : LeviPullbacks A q B) :
    LeviObstructionStatement t r hr missing V hv A q c hs B P := by
  let _ : Nonempty ↥V := Finset.nonempty_coe_sort.mpr hv
  obtain ⟨hf, hspl⟩ := A.separation hs
  let Z := A.common ⊓ dualNeutral D A.small.fixed
  let N := fun i => dualNeutral D (A.central i)
  have hD : A.common ≤ ⨅ i, A.central i := le_iInf A.common_le
  have hZ : Z ≤ A.common := inf_le_left
  have hN : ∀ i, N i ≤ A.central i := fun i => dualNeutral_le D (A.central i)
  have hsep : ∀ i, Z ≤ N i ⊔ ⨅ j, ⨅ (_ : j ≠ i), N j :=
    fun i => inf_le_right.trans (hspl i)
  have hker : ∀ i (a : N i), localValue A q P i ⟨a.val, hN i a.property⟩ = 1 := by
    intro i a
    exact ((localComponent (A.mid i).placement (A.mid i).action (atPlace G q i.val)).2
      ⟨a.val, hN i a.property⟩ a.property).2 (P.character i)
  have hlocal := P.obstruction missing
  refine ⟨hf, P.product, hlocal, ?_⟩
  obtain ⟨i, z, hz, hne⟩ := hlocal
  exact (leviCharacter (DualTorus D) V A.central N A.common Z hD hZ hN hsep
    (localValue A q P) hker P.product ⟨i, ⟨z.val, z.property, hz⟩, hne⟩).2

end Langlands.Stabilization.Vanishing
