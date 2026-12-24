import Langlands.Stabilization.Vanishing.OrbitCancellation
import Langlands.Stabilization.Vanishing.LeviTranslationProof
import Langlands.Stabilization.Vanishing.LeviObstructionProof

/-! # The orbit sum for a missing Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {R : GroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type*} [AddCommGroup E] [Module ℝ E]
  {Λ T : Type*} [CommGroup T] {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ}

namespace LeviFibre

variable (Y : LeviFibre J ambient)

theorem transfer_zero (h : ¬ Y.L.Corresponds) (x : Λ) : (Y.X x).transfer J = 0 := by
  apply LinearMap.ext
  intro f
  exact by_contra fun hn => h ((Y.X x).corresponds J Y.descent f hn)

theorem evaluate_zero (h : ¬ Y.L.Corresponds) (d : Y.W →ₗ[ℂ] ℂ) (x : Λ) (f : J.Test) :
    Y.evaluate d x f = 0 := by
  have hw : (⟨(Y.X x).transfer J f, Y.mem x f⟩ : Y.W) = 0 := by
    apply Subtype.ext
    change (Y.X x).transfer J f = 0
    rw [Y.transfer_zero h x, LinearMap.zero_apply]
  change d ⟨(Y.X x).transfer J f, Y.mem x f⟩ = 0
  rw [hw, map_zero]

theorem evaluate_mul (d : Y.W →ₗ[ℂ] ℂ) (x y : Λ) (f : J.Test) (a : ℂˣ)
    (h : Transforms J (Y.X x) (Y.X y) a) : Y.evaluate d y f = a.val * Y.evaluate d x f :=
  ((leviRestriction J Y.L Y.descent (Y.X x)).2.2.2 _ (Y.X y) a.val h.1).2 Y.W d f
    (Y.mem x f) (Y.mem y f)

end LeviFibre

end Langlands.Stabilization.Vanishing

namespace Langlands.Stabilization.Vanishing

/-! The main theorem is stated outside the scope of the section variables
above, with the binders and universe names of `OrbitCancellationStatement`
in their order. -/

set_option maxHeartbeats 800000 in
theorem orbitCancellation.{u_3, u_4, u_5} {F : Type} [Field F] [NumberField F]
    {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (hr : IsLeviIn r) (missing : ¬ ComesFrom S.twist r) (hv : V.Nonempty)
    {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] (A : LeviCentres D Γ V)
    (q : SplittingAction F Γ) {E : Type u_3} [AddCommGroup E] [Module ℝ E]
    (c : E →ₗ[ℝ] DualDirections D) (hs : A.Splits E c) (B : LeviArithmetic A q S.twist r)
    {Λ : Type u_4} {T : Type u_5} [CommGroup T] (pos : Λ → T) (shift : A.quotient →* T)
    {J : SourceTests S ζ V} {ambient : Λ → Ambient S ζ} (Y : LeviFibre J ambient)
    (C : ZCover S) (comp : Y.Compatible C pos A q B shift) :
    OrbitCancellationStatement r hr missing hv A q c hs B pos shift Y C comp := by
  refine ⟨Y.transfer_zero, ?_⟩
  by_cases h : Y.L.Corresponds
  · obtain ⟨P, hP⟩ := comp h
    obtain ⟨_, _, _, ψ, hn, he, hsum⟩ := leviObstruction S.twist r hr missing V hv A q c hs B P
    have tr (x y : Λ) (a : A.quotient) (ha : pos y = pos x * shift a⁻¹) :
        Transforms J (Y.X x) (Y.X y) (ψ a) := by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
      rw [he z]
      apply (leviTranslation J Y.L C Y.terms (Y.X x) (Y.X y) (localValue A q P)
        (fun i => ⟨z.val, (iInf_le A.central i) z.property⟩)).2
      exact hP x y z⁻¹ ha
    refine ⟨fun _ => ⟨P, ψ, hn, he, tr⟩, ?_⟩
    intro _ x hx d f
    rw [← Equiv.sum_comp (Equiv.inv A.quotient) (fun a => Y.evaluate d (x a) f)]
    apply hsum
    intro a
    change Y.evaluate d (x a⁻¹) f = _ * Y.evaluate d (x (1 : A.quotient)⁻¹) f
    rw [inv_one]
    exact Y.evaluate_mul d _ _ f _ (tr _ _ a (hx a⁻¹))
  · refine ⟨fun hh => (h hh).elim, ?_⟩
    intro _ x _ d f
    exact Finset.sum_eq_zero fun _ _ => Y.evaluate_zero h d _ f

end Langlands.Stabilization.Vanishing
