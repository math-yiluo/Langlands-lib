import Langlands.Stabilization.TwistedElliptic.CorrectedLiftCocycle
import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsProof
import Langlands.Stabilization.TwistedElliptic.PreTorusProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.GeometricCharacterProof

/-! # Extension of the rational character at a marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisH1 TorusResolution HasseChart Corrected

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  {T : EndoscopicTorus L} {ω : Character G}

namespace Corrected.Marking

variable (a : Marking D p R T)

private theorem toRational_classEdge (x : Adelic.Points T.R.V 𝔸[F]) :
    a.toRational (T.R.tori.classEdge x) =
      R.tori.classEdge (affinePointsTarget _ a.quotient.hom _ x) := by
  apply congrArg R.tori.classes.classOf
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    exact (map_one _).trans (map_one _).symm
  · funext σ
    exact (congrArg (classMap a.sc.hom) (map_one _)).trans ((map_one _).trans (map_one _).symm)
  · exact classMap_extend a.quotient.hom x

theorem continuous_toRational : Continuous a.toRational := by
  let t : GroupTopology T.R.ClassH0 := ⟨TopologicalSpace.induced a.toRational inferInstance,
    isTopologicalGroup_induced a.toRational⟩
  apply continuous_iff_le_induced.mpr
  change T.R.tori.classTopology.toTopologicalSpace ≤ t.toTopologicalSpace
  apply GroupTopology.toTopologicalSpace_le.mpr
  apply sInf_le
  apply continuous_iff_coinduced_le.mp
  apply continuous_induced_rng.mpr
  have h : a.toRational ∘ T.R.tori.classEdge =
      R.tori.classEdge ∘ affinePointsTarget _ a.quotient.hom _ :=
    funext a.toRational_classEdge
  rw [h]
  exact (GroupTopology.coinduced_continuous _).comp (continuous_affinePointsTarget _ _ _)

/-- The two rational isomorphisms on the ambient complex. -/
def mapAmbient : T.R.ambient.Map R.ambient where
  a := 1
  b := Adelic.map a.sc.hom
  c := Adelic.map a.torus.hom
  actA _ _ := rfl
  actB := map_action _
  actC := map_action _
  squareF _ := map_one _
  squareG x := map_square a.square x

theorem toRational_ambient (z : T.R.AmbientH0) :
    a.toRational (T.R.ambientToClasses z) = R.ambientToClasses (a.mapAmbient.onH0 z) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    apply congrArg R.tori.classes.classOf
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      exact (map_one (proj R.Ssc)).symm
    · rfl
    · exact classMap_proj_map a.overQuotient y.val.2.2

/-- A quasi-split ambient representative pulls back to the abelianization
of the very same adelic group element on the rational side. -/
theorem hasAmbientAb {g : AdelicGroupPoints F G} {z : T.R.AmbientH0}
    (hz : T.HasInnerAb D g z) : R.HasAmbientAb g (a.mapAmbient.onH0 z) := by
  obtain ⟨X, t, w, U, hX, _, hU, hy, hw, rfl⟩ := hz
  obtain ⟨P, hP⟩ := a.exists_conjugator
  obtain ⟨e, he⟩ := lift_iso R.coverG T.R.coverG D.groupIso
  obtain ⟨Q, hQ⟩ := ((torus_lifted_action T).1 (wideMap T.R.t t) (Subgroup.mem_top _)
    (diagonal T.R.CG P)).exists
  let V := (wideIso e).symm (X * Q⁻¹ * diagonal T.R.CG P)
  have hV : wideIso e V = X * Q⁻¹ * diagonal T.R.CG P := (wideIso e).apply_symm_apply _
  refine ⟨V, wideMap a.torus.hom t, fun σ => wideMap a.sc.hom (w σ), ?_, ?_, ?_⟩
  · apply (wideIso D.groupIso).injective
    change D.psiAdelic _ = D.psiAdelic _
    rw [TwistedInnerForm.linearPart, D.phiAdelic_eq, mul_inv_cancel_right] at hX
    rw [map_mul, ← cover_projection he, hV, a.chart_torus hP, hX, map_mul, map_mul,
      map_inv, LiftedConjugation.project hQ (fun _ _ hz _ => commute_of_mem_center hz _)]
    group
  · intro σ
    apply (wideIso e).injective
    rw [map_mul, cover_action he σ (U σ) (hU σ), hV, a.chart_sc hP he]
    exact a.corrected_twist hP hQ σ (U σ) (hU σ) (w σ) (hw.2.2.2.2 σ) (hy σ)
  · have hc : (a.mapAmbient.cycles ⟨(1, w, t), hw⟩).val =
        (1, fun σ => wideMap a.sc.hom (w σ), wideMap a.torus.hom t) :=
      Prod.ext (funext fun _ => rfl) rfl
    exact ⟨hc ▸ (a.mapAmbient.cycles ⟨(1, w, t), hw⟩).property,
      congrArg R.ambient.classOf (Subtype.ext hc.symm)⟩

theorem innerMatches (κ : Kappa.Matching p R ω) :
    ∃ ψ : T.R.K, (∀ z, κ.val (a.toRational z) = ψ z) ∧ T.InnerMatches D ψ ω := by
  let f : T.R.ClassH0 →ₜ* R.ClassH0 := ⟨a.toRational, a.continuous_toRational⟩
  refine ⟨PontryaginDual.map f κ.val, fun _ => rfl, ?_⟩
  intro g z hz
  change κ.val (a.toRational (T.R.ambientToClasses z)) = ω g
  rw [a.toRational_ambient]
  exact κ.property g _ (a.hasAmbientAb hz)

end Corrected.Marking

/-- Every lifted datum has an image class in the given bracket system. -/
theorem Corrected.Lift.link_exists (v : Lift (hG := hG) D ω) {Q : Set (EllipticEndoscopy L)}
    (ha : EndoscopicAutomorphismStatement.{u}) (hQ : IsEndoscopicSystem D ω Q) :
    ∃ (B : Q) (z : B.val.Classes D ha), v.Links B.val z.out := by
  obtain ⟨B, ⟨w, hw⟩, _⟩ := hQ.2 v.A v.bracket
  obtain ⟨e, he⟩ := (endoscopicEquivalence v.A).1 B.val w hw
  let z := Quotient.mk (B.val.stableSetoid D ha) (he.image hw v.point)
  exact ⟨B, z, w, hw, e, he, Quotient.exact z.out_eq⟩

/-- Realize the pullback without changing the marking. -/
theorem correctedLift : CorrectedLiftStatement.{u} := by
  intro F _ _ G hG θ L D ω Q ha hQ p R T a κ
  obtain ⟨ψ, hr, hm⟩ := a.innerMatches κ
  let E : EndoscopicPair L := ⟨T, ψ⟩
  obtain ⟨d⟩ := E.descent_exists a.elliptic adelicCoefficient geometricCharacter endoscopicRoots
    preTorus preCharacter
  have hg := endoscopicTorusGeometric L T
  obtain ⟨ho, hk⟩ := endoscopicRoots T
  obtain ⟨H⟩ := (endoscopicSpace T d.κ hg ho (hk d.κ)).1
  let A : EllipticEndoscopy L := ⟨E, d, hg, ho, hk d.κ, H⟩
  refine ⟨A, a, hr, hm, rfl, ?_⟩
  exact (Lift.mk p R κ A a hr hm).link_exists ha hQ

end Langlands.Stabilization.TwistedElliptic
