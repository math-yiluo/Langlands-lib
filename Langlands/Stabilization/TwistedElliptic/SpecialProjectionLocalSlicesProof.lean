import Langlands.Stabilization.TwistedElliptic.SpecialProjectionMatrix
import Langlands.Stabilization.TwistedElliptic.SpecialProjectionLocalReduction
import Langlands.Stabilization.TwistedElliptic.InnerMatchedProof

/-! # Local slices for common projections of special enlargements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints Centralizer TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

namespace Enlargement.InnerProjection.Comparison

attribute [local instance] chartNorm

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}
  {f : InnerProjection Y Z} {n m : ℕ}
  {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
  {ρ' : MatrixRepresentation Z.B (Fin m)} {τ' : MatrixRepresentation Q.H (Fin m)}

private theorem localCharts (c : f.Comparison y) {α : P.Space D} {β : Q.Space D}
    (hy : D.Identifies q r y) (h : Related D P Q y α β)
    (hx : Quotient.mk _ x = α.val) (hz : Quotient.mk _ z = β.val)
    (hm : Y.Matched ρ τ) (hm' : Z.Matched ρ' τ') (p : Place F) :
    Nonempty (c.ProjectionCharts x z ρ τ ρ' τ' p) := by
  have := P.connected.isAffineHom
  have := Q.connected.isAffineHom
  have := P.reductive.isAffineHom
  have := Q.reductive.isAffineHom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have : IsAffine Q.I.X.left := isAffine_of_isAffineHom Q.I.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  obtain ⟨s, t, hs, ht, ⟨b⟩⟩ := c.stable_restriction p
  obtain ⟨a⟩ := c.inner_restriction hy h hx hz p
  obtain ⟨J, _, i, e, hj, he, E, _, _, _, _, _, _, ⟨v⟩⟩ := Y.hasTangentModel p (α.2 x hx)
  obtain ⟨g, hg⟩ := atOnly_image p P.i P.closedI
  obtain ⟨d, hd⟩ := atOnly_image p Q.i Q.closedI
  have hc : Nonempty (CommonProjectionCharts a.incl b.incl a.proj b.proj
      (atOnly (adelicImage Q.i) p) (chartMatrix ρ p) (chartMatrix τ p)
      (chartMatrix ρ' p) (chartMatrix τ' p)) := by
    let u := (atPlace F Y.B p).toMonoidHom
    let w := (atPlace F P.H p).toMonoidHom
    let u' := (atPlace F Z.B p).toMonoidHom
    let w' := (atPlace F Q.H p).toMonoidHom
    have hcomp : letI := chartNorm p; CompleteSpace (placeCompletion F p) := by
      let := chartNorm p
      let := (chartField_at p).1
      infer_instance
    cases p with
    | inl l =>
      let := chartNorm (F := F) (.inl l)
      let : CompleteSpace (placeCompletion F (.inl l)) := hcomp
      exact c.charts_over (K := placeCompletion F (.inl l)) hm hm' u w u' w' s t hs ht
        a b i hj v e he g hg d hd
    | inr l =>
      let := chartNorm (F := F) (.inr l)
      let : CompleteSpace (placeCompletion F (.inr l)) := hcomp
      exact c.charts_over (K := placeCompletion F (.inr l)) hm hm' u w u' w' s t hs ht
        a b i hj v e he g hg d hd
  obtain ⟨j⟩ := hc
  refine ⟨⟨j.k, j.d, j.kernel, j.origin, j.regular,
    (fun v => atOnlyEvaluation (Y.stabilizer x) p (j.lift v)), (fun v => s (j.sectionI v)),
    j.total, j.stable, j.quotient, j.reference, j.image, ?_, ?_, ?_, ?_,
    j.stable_det, j.reference_det, j.image_det, j.changeBasis⟩⟩
  · intro v
    change atOnlyEvaluation (Y.stabilizer x) p (j.total.param v) = _
    rw [j.total_eq, map_mul, a.incl_eq]
  · intro v
    change atOnlyEvaluation (adelicImage P.i) p (j.stable.param v) = _
    rw [← hs, j.stable_eq, map_mul, b.incl_eq]
  · intro v
    rw [j.quotient_eq]
    exact a.proj_eq _
  · intro v
    change atOnlyEvaluation (adelicImage c.j) p (j.image.param v) = _
    rw [← ht, j.image_eq, b.proj_eq]

end Enlargement.InnerProjection.Comparison

theorem specialProjectionLocalSlices : SpecialProjectionLocalSlicesStatement.{u} := by
  intro F _ _ G _ θ L D q M R P r N S Q y hy Y Z f α β h x z hx hz c
  obtain ⟨n, ρ, τ, hm⟩ := innerMatched D P Y
  obtain ⟨m, ρ', τ', hm'⟩ := innerMatched D Q Z
  refine ⟨n, m, ρ, τ, ρ', τ', hm, hm', fun p => ?_⟩
  obtain ⟨j⟩ := c.localCharts hy h hx hz hm hm' p
  exact j.slices

end Langlands.Stabilization.TwistedElliptic
