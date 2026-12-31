import Langlands.Stabilization.TwistedElliptic.AdelicRefinementCharts
import Langlands.Stabilization.TwistedElliptic.AdelicRefinementAway
import Langlands.Stabilization.TwistedElliptic.AdelicTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.TraceDensityChartField

/-! # Transport of central integration by one-place trace densities -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity CentralSequence
  Global.LocalModularCharacter Langlands.AlgebraicGeometry.PointTopology

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

attribute [local instance] identityChartPointsTopology identityChartPointsTopologicalGroup

namespace AdelicPair

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}
  {P : AdelicPair R} {Q : AdelicPair S}

private theorem modelsAt_infinite (P : AdelicPair R) (w : InfinitePlace F) :
    letI : NontriviallyNormedField w.Completion := infiniteCompletionNontriviallyNormedField w
    P.ModelsAt (K := w.Completion) (.inl w) (adeleProjection F (.inl w)) := by
  let : NontriviallyNormedField w.Completion := infiniteCompletionNontriviallyNormedField w
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  intro x U
  have := U.reductive.isAffineHom
  have : IsAffine U.J.X.left := isAffine_of_isAffineHom U.J.X.hom
  exact (P.stab_isPlacewise x).atOnly_of_model (.inl w) U.j U.closed U.range

private theorem modelsAt_finite (P : AdelicPair R) (w : FinitePlace F) :
    letI : NontriviallyNormedField (FiniteCompletion F w) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F w) (WithZero (Multiplicative ℤ))
    P.ModelsAt (K := FiniteCompletion F w) (.inr w) (adeleProjection F (.inr w)) := by
  let : NontriviallyNormedField (FiniteCompletion F w) :=
    Valued.toNontriviallyNormedField (FiniteCompletion F w) (WithZero (Multiplicative ℤ))
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  intro x U
  have := U.reductive.isAffineHom
  have : IsAffine U.J.X.left := isAffine_of_isAffineHom U.J.X.hom
  exact (P.stab_isPlacewise x).atOnly_of_model (.inr w) U.j U.closed U.range

namespace Refinement

variable (r : Q.Refinement P) {x y : Q.Rep} {p : Place F}

private theorem integrate_models {K : Type u} [NontriviallyNormedField K] [Algebra F K]
    [CompleteSpace K] [CharZero K] {f : 𝔸[F] →ₐ[F] K} {q : ℕ} (hf : ChartField K q)
    (hQ : Q.ModelsAt p f) (hP : P.ModelsAt p f)
    (s : Lie.AffinePoints r.K.toGrp K →ₜ* atOnly (⊤ : Subgroup (AdelicGroupPoints F r.K.toGrp)) p)
    (hs : ∀ y, Lie.affineMap r.K.toGrp f (s y).val = y)
    (hu : away (Q.stab x) p = away (Q.stab y) p)
    (hv : away (P.stab (r.rep x)) p = away (P.stab (r.rep y)) p)
    {dk : AdelicMeasure r.K.toGrp} (hdk : dk.IsHaarMeasure)
    {a : Measure (Q.stab x)} {b : Measure (Q.stab y)}
    {c : Measure (P.stab (r.rep x))} {d : Measure (P.stab (r.rep y))}
    [a.IsHaarMeasure] [b.IsHaarMeasure] [c.IsHaarMeasure] [d.IsHaarMeasure]
    {n m : ℕ} (ρ : MatrixRepresentation Q.H (Fin n)) (τ : MatrixRepresentation P.H (Fin m))
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ)
    (h₁ : ∀ C : Set (away (Q.stab x) p), IsCompact C → C ∈ 𝓝 1 →
      Agrees (projectedMatrix f ρ) q (atOnly (Q.stab x) p) (atOnly (Q.stab y) p)
        (Subtype.val '' C) (a.map Subtype.val) (b.map Subtype.val))
    (h₂ : ∀ C : Set (away (P.stab (r.rep x)) p), IsCompact C → C ∈ 𝓝 1 →
      Agrees (projectedMatrix f τ) q (atOnly (P.stab (r.rep x)) p) (atOnly (P.stab (r.rep y)) p)
        (Subtype.val '' C) (c.map Subtype.val) (d.map Subtype.val))
    (h : Integrates r.k r.π dk (a.map Subtype.val) (c.map Subtype.val)) :
    Integrates r.k r.π dk (b.map Subtype.val) (d.map Subtype.val) := by
  have := Q.reductive.isAffineHom
  have := Q.reductive.smooth
  have := P.reductive.isAffineHom
  have := P.reductive.smooth
  have ht := r.torus.isConnectedReductive_of_fieldSplitting
  have := ht.isAffineHom
  have := ht.smooth
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine r.K.toGrp.X.left := isAffine_of_isAffineHom r.K.toGrp.X.hom
  have hc := r.compatibleSlices hQ hP s hs ρ τ hρ hτ x y q
  exact hc.integrates r.ambient r.torus Q.reductive P.reductive hdk hf
    (projectedMatrix_one f ρ) (projectedMatrix_mul f ρ)
    (projectedMatrix_one f τ) (projectedMatrix_mul f τ)
    (Q.stab_isPlacewise x) (Q.stab_isPlacewise y)
    (P.stab_isPlacewise (r.rep x)) (P.stab_isPlacewise (r.rep y))
    (Q.isClosed_stab x) (Q.isClosed_stab y)
    (P.isClosed_stab (r.rep x)) (P.isClosed_stab (r.rep y))
    hu hv (r.stab_comap y) h₁ h₂ h

theorem integrates_of_density (hu : away (Q.stab x) p = away (Q.stab y) p)
    (hv : away (P.stab (r.rep x)) p = away (P.stab (r.rep y)) p)
    {dk : AdelicMeasure r.K.toGrp} (hdk : dk.IsHaarMeasure)
    {a : Measure (Q.stab x)} {b : Measure (Q.stab y)}
    {c : Measure (P.stab (r.rep x))} {d : Measure (P.stab (r.rep y))}
    [a.IsHaarMeasure] [b.IsHaarMeasure] [c.IsHaarMeasure] [d.IsHaarMeasure]
    (h₁ : Q.DensityAt x y p a b) (h₂ : P.DensityAt (r.rep x) (r.rep y) p c d)
    (h : Integrates r.k r.π dk (a.map Subtype.val) (c.map Subtype.val)) :
    Integrates r.k r.π dk (b.map Subtype.val) (d.map Subtype.val) := by
  have := r.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine r.K.toGrp.X.left := isAffine_of_isAffineHom r.K.toGrp.X.hom
  obtain ⟨n,ρ,hρ⟩ := Q.exists_closedRepresentation
  obtain ⟨m,τ,hτ⟩ := P.exists_closedRepresentation
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion := infiniteCompletionNontriviallyNormedField w
    have : CharZero w.Completion := charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
    exact r.integrate_models (K := w.Completion) (ChartField.infinitePlace w)
      (Q.modelsAt_infinite w) (P.modelsAt_infinite w) (singlePoint r.K.toGrp (.inl w))
      (atPlace_ofPlace_same F r.K.toGrp (.inl w)) hu hv hdk ρ τ hρ hτ
      (h₁ n ρ hρ) (h₂ m τ hτ) h
  | inr w =>
    let : NontriviallyNormedField (FiniteCompletion F w) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F w) (WithZero (Multiplicative ℤ))
    exact r.integrate_models (K := FiniteCompletion F w) (ChartField.finitePlace w)
      (Q.modelsAt_finite w) (P.modelsAt_finite w) (singlePoint r.K.toGrp (.inr w))
      (atPlace_ofPlace_same F r.K.toGrp (.inr w)) hu hv hdk ρ τ hρ hτ
      (h₁ n ρ hρ) (h₂ m τ hτ) h

end Refinement
end AdelicPair

/-- Central integration is preserved by changing a representative at one place
with the prescribed trace densities on both levels of a refinement. -/
theorem centralDensityStep : CentralDensityStepStatement.{u} := by
  intro F _ _ G hG θ p _ S Q R P r x y z w v hx hy hu
  have hz : r.rep x = z := Subtype.ext hx
  have hw : r.rep y = w := Subtype.ext hy
  subst z w
  have hv := r.away_eq hu
  refine ⟨hv, ?_⟩
  intro dk a b c d hdk ha hb hc hd h₁ h₂ h
  exact r.integrates_of_density hu hv hdk h₁ h₂ h

end Langlands.Stabilization.TwistedElliptic
