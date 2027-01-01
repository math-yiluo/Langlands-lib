import Langlands.Stabilization.TwistedElliptic.ProjectionChartConstruction
import Langlands.Stabilization.TwistedElliptic.SpecialProjectionModel
import Langlands.Stabilization.TwistedElliptic.SpecialProjectionRestriction

/-! # Matrix charts for a special projection over a complete field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer TraceDensity Global.LocalModularCharacter

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 80000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {F K : Type u} [Field F] [NumberField F] [NontriviallyNormedField K] [Algebra F K]
  {n m : ℕ}

namespace TraceDensity

variable {B H : GroupScheme (Spec (CommRingCat.of F))}
  {J : GroupScheme (Spec (CommRingCat.of K))} {T : Subgroup (AdelicGroupPoints F H)}
  (r : AdelicGroupPoints F H →* Lie.AffinePoints H K) (ρ : MatrixRepresentation H (Fin n))

/-- Evaluate an ambient adelic matrix function through a homomorphism to local points. -/
def evaluatedMatrix (x : AdelicGroupPoints F H) : Matrix (Fin n) (Fin n) K :=
  (ρ.affineMatrix (CommAlgCat.of F K) (r x)).val

theorem realizes_model (i : J ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj H)
    (e : Lie.AffinePoints J K ≃ₜ* T) (he : ∀ x, r (e x).val = modelMap K i x) :
    Realizes e (evaluatedMatrix r ρ) ((ρ.pullAlong (algebraBaseMap F K)).restrict i) := by
  refine ⟨?_, fun x y => ?_, fun x => ?_⟩
  · rw [evaluatedMatrix, map_one, map_one, Units.val_one]
  · simp only [evaluatedMatrix, map_mul, Units.val_mul]
  · rw [evaluatedMatrix, he, modelMap_matrix]

theorem realizes_image (i : B ⟶ H)
    (e : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj B) K ≃ₜ* T)
    (he : ∀ x, r (e x).val = B.affinePointsTarget i (CommAlgCat.of F K)
      (Lie.affineBaseChangeEquiv F K B K x)) :
    Realizes e (evaluatedMatrix r ρ) ((ρ.restrict i).pullAlong (algebraBaseMap F K)) := by
  refine ⟨?_, fun x y => ?_, fun x => ?_⟩
  · rw [evaluatedMatrix, map_one, map_one, Units.val_one]
  · simp only [evaluatedMatrix, map_mul, Units.val_mul]
  · rw [evaluatedMatrix, he, MatrixRepresentation.affineMatrix_pullAlong,
      affinePointsTarget_apply, MatrixRepresentation.affineMatrix_restrict]

end TraceDensity

namespace Enlargement.InnerProjection.Comparison

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {f : InnerProjection Y Z}
  {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
  {ρ' : MatrixRepresentation Z.B (Fin m)} {τ' : MatrixRepresentation Q.H (Fin m)}
  {A : Subgroup (AdelicGroupPoints F Y.B)} {B : Subgroup (AdelicGroupPoints F P.H)}
  {A' : Subgroup (AdelicGroupPoints F Z.B)} {B' C : Subgroup (AdelicGroupPoints F Q.H)}
  {J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J.X.hom] [IsAffineHom P.I.X.hom]
  {E : Type u} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]
  [CompleteSpace K]

local notation "V" => CommAlgCat.of F K

theorem charts_over (c : f.Comparison y) (h : Y.Matched ρ τ) (h' : Z.Matched ρ' τ')
    (u : AdelicGroupPoints F Y.B →* Lie.AffinePoints Y.B K)
    (w : AdelicGroupPoints F P.H →* Lie.AffinePoints P.H K)
    (u' : AdelicGroupPoints F Z.B →* Lie.AffinePoints Z.B K)
    (w' : AdelicGroupPoints F Q.H →* Lie.AffinePoints Q.H K)
    (s : B →* Lie.AffinePoints P.I K) (t : B' →* Lie.AffinePoints c.J K)
    (hs : ∀ g, P.I.affinePointsTarget P.i V (s g) = w g.val)
    (ht : ∀ g, c.J.affinePointsTarget c.j V (t g) = w' g.val)
    (a : RestrictedProjection (GroupScheme.affinePointsTarget c.K.toGrp c.k V)
      (Y.B.affinePointsTarget f.hom V) (u.comp A.subtype) (u'.comp A'.subtype))
    (b : RestrictedProjection (GroupScheme.affinePointsTarget c.K.toGrp c.l V)
      (P.I.affinePointsTarget c.π V) s t)
    (i : J ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj Y.B) (hj : Smooth J.X.hom)
    (v : Y.TangentRecovery i E)
    (e : Lie.AffinePoints J K ≃ₜ* A) (he : ∀ x, u (e x).val = modelMap K i x)
    (g : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.I) K ≃ₜ* B)
    (hg : ∀ x, w (g x).val = P.I.affinePointsTarget P.i V (Lie.affineBaseChangeEquiv F K P.I K x))
    (d : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj Q.I) K ≃ₜ* C)
    (hd : ∀ x, w' (d x).val = Q.I.affinePointsTarget Q.i V (Lie.affineBaseChangeEquiv F K Q.I K x)) :
    Nonempty (CommonProjectionCharts a.incl b.incl a.proj b.proj C (evaluatedMatrix u ρ)
      (evaluatedMatrix w τ) (evaluatedMatrix u' ρ') (evaluatedMatrix w' τ')) := by
  have := Y.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have := Q.connected.isAffineHom
  have := c.reductive.isAffineHom
  have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.I).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd P.I.X.hom (algebraBaseMap F K)))
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj Q.I).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd Q.I.X.hom (algebraBaseMap F K)))
  have : IsAffine ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.I).X.left :=
    isAffine_of_isAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.I).X.hom
  have : IsAffine ((GroupScheme.baseChange (algebraBaseMap F K)).obj Q.I).X.left :=
    isAffine_of_isAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj Q.I).X.hom
  have hq := realizes_image w (τ'.restrict f.base.hom) P.i g hg
  rw [MatrixRepresentation.restrict_comp, ← c.square, ← MatrixRepresentation.restrict_comp] at hq
  obtain ⟨hv⟩ := c.intertwining v h h'
  refine exists_commonProjectionCharts (ξ := ρ.restrict c.k) (τ := τ.restrict P.i)
    (δ := τ'.restrict c.j) (ν := τ'.restrict Q.i) a b hj c.stable c.torus P.connected c.reductive Q.connected
    c.e (c.ambient.1.comp h.1) (P.closedI.comp h.2.1) (c.closed.comp h'.2.1)
    (Q.closedI.comp h'.2.1) (realizes_model u ρ i e he) (realizes_model u (ρ'.restrict f.hom) i e he)
    (realizes_image w τ P.i g hg) hq (realizes_image w' τ' Q.i d hd) ?_ ?_ ?_ ?_ hv
  · intro x
    have hx : u (a.incl x).val = GroupScheme.affinePointsTarget c.K.toGrp c.k V x := a.incl_eq x
    rw [evaluatedMatrix, hx, affinePointsTarget_apply, MatrixRepresentation.affineMatrix_restrict]
  · intro x
    rw [evaluatedMatrix, ← hs, b.incl_eq, affinePointsTarget_apply, affinePointsTarget_apply,
      MatrixRepresentation.affineMatrix_restrict, MatrixRepresentation.affineMatrix_restrict]
  · intro x
    have hx : u' (a.proj x).val = Y.B.affinePointsTarget f.hom V (u x.val) := a.proj_eq x
    rw [evaluatedMatrix, evaluatedMatrix, hx, affinePointsTarget_apply,
      MatrixRepresentation.affineMatrix_restrict]
  · intro x
    rw [evaluatedMatrix, evaluatedMatrix, ← hs, ← ht, b.proj_eq,
      MatrixRepresentation.affineMatrix_restrict]
    simp only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, c.square]

end Enlargement.InnerProjection.Comparison
end Langlands.Stabilization.TwistedElliptic
