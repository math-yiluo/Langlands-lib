import Langlands.Stabilization.TwistedElliptic.InnerOutsideDescent
import Langlands.Stabilization.TwistedElliptic.TraceDensityPlacewise

/-! # Placewise description of the adelic stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {B H I : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

namespace TraceDensity

theorem adele_eq_zero_iff (a : AdeleRing (𝓞 F) F) :
    a = 0 ↔ ∀ p : Place F, adeleProjection F p a = 0 := by
  constructor
  · rintro rfl p
    exact map_zero _
  · exact fun h => Prod.ext (funext fun w => h (.inl w)) (FiniteAdeleRing.ext _ fun v => h (.inr v))

theorem adelicImage_isPlacewise [IsAffine I.X.left] [IsAffine H.X.left]
    (i : I ⟶ H) (hi : IsClosedSubgroup i) :
    IsPlacewise (adelicImage i) (fun p => (I.affinePointsTarget i (placeCompletion F p)).range) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  intro g
  refine (mem_range_affinePointsTarget_iff i (CommAlgCat.of F (AdeleRing (𝓞 F) F)) g).trans ?_
  simp only [mem_range_affinePointsTarget_iff, atPlace_evaluation, adele_eq_zero_iff]
  exact ⟨fun h p a ha => h a ha p, fun h a ha p => h p a ha⟩

end TraceDensity

namespace GeometricTransport

theorem eq_zero_iff_specialize (a : GeomAdeles F) :
    a = 0 ↔ ∀ p : Place F, specialize p a = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  have key (p : Place F) : TensorProduct.equivFinsuppOfBasisLeft b (specialize p a) =
      Finsupp.mapRange (adeleProjection F p) (map_zero _) (TensorProduct.equivFinsuppOfBasisLeft b a) := by
    induction a using TensorProduct.inductionOn with
    | tmul k m =>
      ext i
      simp [specialize, map_smul]
    | add a₁ a₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
      exact (Finsupp.mapRange_add (map_add (adeleProjection F p)) _ _).symm
  constructor
  · rintro rfl p
    exact map_zero _
  · intro h
    apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
    rw [map_zero]
    ext i
    apply (TraceDensity.adele_eq_zero_iff _).mpr
    intro p
    have hp := key p
    rw [h, map_zero] at hp
    exact DFunLike.congr_fun hp.symm i

theorem mem_range_iff_specialize [IsAffine I.X.left] [IsAffine H.X.left]
    (i : I ⟶ H) (hi : IsClosedSubgroup i) (w : WidePoints H) :
    w ∈ (wideMap i).range ↔ ∀ p : Place F,
      Lie.affineMap H ((specialize p).restrictScalars F) w ∈
        (I.affinePointsTarget i (CommAlgCat.of F (K ⊗[F] (placeCompletion F p)))).range := by
  have : IsClosedImmersion i.hom.hom.left := hi
  refine (mem_range_affinePointsTarget_iff i (CommAlgCat.of F (GeomAdeles F)) w).trans ?_
  simp only [mem_range_affinePointsTarget_iff, eq_zero_iff_specialize]
  have he (p : Place F) (a : Γ(H.X.left, ⊤)) :=
    H.affinePointEvaluation_map (CommAlgCat.ofHom ((specialize p).restrictScalars F)) w a
  exact ⟨fun h p a ha => (he p a).trans (h a ha p),
    fun h a ha p => (he p a).symm.trans (h p a ha)⟩

end GeometricTransport

namespace Enlargement.Inner

open GeometricTransport

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} (Y : P.Inner D) (x : WidePoints P.H)

/-- Local points whose geometric transports lie in the image of the
stabilizer after conjugation by the specialization of `x`. -/
def localStabilizer (p : Place F) : Subgroup (PlaceGroupPoints F Y.B p) :=
  let A := K ⊗[F] (placeCompletion F p)
  let z := Lie.affineMap P.H ((specialize p).restrictScalars F) x
  (P.I.affinePointsTarget P.i (CommAlgCat.of F A)).range.comap
    ((MulAut.conj z).toMonoidHom.comp ((transport Y.e A).toMonoidHom.comp
      (Lie.affineMap Y.B Algebra.TensorProduct.includeRight)))

theorem stabilizer_isPlacewise : TraceDensity.IsPlacewise (Y.stabilizer x) (Y.localStabilizer x) := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  intro g
  rw [Y.mem_stabilizer, mem_range_iff_specialize P.i P.closedI]
  apply forall_congr'
  intro p
  change Lie.affineMap P.H ((specialize p).restrictScalars F)
    (x * transport Y.e _ (extend Y.B g) * x⁻¹) ∈ _ ↔ _
  rw [map_mul, map_mul, map_inv, ← transport_natural, specialize_extend]
  rfl

end Enlargement.Inner
end Langlands.Stabilization.TwistedElliptic
