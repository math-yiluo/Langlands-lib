import Langlands.Stabilization.TwistedElliptic.AdelicAbelianizationReduction
import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementProof
import Langlands.Stabilization.TwistedElliptic.AdelicCosetComparisonProof
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.WideCentralProductCoverTorusProof
import Langlands.Global.AdelicCoverTorusProductNhdsProof

/-! # Well-definedness of adelic abelianization for the stable homogeneous space -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- The comparison coset for two enlargements is under the auxiliary central
torus. A point of that coset transfers all the data of a class to `P`. -/
theorem AdelicPair.cosetClass_of_hasAb {F : Type u} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}
    (P : AdelicPair R) {c : AdelicCoset i} {z : R.AdelicH0} (hz : R.HasAb c z) :
    P.CosetClass c z := by
  obtain ⟨Q, x, hx, B, hB⟩ := hz
  obtain ⟨y, h⟩ := GeomAdelicCoset.nonempty_of_isTorus P.torus P.closedZ
    (Q.comparisonCoset P x)
  change AdelicPair.Aligned Q P (𝟙 _ ≫ x) y at h
  rw [Category.id_comp] at h
  exact ⟨y, h.presents hx, B.transfer h, B.transfer_represents h hB⟩

/-- Adelic abelianization is independent of all choices and equivariant for
right translation via the continuous ambient class homomorphism. -/
theorem adelicAbelianization : AdelicAbelianizationStatement.{u} := by
  intro F _ _ G hG θ p hp R
  obtain ⟨P⟩ := adelicEnlargement hG θ p hp R
  have ha : LiftedConjugationStatement.{u} := liftedConjugation
  have hd : WideCentralProductCoverTorusStatement.{u} := wideCentralProductCoverTorus
  refine ⟨?_, ?_, R.exists_continuousAmbientHom P ha (P.ambient_fixes_torus ha)
    wideCoverTorus adelicCoverTorusProductNhds, AdelicCoset.existsUnique_isTranslate, ?_⟩
  · intro Q x hx
    refine ⟨Q.nonempty_factors hd Q.stable_torus_maximal x hx, ?_⟩
    intro B
    exact ⟨B.exists_represents Q.cover_torus_preimage ha (Q.stable_fixes_torus ha)
      (Q.ambient_fixes_torus ha) (Q.liftedConjugation_map ha),
      fun _ _ => B.triple_mem_cycles ha (Q.stable_fixes_torus ha) (Q.ambient_fixes_torus ha)
        (Q.liftedConjugation_map ha)⟩
  · intro c
    obtain ⟨z, hz, hu⟩ := AdelicPair.existsUnique_cosetClass ha hd P.stable_torus_maximal
      P.cover_torus_preimage (P.stable_fixes_torus ha) (P.ambient_fixes_torus ha)
      (P.liftedConjugation_map ha) (adelicComparison R P) c
    exact ⟨z, ⟨P, hz⟩, fun z' hz' => hu z' (P.cosetClass_of_hasAb hz')⟩
  · intro c c' g z y e hz hy
    exact TorusResolution.hasAb_translate ha (fun Q => Q.ambient_fixes_torus ha) e hz hy

end Langlands.Stabilization.TwistedElliptic
