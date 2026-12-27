import Langlands.Stabilization.TwistedElliptic.AdelicPairTori
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationMap
import Langlands.Stabilization.TwistedElliptic.ChangeEnlargement
import Langlands.Stabilization.TwistedElliptic.AmbientContinuity

/-! # The adelic class map and the geometric inputs to abelianization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

theorem wideCoverTorus_of_centralProduct (hd : WideCentralProductCoverTorusStatement.{u}) :
    WideCoverTorusStatement.{u} := by
  intro F _ _ H D C T d π t hπ ht x
  have hc : IsClosedSubgroup (𝟙 H) := by
    change IsClosedImmersion (𝟙 H.X.left)
    infer_instance
  have ho : IsOpenImmersion (𝟙 H.X.left) := inferInstance
  have hfull : ∀ (U : Over (Spec (CommRingCat.of F))) (y : U ⟶ H.X),
      y ∈ (SubgroupFunctor.range (𝟙 H)).carrier U := fun _ y => ⟨y, Category.comp_id y⟩
  have hx := hd (𝟙 H) (𝟙 H) (𝟙 H) d π t hπ.isConnectedReductive hc hc le_rfl ho hπ
    (by
      intro U y _
      refine ⟨U, 𝟙 U, ?_, ?_, ?_, 1, y, (center H).carrier U |>.one_mem, ?_⟩
      · change Flat (𝟙 U.left)
        infer_instance
      · change Surjective (𝟙 U.left)
        infer_instance
      · change LocallyOfFinitePresentation (𝟙 U.left)
        infer_instance
      · change 𝟙 U ≫ y = 1 * (y ≫ 𝟙 _)
        simp)
    ht.1 ht.2.1 (fun U {_} _ => hfull U _)
    (fun T' t' f hT hcl _ => ht.2.2 T' t' f hT hcl) x ⟨x, Category.comp_id x⟩
  simpa only [Category.comp_id] using hx

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}
  (P : AdelicPair R) (hc : P.Comparison)
  (ha : LiftedConjugationStatement.{u}) (hd : WideCentralProductCoverTorusStatement.{u})

namespace AdelicPair

/-- The class computed in one connected enlargement, using any representative
of the fixed coset and any compatible toral defects. -/
def cosetAb (c : AdelicCoset i) : R.AdelicH0 :=
  (existsUnique_cosetClass ha hd P.stable_torus_maximal P.cover_torus_preimage
    (P.stable_fixes_torus ha) (P.ambient_fixes_torus ha) (P.liftedConjugation_map ha) hc c).choose

theorem hasAb_iff_cosetAb (ht : GeomAdelicTorsorStatement.{u}) (c : AdelicCoset i)
    (z : R.AdelicH0) : R.HasAb c z ↔ P.cosetAb hc ha hd c = z := by
  rw [P.hasAb_iff_cosetClass ht]
  have h := existsUnique_cosetClass ha hd P.stable_torus_maximal P.cover_torus_preimage
    (P.stable_fixes_torus ha) (P.ambient_fixes_torus ha) (P.liftedConjugation_map ha) hc c
  refine ⟨fun hz => h.unique h.choose_spec.1 hz, ?_⟩
  rintro rfl
  exact h.choose_spec.1

include P hc ha hd in
theorem abelianization (ht : GeomAdelicTorsorStatement.{u})
    (hn : AdelicCoverTorusProductNhdsStatement.{u}) : R.Abelianization := by
  refine ⟨?_, ?_, R.exists_continuousAmbientHom P ha (P.ambient_fixes_torus ha)
    (wideCoverTorus_of_centralProduct hd) hn, AdelicCoset.existsUnique_isTranslate, ?_⟩
  · intro Q x hx
    refine ⟨Q.nonempty_factors hd Q.stable_torus_maximal x hx, ?_⟩
    intro B
    exact ⟨B.exists_represents Q.cover_torus_preimage ha (Q.stable_fixes_torus ha)
      (Q.ambient_fixes_torus ha) (Q.liftedConjugation_map ha),
      fun _ _ => B.triple_mem_cycles ha (Q.stable_fixes_torus ha) (Q.ambient_fixes_torus ha)
        (Q.liftedConjugation_map ha)⟩
  · intro c
    exact ⟨P.cosetAb hc ha hd c, (P.hasAb_iff_cosetAb hc ha hd ht c _).mpr rfl,
      fun z hz => ((P.hasAb_iff_cosetAb hc ha hd ht c z).mp hz).symm⟩
  · intro c c' g z y e hz hy
    exact TorusResolution.hasAb_translate ha (fun Q => Q.ambient_fixes_torus ha) e hz hy

end AdelicPair

/-- Reduction to the comparison of adelic cosets, geometric torsor triviality,
lifted conjugation, geometric decomposition and the adelic neighborhood theorem. -/
theorem adelicAbelianization_of_geometric_inputs (hc : AdelicCosetStatement.{u})
    (ht : GeomAdelicTorsorStatement.{u}) (ha : LiftedConjugationStatement.{u})
    (hd : WideCentralProductCoverTorusStatement.{u}) (hn : AdelicCoverTorusProductNhdsStatement.{u}) :
    AdelicAbelianizationStatement.{u} := by
  intro F _ _ G hG θ p hp R
  obtain ⟨⟨P⟩, hP⟩ := (hc hG θ p hp).2 R
  exact P.abelianization (hP P) ha hd ht hn

end Langlands.Stabilization.TwistedElliptic
