import Langlands.Stabilization.TwistedElliptic.RightTranslationClass
import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacterReductionProof
import Langlands.Stabilization.TwistedElliptic.WideCoverTorus
import Langlands.Global.AdelicCoverTorusProductNhdsStatement
import Langlands.Global.AdelicGroupPolish
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Continuity of ambient adelic abelianization -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter Set
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- A continuous parametrization by a sigma-compact space, with range a neighbourhood of
one, suffices to test continuity of a homomorphism out of a Hausdorff Baire group. -/
theorem continuous_of_comp_of_range_mem_nhds
    {X G H : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BaireSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : X → G) (hf : Continuous f) (hr : range f ∈ 𝓝 (1 : G))
    (a : G →* H) (ha : Continuous (a ∘ f)) : Continuous a := by
  have hc (n : ℕ) : IsClosed (f '' compactCovering X n) :=
    ((isCompact_compactCovering X n).image hf).isClosed
  obtain ⟨n, g, hg⟩ : ∃ n, (interior (f '' compactCovering X n)).Nonempty := by
    by_contra! he
    have hn (n : ℕ) : IsNowhereDense (f '' compactCovering X n) := by
      rw [IsNowhereDense, (hc n).closure_eq]
      exact he n
    have hu := interior_iUnion_eq_empty_of_isClosed_nat hc hn
    rw [← image_iUnion, iUnion_compactCovering, image_univ] at hu
    exact Set.nonempty_iff_ne_empty.mp ⟨1, mem_interior_iff_mem_nhds.mpr hr⟩ hu
  have hag : ContinuousAt a g := by
    intro U hU
    change a ⁻¹' U ∈ 𝓝 g
    obtain ⟨V, hVU, hV, hgV⟩ := mem_nhds_iff.mp hU
    have hK := (isCompact_compactCovering X n).inter_right
      (hV.preimage ha).isClosed_compl
    have hmiss : g ∈ (f '' (compactCovering X n ∩ ((a ∘ f) ⁻¹' V)ᶜ))ᶜ := by
      rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx hgV
    filter_upwards [mem_interior_iff_mem_nhds.mp hg,
      (hK.image hf).isClosed.isOpen_compl.mem_nhds hmiss] with y hy hy'
    obtain ⟨x, hx, rfl⟩ := hy
    apply hVU
    by_contra hn
    exact hy' ⟨x, ⟨hx, hn⟩, rfl⟩
  apply continuous_of_continuousAt_one a
  have hmul : ContinuousAt (fun x : G => g * x) 1 := continuousAt_const.mul continuousAt_id
  have hh : ContinuousAt (fun x => (a g)⁻¹ * a (g * x)) 1 :=
    continuousAt_const.mul ((show ContinuousAt a (g * 1) by rwa [mul_one]).comp hmul)
  simpa only [map_mul, inv_mul_cancel_left] using hh

namespace TorusResolution

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] (R : TorusResolution i)

theorem hasAmbientAb_cover (X : AdelicGroupPoints F R.CG) :
    R.HasAmbientAb (R.CG.affinePointsTarget (R.πG ≫ R.dG) (CommAlgCat.of F 𝔸[F]) X) 1 := by
  refine ⟨extend R.CG X, 1, 1, ?_, ?_, ?_⟩
  · rw [map_one, mul_one]
    simp only [extend, wideMap, Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]
  · intro σ
    simp [action_extend]
  · exact ⟨R.ambient.cycles.one_mem, map_one R.ambient.classOf⟩

theorem continuous_ambientHom (hn : AdelicCoverTorusProductNhdsStatement.{u})
    (a : AdelicGroupPoints F G →* R.AmbientH0)
    (ha : ∀ g z, R.HasAmbientAb g z ↔ a g = z) : Continuous a := by
  have hC := R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have hG := R.coverG.isConnectedReductive
  have : IsAffineHom R.CG.X.hom := hC.isAffineHom
  have : Smooth R.CG.X.hom := hC.smooth
  have : IsAffine R.CG.X.left := isAffine_of_isAffineHom R.CG.X.hom
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := SplittingAssembly.isAffine_of_isTorus R.T.toGrp R.maxT.1
  have := R.maxT.1.smooth
  let f := R.CG.affinePointsTarget (R.πG ≫ R.dG) (CommAlgCat.of F 𝔸[F])
  let t := GroupScheme.affinePointsTarget R.T.toGrp R.t (CommAlgCat.of F 𝔸[F])
  let p := fun x : AdelicGroupPoints F R.CG × AdelicGroupPoints F R.T.toGrp => f x.1 * t x.2
  have hp : Continuous p :=
    ((R.CG.continuous_affinePointsTarget _ _).comp continuous_fst).mul
      ((GroupScheme.continuous_affinePointsTarget R.T.toGrp _ _).comp continuous_snd)
  have hr : range p ∈ 𝓝 (1 : AdelicGroupPoints F G) := by
    filter_upwards [hn R.dG R.πG R.t R.coverG R.maxT] with g hg
    obtain ⟨X, s, hx⟩ := hg
    exact ⟨(X, s), hx⟩
  refine continuous_of_comp_of_range_mem_nhds p hp hr a ?_
  have he : a ∘ p = R.ambientEdge ∘ Prod.snd := by
    funext x
    change a (f x.1 * t x.2) = R.ambientEdge x.2
    rw [map_mul, (ha _ _).mp (R.hasAmbientAb_cover x.1), one_mul]
    exact (ha _ _).mp (R.hasAmbientAb_ambientEdge x.2)
  rw [he]
  exact (CoinducedGroupTopology.continuous_map R.ambientEdge rfl).comp continuous_snd

variable (P : AdelicPair R) (ha : LiftedConjugationStatement.{u})
    (hT : ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
      LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))
    (hd : WideCoverTorusStatement.{u}) (hn : AdelicCoverTorusProductNhdsStatement.{u})

/-- The ambient abelianization homomorphism, continuous for the coinduced group topology. -/
def ambientAbHom : AdelicGroupPoints F G →ₜ* R.AmbientH0 :=
  let e := exists_ambientHom ha hT (hd R.dG R.πG R.t R.coverG R.maxT)
  ⟨e.choose, R.continuous_ambientHom hn e.choose e.choose_spec⟩

theorem hasAmbientAb_iff_ambientAbHom (g : AdelicGroupPoints F G) (z : R.AmbientH0) :
    R.HasAmbientAb g z ↔ R.ambientAbHom P ha hT hd hn g = z :=
  (exists_ambientHom ha hT (hd R.dG R.πG R.t R.coverG R.maxT)).choose_spec g z

include P ha hT hd hn in
theorem exists_continuousAmbientHom :
    ∃ a : AdelicGroupPoints F G →ₜ* R.AmbientH0, ∀ g z, R.HasAmbientAb g z ↔ a g = z := by
  exact ⟨R.ambientAbHom P ha hT hd hn, R.hasAmbientAb_iff_ambientAbHom P ha hT hd hn⟩

end TorusResolution
end Langlands.Stabilization.TwistedElliptic
