import Langlands.TraceFormula.TwistedParabolic.BasedStatement
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # The based action determined by a minimal pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T} {θ : G ≅ G}

/-- The square on the torus intertwines the two actions on cocharacters. -/
private theorem comp_square (e : T ≅ T) (he : i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ i)
    (z : cocharacterLattice T) :
    (CommGroupScheme.groupHom z ≫ i) ≫ θ.hom =
      CommGroupScheme.groupHom (cocharacterLattice.congr e z) ≫ i := by
  rw [Category.assoc, he, ← Category.assoc, cocharacterLattice.congr_apply]
  rfl

/-- Stability of the minimal Levi suffices for the restriction to the split torus. -/
private theorem restrict_torus [IsAffineHom G.X.hom] (hi : IsMaximalSplitTorus i)
    (h : Preserves θ (torusCentralizer i)) :
    ∃ e : T ≅ T, i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ i := by
  have hcomm : ∀ U : Over (Spec (CommRingCat.of F)), ∀ (x y : U ⟶ T.X),
      Commute (x ≫ (i ≫ θ.hom).hom.hom) (y ≫ i.hom.hom) := by
    intro U x y
    have hx : x ≫ i.hom.hom ∈ (torusCentralizer i).carrier U :=
      range_le_torusCentralizer i U ⟨x, rfl⟩
    unfold Preserves at h
    rw [h, SubgroupFunctor.mem_comap] at hx
    simpa only [Category.id_comp, Category.assoc, Grp.comp_hom_hom] using
      (mem_torusCentralizer i).mp hx U (𝟙 _) y
  obtain ⟨g, hg⟩ := hi.exists_factor_of_commute hi.1.1 (i ≫ θ.hom) hcomm
  let : IsIso g := (hi.comp_iso θ).2 T i hi.1 g hg
  exact ⟨CommGroupScheme.isoOfGroupIso (asIso g), hg.symm⟩

variable [IsAffineHom G.X.hom]

/-- Stability of the minimal parabolic makes the restriction preserve the simple roots. -/
private theorem based_exists (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (h : FixesPair i ν θ) : Nonempty (BasedAction i ν θ) := by
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨hp, hm, -⟩ := standardParabolicEndpoints F G hG T i hi ν hν
  obtain ⟨hP, hM⟩ := h
  rw [hm] at hM
  rw [hp] at hP
  obtain ⟨e, he⟩ := restrict_torus hi hM
  let eta := cocharacterLattice.congr e ν
  have heq : Dynamic.parabolic (CommGroupScheme.groupHom eta ≫ i) =
      Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i) := by
    unfold eta
    rw [← comp_square e he ν, Dynamic.parabolic_eq_comap_of_iso _ θ.symm]
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    unfold Preserves at hP
    have hh := congrArg (SubgroupFunctor.comap θ.inv) hP
    rw [← SubgroupFunctor.comap_comp, Iso.inv_hom_id, SubgroupFunctor.comap_id] at hh
    exact hh
  have heta := (isGenericCocharacter_of_transport_iff e θ he ν).mpr hν
  have hpos : positiveRelativeRoots i eta = positiveRelativeRoots i ν := by
    ext α
    change (α ∈ relativeRoots i ∧ 0 < _) ↔ (α ∈ relativeRoots i ∧ 0 < _)
    apply and_congr_right
    intro hα
    have h₁ := RelativeRoot.nonnegative_rootSupport_of_parabolic_le hi.1.1 i eta ν heq.le α hα
    have h₂ := RelativeRoot.nonnegative_rootSupport_of_parabolic_le hi.1.1 i ν eta heq.ge α hα
    exact ⟨fun h => lt_of_le_of_ne (h₁ h.le) (hν α hα).symm,
      fun h => lt_of_le_of_ne (h₂ h.le) (heta α hα).symm⟩
  have hs : simpleRelativeRoots i eta = simpleRelativeRoots i ν := by
    simp only [simpleRelativeRoots, hpos]
  refine ⟨⟨e, he, fun a => ?_⟩⟩
  conv_lhs => rw [← hs]
  exact simpleRelativeRoots_mem_of_transport_iff e θ he ν a

/-- For any based action, the transported standard cocharacter computes all three images. -/
private theorem transports (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (b : BasedAction i ν θ) : b.Transports := by
  intro J hJ
  obtain ⟨⟨z, hz⟩, hz'⟩ := standardCocharacter F G hG T i hi ν hν J hJ
  let w := cocharacterLattice.congr b.torus z
  have hw : IsStandardCocharacter i ν (b.image J) w := by
    refine ⟨b.image_subset hJ, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact (latticePairing_congr b.torus a z).trans (hz.2.1 a ha)
    · intro a ha h
      obtain ⟨c, rfl⟩ := (characterLattice.congr b.torus).surjective a
      unfold w
      rw [latticePairing_congr]
      exact hz.2.2 c ((b.simple c).mp ha) (fun hc => h ⟨c, hc, rfl⟩)
  obtain ⟨hp, hm, hn⟩ := hz' z hz
  obtain ⟨hp', hm', hn'⟩ :=
    (standardCocharacter F G hG T i hi ν hν _ (b.image_subset hJ)).2 w hw
  rw [hp, hm, hn, hp', hm', hn', ← comp_square b.torus b.square z]
  exact ⟨Dynamic.parabolic_eq_comap_of_iso _ θ, Dynamic.centralizer_eq_comap_of_iso _ θ,
    Dynamic.unipotent_eq_comap_of_iso _ θ⟩

/-- An automorphism fixing the minimal pair induces a based action, and every such
action transports the standard parabolics, Levis and unipotent radicals. -/
theorem based : BasedStatement.{u} := by
  intro F _ G _ hG T i hi ν hν θ h
  exact ⟨based_exists hG hi hν h, transports hG hi hν⟩

end Langlands.TraceFormula.TwistedParabolic
