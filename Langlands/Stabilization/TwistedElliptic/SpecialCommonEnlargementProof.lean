import Langlands.Stabilization.TwistedElliptic.EnlargementInnerProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentralDescent
import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates
import Langlands.Stabilization.TwistedElliptic.EnlargementAdelicFactors
import Langlands.Stabilization.TwistedElliptic.SpecialProjectionReduction
import Langlands.Stabilization.TwistedElliptic.CommonEnlargementProof
import Langlands.GroupScheme.Descent.AffineFppfQuotient
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.ConnectedKernelGeometry
import Langlands.GroupScheme.KernelRepresentativeTransport
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.HomImage

/-! # Common enlargement of two special models -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisH1 TorusResolution WeylPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] [NumberField F]
  {G I : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}

namespace Enlargement

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Descent into an inner form, expressed in the coordinates of the ambient group. -/
private theorem inner_lift (Y : P.Inner D) [Smooth I.X.hom] [IsAffineHom I.X.hom]
    (f : overClosure I ⟶ overClosure P.H)
    (hf : ∀ (σ : Gal F) (x : Geom I),
      atGeom f (σ • x) = onPoints P.j (D.u σ) * (σ • atGeom f x) * (onPoints P.j (D.u σ))⁻¹) :
    ∃ p : I ⟶ Y.B, (bc).map p ≫ Y.e.hom = f := by
  have := Y.reductive.isAffineHom
  have he (x : Geom I) : geomIso Y.e (atGeom (f ≫ Y.e.inv) x) = atGeom f x := by
    rw [geomIso_eq_atGeom, ← atGeom_comp', Category.assoc, Y.e.inv_hom_id, Category.comp_id]
  have h : ∀ (σ : Gal F) (x : Geom I),
      atGeom (f ≫ Y.e.inv) (σ • x) = σ • atGeom (f ≫ Y.e.inv) x := by
    intro σ x
    apply (geomIso Y.e).injective
    rw [he, Y.descent, he, hf]
  obtain ⟨p, hp⟩ := descends_of_geom_equivariant _ h
  exact ⟨p, by rw [hp, Category.assoc, Y.e.inv_hom_id, Category.comp_id]⟩

private theorem inner_map (Y : P.Inner D) (Z : Q.Inner D) (π : P.H ⟶ Q.H)
    (hj : P.j ≫ π = Q.j) :
    ∃ p : Y.B ⟶ Z.B, (bc).map p ≫ Z.e.hom = Y.e.hom ≫ (bc).map π := by
  have := Y.reductive.isAffineHom
  have := Y.reductive.smooth
  apply inner_lift
  intro σ x
  rw [atGeom_comp', atGeom_comp', ← onPoints_eq_atGeom, ← onPoints_eq_atGeom,
    ← geomIso_eq_atGeom, ← geomIso_eq_atGeom, Y.descent]
  simp only [map_mul, map_inv, onPoints_smul, ← EllipticTransport.onPoints_comp, hj]

private theorem inner_compatible (Y : P.Inner D) (Z : Q.Inner D) (π : P.H ⟶ Q.H)
    (p : Y.B ⟶ Z.B) (hp : (bc).map p ≫ Z.e.hom = Y.e.hom ≫ (bc).map π)
    (c : AdelicGroupPoints F Y.B) :
    Z.wide (extend Z.B (AdelicGroupPoints.map F Y.B Z.B p c)) =
      wideMap π (Y.wide (extend Y.B c)) := by
  have he : extend Z.B (AdelicGroupPoints.map F Y.B Z.B p c) = wideMap p (extend Y.B c) :=
    (Category.assoc _ c p.hom.hom).symm
  rw [he]
  change atWide Z.e.hom (wideMap p (extend Y.B c)) = wideMap π (atWide Y.e.hom (extend Y.B c))
  rw [← atWide_baseChange, ← atWide_comp, hp, atWide_comp, atWide_baseChange]

variable {K : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The conjugation discrepancy acts trivially on the central torus.
Consequently the original rational torus still maps into the inner form. -/
private theorem inner_central (Y : P.Inner D) (i : K.toGrp ⟶ P.H) (hK : IsTorus K.toGrp)
    (hi : IsClosedSubgroup i) (hc : SubgroupFunctor.range i ≤ center P.H) :
    ∃ k : K.toGrp ⟶ Y.B, IsClosedSubgroup k ∧ SubgroupFunctor.range k ≤ center Y.B ∧
      (bc).map k = (bc).map i ≫ Y.e.inv := by
  have hred := hK.isConnectedReductive_of_fieldSplitting
  have := hred.smooth
  have := hred.isAffineHom
  have := Y.reductive.isAffineHom
  have hz := (isCentral_iff_range_le_center i).mpr hc
  have he : ∀ (σ : Gal F) (x : Geom K.toGrp),
      atGeom ((bc).map i) (σ • x) =
        onPoints P.j (D.u σ) * (σ • atGeom ((bc).map i) x) * (onPoints P.j (D.u σ))⁻¹ := by
    intro σ x
    rw [← onPoints_eq_atGeom, ← onPoints_eq_atGeom, ← onPoints_smul,
      ← (EllipticTransport.central_commute hz (σ • x) (onPoints P.j (D.u σ))).eq,
      mul_inv_cancel_right]
  obtain ⟨k, hk⟩ := inner_lift Y _ he
  have heq : (bc).map k = (bc).map i ≫ Y.e.inv := by
    rw [← hk, Category.assoc, Y.e.hom_inv_id, Category.comp_id]
  obtain ⟨hsurj, hflat, _⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  refine ⟨k, ?_, ?_, heq⟩
  · have : IsAffine K.toGrp.X.left := isAffine_of_isAffineHom K.toGrp.X.hom
    have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
    apply IsClosedSubgroup.of_baseChange_of_isAffine (toAlgebraicClosure F)
    rw [heq]
    exact (hi.baseChange _).comp_iso Y.e.symm
  · apply (isCentral_iff_range_le_center k).mp
    apply IsCentral.of_baseChange (toAlgebraicClosure F)
    rw [heq]
    exact (hz.baseChange _).comp_iso Y.e.symm

/-- Reflect the quotient and the equality of kernel functors together. -/
private theorem inner_quotient (Y : P.Inner D) (Z : Q.Inner D)
    (i : K.toGrp ⟶ P.H) (π : P.H ⟶ Q.H)
    (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (k : K.toGrp ⟶ Y.B) (hk : IsClosedSubgroup k)
    (he : (bc).map k = (bc).map i ≫ Y.e.inv)
    (p : Y.B ⟶ Z.B) (hp : (bc).map p ≫ Z.e.hom = Y.e.hom ≫ (bc).map π) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range k) p := by
  have : Mono k.hom.hom := hk.mono_overHom
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  apply RelativeRoot.IsFppfQuotient.of_baseChange_iso (toAlgebraicClosure F) k p _ Z.e hp
  have h : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range ((bc).map i)) ((bc).map π) := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact hπ.baseChange _
  rw [he, ← Iso.symm_hom Y.e, SubgroupFunctor.range_comp_iso]
  exact h.comapIso Y.e.symm

omit [NumberField F] in
private theorem connected_of_torus_kernel (p : I ⟶ G) (k : K.toGrp ⟶ I)
    (hK : IsTorus K.toGrp) (hk : IsClosedSubgroup k)
    (he : SubgroupFunctor.range (kernelι p) = SubgroupFunctor.range k)
    (hs : Surjective p.hom.hom.left) : GeometricallyConnected p.hom.hom.left := by
  have hred := hK.isConnectedReductive_of_fieldSplitting
  have := hred.smooth
  have := hred.isAffineHom
  have := hred.connectedSpace
  have : Mono k.hom.hom := hk.mono_overHom
  have : GeometricallyConnected K.toGrp.X.hom := geometricallyConnected_of_connected K.toGrp
  have : GeometricallyConnected (kernel p).X.hom := KernelRepresentative.geometricallyConnected p k he
  exact geometricallyConnected_of_geometricallyConnected_kernel p

/-- Equip the projection supplied by the common quotient with its descended
map and the geometric properties of both projections. -/
private theorem inner_projection (Y : P.Inner D) (Z : Q.Inner D)
    (d : CommonEnlargement.Projection P.H P.Z.toGrp P.j P.z Q.toAdelicPair) :
    Nonempty (InnerProjection Y Z) := by
  have hs : Surjective d.f.hom.hom.left := by
    have : Surjective (d.s.hom.hom.left ≫ d.f.hom.hom.left) := by
      change Surjective (d.s ≫ d.f).hom.hom.left
      rw [d.sec]
      change Surjective (𝟙 _)
      infer_instance
    exact Surjective.of_comp d.s.hom.hom.left d.f.hom.hom.left
  have hf : SubgroupFunctor.range (kernelι d.f) = SubgroupFunctor.range d.c := by
    apply SubgroupFunctor.ext
    intro T
    apply Subgroup.ext
    intro x
    rw [mem_range_kernelι_iff, SubgroupFunctor.mem_range]
    exact d.ker T x
  have ha := CommonEnlargement.ambient P.toAdelicPair Q.toAdelicPair d
    (Q.overlap.trans P.overlap.symm)
  obtain ⟨p, hp⟩ := inner_map Y Z d.π d.original
  obtain ⟨k, hk, hc, he⟩ := inner_central (K := d.K) Y (d.c ≫ P.z) d.torus ha.1 ha.2.1
  have hq := inner_quotient (K := d.K) Y Z (d.c ≫ P.z) d.π ha.2.2 k hk he p hp
  have := Y.reductive.isAffineHom
  have := Z.reductive.isAffineHom
  have : QuasiCompact p.hom.hom.left := HomImage.quasiCompact_hom p
  have hrep : (SubgroupFunctor.range k).IsRepresentedBy k := ⟨hk.mono_overHom, rfl⟩
  exact ⟨{
    base := {
      hom := d.π
      aux := d.f
      onGroup := d.original
      onTorus := d.torusMap
      surjective := hs
      connected := connected_of_torus_kernel (K := d.K) d.f d.c d.torus d.closed hf hs }
    hom := p
    smooth := hq.smooth_of_smooth_kernel hrep d.torus.isConnectedReductive_of_fieldSplitting.smooth
    surjective := hq.2.1
    connected := connected_of_torus_kernel (K := d.K) p k d.torus hk hq.2.2.2 hq.2.1
    jointKernel := by
      refine ⟨d.K, k, d.c ≫ P.z, d.torus, hk, hc, hq, ha.1, ha.2.1, ha.2.2, ?_, ?_⟩
      · intro T x hx
        obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
        apply P.contains T
        exact SubgroupFunctor.mem_range.mpr ⟨y ≫ d.c.hom.hom, by
          rw [Grp.comp_hom_hom, Category.assoc]⟩
      · rw [he, Category.assoc, Y.e.inv_hom_id, Category.comp_id]
    geometric := hp
    compatible := inner_compatible Y Z d.π p hp }⟩

/-- Restore the twist on the common pair with the prescribed first resolution. -/
private def common (M : StableModel L q) (R : TorusResolution M.i)
    (X : CentralTorusQuotient L.quasiSplit.isConnectedReductive L.twist) :
    Enlargement M R :=
  let A := CommonEnlargement.pair X R M.center_inf_range.symm M.range_le_of_isClosedSubgroup
  { A with
    overlap := X.overlap
    twist := X.twist
    onGroup := X.onGroup
    onCenter := X.onCenter
    I := A.A
    i := A.a
    closedI := A.closedA }

end Enlargement

/-- The two inner forms receive projections from a single inner enlargement
over the first resolution. -/
theorem specialCommonEnlargement : SpecialCommonEnlargementStatement.{u} := by
  intro F _ _ G _ θ L D q M R P _ r N S Q _ _ Y Z
  obtain ⟨X, ⟨d⟩, ⟨e⟩⟩ := CommonEnlargement.exists_projections
    L.quasiSplit.isConnectedReductive L.twist P.toAdelicPair Q.toAdelicPair P.overlap Q.overlap
  let U := Enlargement.common M R X
  obtain ⟨W⟩ := U.nonempty_inner D
  exact ⟨U, W, Enlargement.inner_projection W Y d, Enlargement.inner_projection W Z e⟩

end Langlands.Stabilization.TwistedElliptic
