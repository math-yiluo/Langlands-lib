import Langlands.Stabilization.TwistedElliptic.SpecialProjectionSlices
import Langlands.Stabilization.TwistedElliptic.ProjectionOutsideTransfer
import Langlands.Stabilization.TwistedElliptic.TraceDensityCommonTarget
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosedProof

/-! # The outside square for special projections -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.InnerProjection.Comparison

open GroupScheme Global Adelic AdelicGroupPoints Centralizer TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}
  {f : InnerProjection Y Z} {c : f.Comparison y} {a : P.Space D} {b : Q.Space D}

/-- The outside identifications intertwine the projections and the two kernel maps. -/
structure OutsideSquare (c : f.Comparison y) (x : WidePoints P.H) (z : WidePoints Q.H) where
  s : Finset (Place F)
  infinite : ∀ w, Sum.inl w ∈ s
  e : OutsideEquiv (Y.stabilizer x) (adelicImage P.i) s
  e' : OutsideEquiv (Z.stabilizer z) (adelicImage Q.i) s
  j : OutsideEquiv (adelicImage Q.i) (adelicImage c.j) s
  away : Y.OutsideMap x s e.equiv.toHomeomorph
  away' : Z.OutsideMap z s e'.equiv.toHomeomorph
  conjugate : j.ByConjugation
  square : ∀ (g : outside (Y.stabilizer x) s) (h : outside (Z.stabilizer z) s),
    h.val = AdelicGroupPoints.map F Y.B Z.B f.hom g.val →
    (j.equiv (e'.equiv h)).val = AdelicGroupPoints.map F P.H Q.H f.base.hom (e.equiv g).val
  kernel : ∀ (u : awayKernel F c.K.toGrp s) (g : outside (Y.stabilizer x) s),
    g.val = (awayKernelMap F s c.k u).val →
    (e.equiv g).val = AdelicGroupPoints.map F P.I P.H P.i (awayKernelMap F s c.l u).val

private theorem map_square (c : f.Comparison y) (u : AdelicGroupPoints F P.I) :
    AdelicGroupPoints.map F P.H Q.H f.base.hom (AdelicGroupPoints.map F P.I P.H P.i u) =
      AdelicGroupPoints.map F c.J Q.H c.j (AdelicGroupPoints.map F P.I c.J c.π u) := by
  change (u ≫ P.i.hom.hom) ≫ f.base.hom.hom.hom = (u ≫ c.π.hom.hom) ≫ c.j.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, c.square]

theorem OutsideSquare.slices (o : c.OutsideSquare x z)
    (hy : D.Identifies q r y) (h : Related D P Q y a b)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val) :
    Nonempty (c.OutsideSlices x z) := by
  have := Y.reductive.isAffineHom
  have := Y.reductive.smooth
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Z.reductive.isAffineHom
  have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  have : IsClosedImmersion c.k.hom.hom.left := c.ambient.1
  have hpr : Y.stabilizer x =
      (Z.stabilizer z).comap (AdelicGroupPoints.map F Y.B Z.B f.hom).toMonoidHom :=
    (f.projection hy h hx hz).comap
  have ho : IsOpenMap (AdelicGroupPoints.map F Y.B Z.B f.hom) :=
    (f.projection hy h hx hz).isOpenMap
  have hk (g : AdelicGroupPoints F c.K.toGrp) :
      AdelicGroupPoints.map F c.K.toGrp Y.B c.k g ∈ Y.stabilizer x := by
    apply hpr.ge
    change AdelicGroupPoints.map F Y.B Z.B f.hom _ ∈ Z.stabilizer z
    rw [c.ambient.map_kernel]
    exact (Z.stabilizer z).one_mem
  obtain ⟨C, hC⟩ := exists_compact_open_outside (innerStabilizerClosed D P Y x) o.infinite
  let p := outsideMap f.hom hpr o.s
  let A := awayKernelMap F o.s c.k ⁻¹' awaySet (C : Set (outside (Y.stabilizer x) o.s))
  have hE : (p '' (C : Set (outside (Y.stabilizer x) o.s))) ∈ 𝓝 1 :=
    (isOpenMap_outsideMap f.hom hpr ho _ C.isOpen).mem_nhds ⟨1, C.one_mem, map_one p⟩
  refine ⟨⟨o.s, o.e.equiv.toHomeomorph, o.e'.equiv.toHomeomorph, o.j, o.away, o.away',
    o.conjugate, C, p '' (C : Set (outside (Y.stabilizer x) o.s)), A, hC,
    hC.image (continuous_outsideMap f.hom hpr),
    compact_awaySet_preimage c.k (isClosedEmbedding_map F c.K.toGrp Y.B c.k) hC,
    C.mem_nhds_one, hE, awaySet_preimage_nhds c.k hk C.mem_nhds_one,
    hasSlice_outsideMap c.k f.hom hpr C.toSubgroup, ?_⟩⟩
  let d := o.e'.trans o.j
  have hsq (g : outside (Y.stabilizer x) o.s) (u : awayKernel F P.I o.s)
      (hu : (o.e.equiv g).val = AdelicGroupPoints.map F P.I P.H P.i u.val) :
      (d.equiv (p g)).val = AdelicGroupPoints.map F c.J Q.H c.j (awayKernelMap F o.s c.π u).val :=
    (o.square g (p g) rfl).trans ((congrArg (AdelicGroupPoints.map F P.H Q.H f.base.hom)
      hu).trans (map_square c u.val))
  have hk' (u : awayKernel F c.K.toGrp o.s) :
      ∃ g : outside (Y.stabilizer x) o.s, g.val = (awayKernelMap F o.s c.k u).val ∧
        (o.e.equiv g).val = AdelicGroupPoints.map F P.I P.H P.i (awayKernelMap F o.s c.l u).val :=
    ⟨⟨_, (mem_outside _ _ _).mpr ⟨hk u.val, (awayKernelMap F o.s c.k u).property⟩⟩,
      rfl, o.kernel u _ rfl⟩
  have hr := hasSlice_subgroup (awayKernelMap F o.s c.l) (awayKernelMap F o.s c.π)
    (o.e.pullSubgroup C.toSubgroup)
  rw [← o.e.pullSubgroup_image d P.closedI c.closed p c.π hsq C.toSubgroup,
    o.e.pullSubgroup_kernel c.k c.l hk' C.toSubgroup, OutsideEquiv.pullSubgroup_coe,
    OutsideEquiv.pullSubgroup_coe, Subgroup.coe_map, Set.image_image] at hr
  rw [Set.image_image, Set.image_image]
  exact hr

/-- With the outside square in place, it suffices to construct local slices
for matched pairs of representations. -/
theorem OutsideSquare.productBoxes (o : c.OutsideSquare x z)
    (hy : D.Identifies q r y) (h : Related D P Q y a b)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val)
    (hl : ∀ {n m : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)}
      {τ : MatrixRepresentation P.H (Fin n)} {ρ' : MatrixRepresentation Z.B (Fin m)}
      {τ' : MatrixRepresentation Q.H (Fin m)}, Y.Matched ρ τ → Z.Matched ρ' τ' →
      ∀ p, Nonempty (c.LocalSlices x z ρ τ ρ' τ' p)) : Nonempty (c.ProductBoxes x z) := by
  obtain ⟨t⟩ := o.slices hy h hx hz
  obtain ⟨_, _, _, h₁⟩ := innerMatched D P Y
  obtain ⟨_, _, _, h₂⟩ := innerMatched D Q Z
  exact productBoxes_of_slices t h₁ h₂ (fun p => Classical.choice (hl h₁ h₂ p))

end Langlands.Stabilization.TwistedElliptic.Enlargement.InnerProjection.Comparison
