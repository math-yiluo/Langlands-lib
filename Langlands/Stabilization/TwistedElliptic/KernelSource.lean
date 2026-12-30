import Langlands.Stabilization.TwistedElliptic.KernelLevel
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.DegreeThree

/-! # Lifting the two-cocycle of a fixed cocharacter to the geometric adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped TensorProduct MonoidalCategory NumberField.AdeleRing CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.KernelLevel

open GroupScheme Global ClassFieldTheory.Global Adelic GroupScheme.TorusPointsTensorGalois
open TensorGaloisPoint Global.AdelicFunctoriality

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

section Correction

variable {G : Type u} [Group G] {A B : Rep.{u} Tate.IntegralScalar.{u} G}

/-- For a surjective coefficient map, a lift in cohomology can be corrected to
lift a prescribed cocycle exactly. -/
private theorem correct (π : A ⟶ B) (hp : Function.Surjective π.hom) (b : cocycles₂ B)
    (y : H2 A) (hy : groupCohomology.map (MonoidHom.id G) π 2 y = H2π B b) :
    ∃ c : cocycles₂ A, ∀ g h, π.hom (c (g,h)) = b (g,h) := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance y
  obtain ⟨v,hv⟩ := (map_H2π_eq_H2π_iff (MonoidHom.id G) π a b).mp hy
  choose u hu using fun g => hp (v g)
  refine ⟨⟨a.val - d₁₂ A u, (cocycles₂ A).sub_mem a.property (d₁₂_apply_mem_cocycles₂ u)⟩,
    fun g h => ?_⟩
  change π.hom (a (g,h) - (A.ρ g (u h) - u (g*h) + u g)) = _
  have he : π.hom (a (g,h)) + v (g*h) = v g + B.ρ g (v h) + b (g,h) := hv g h
  have hπ : π.hom (A.ρ g (u h)) = B.ρ g (π.hom (u h)) :=
    Representation.IntertwiningMap.isIntertwining _ _ π.hom g (u h)
  rw [map_sub, map_add, map_sub, hπ, hu, hu, hu, eq_sub_of_add_eq he]
  abel

end Correction

variable {F : Type u} [Field F] [NumberField F]
    {U V : CommGroupScheme (Spec (CommRingCat.of F))} (f : U.toGrp ⟶ V.toGrp)
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

private def unit (b : Ideles E) : (E ⊗[F] Adeles F)ˣ :=
  Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b

omit [IsGalois F E] in
private theorem unit_galois (g : Gal(E/F)) (b : Ideles E) :
    unit E (ideleEquiv g.toRingEquiv b) =
      Units.map (coefficientConjugate F E (Adeles F) g).toMonoidHom (unit E b) := by
  apply Units.ext
  change (numberFieldAdeleTensorEquiv F E).symm (adeleEquiv g.toRingEquiv b.val) = _
  rw [← AdeleGalois.ringEquiv_eq_adeleEquiv]
  exact (numberFieldAdeleTensorEquiv F E).symm_apply_apply _

/-- Evaluation of a cocharacter on ideles, before projection to classes. -/
def point (U : CommGroupScheme (Spec (CommRingCat.of F))) (x : latticeRepresentation F E U) :
    Ideles E →* Points U (GeomAdeles F) :=
  (Lie.affineMap U.toGrp (Elliptic.levelMap E)).comp
    ((WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)).comp
      (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom))

private theorem conjugate_scalar (K : Type u) [Field K] [Algebra F K] (g : Gal(K/F)) (z : K) :
    coefficientConjugate F K (Adeles F) g (algebraMap K (K ⊗[F] Adeles F) z) =
      algebraMap K (K ⊗[F] Adeles F) (g z) :=
  coefficientConjugate_tmul F K (Adeles F) g z 1

private theorem point_act (x : (latticeRepresentation F E U).ρ.invariants)
    (σ : Gal F) (b : Ideles E) : action U.toGrp σ (point E U x.val b) =
      point E U x.val (ideleEquiv (res E σ).toRingEquiv b) := by
  let φ := coefficientConjugate F E (Adeles F) (res E σ)
  let p := WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x.val) (E ⊗[F] Adeles F)
  change TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) U.toGrp σ
      (Lie.affineMap U.toGrp (Elliptic.levelMap E) (p (unit E b))) =
    Lie.affineMap U.toGrp (Elliptic.levelMap E) (p (unit E _))
  rw [← Elliptic.affineMap_levelMap_conjugate, unit_galois]
  have he : TensorGaloisPoint.conjugate F E (Adeles F) U.toGrp (σ.restrictNormal E)
        (p (unit E b)) = p (Units.map φ.toMonoidHom (unit E b)) :=
    Coordinates.cocharacterValue_semilinear_of_eq F E U (res E σ) φ
      (conjugate_scalar E (res E σ)) x.val x.val (x.property (res E σ)) (unit E b)
  rw [he]

omit [IsGalois F E] in
private theorem point_map (x : latticeRepresentation F E U) (b : Ideles E) :
    Adelic.map f (point E U x b) = point E V ((post f E).hom x) b := by
  change (Lie.affineMap U.toGrp (Elliptic.levelMap E) (WeilGm.cocharacterValue F E U
      (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F) (unit E b))) ≫ f.hom.hom =
    Lie.affineMap V.toGrp (Elliptic.levelMap E) (WeilGm.cocharacterValue F E V
      (CommGroupScheme.groupHom x ≫ (GroupScheme.baseChange (algebraBaseMap F E)).map f) (E ⊗[F] Adeles F) (unit E b))
  rw [cocharacterValue_comp, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

omit [IsGalois F E] in
private theorem point_zero (hs : Split U E) (b : Ideles E) : point E U 0 b = 1 := by
  have h : point E U (0 + 0) b = point E U 0 b * point E U 0 b := by
    simp only [point, MonoidHom.comp_apply]
    rw [Coordinates.cocharacterValue_add F E U _ hs, map_mul]
  rw [zero_add] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

omit [IsGalois F E] in
theorem point_value (hs : Split U E) (x : latticeRepresentation F E U)
    (b : relativeIdeleRepresentation F E) : proj U (point E U x b.toMul) =
      value E hs ((ideleQuotientCoefficients F E).hom b ⊗ₜ[Tate.IntegralScalar.{u}] x) :=
  (congrArg Additive.toMul (tensorValue_tmul U E hs b.toMul x)).symm

variable (D : ThreeTori F)

private theorem source_cycle [FiniteDimensional F E]
    (hs : Split D.B E) (s : (latticeRepresentation F E D.A).ρ.invariants)
    (hz : (post D.f E).hom s.val = 0) (a : cocycles₂ (relativeIdeleRepresentation F E)) :
    ∃ z : D.adelic.cycles, z.val.2.1 = 1 ∧ ∀ σ τ,
      z.val.1 (σ,τ) = point E D.A s.val (a (res E σ,res E τ)).toMul := by
  let d (p : Gal F × Gal F) := point E D.A s.val (a (res E p.1, res E p.2)).toMul
  have hl := res_lc E
  have hd : IsLocallyConstant d :=
    ((hl.comp_continuous (continuous_fst (Y := Gal F))).prodMk
      (hl.comp_continuous (continuous_snd (X := Gal F)))).comp
        (fun p => point E D.A s.val (a p).toMul)
  refine ⟨⟨(d,1,1), hd, IsLocallyConstant.one, ?_, ?_, ?_⟩, rfl, fun _ _ => rfl⟩
  · intro σ τ υ
    change action D.A.toGrp σ (d (τ,υ)) * d (σ,τ*υ) = d (σ*τ,υ) * d (σ,τ)
    simp only [d, map_mul (res E), point_act, ← map_mul (point E D.A s.val)]
    exact congrArg (fun v : relativeIdeleRepresentation F E => point E D.A s.val v.toMul)
      ((mem_cocycles₂_iff a.val).mp a.property (res E σ) (res E τ) (res E υ)).symm
  · intro σ τ
    simp only [Pi.one_apply, map_one, mul_one]
    change 1 = Adelic.map D.f (d (σ,τ))
    unfold d
    rw [point_map, hz, point_zero E hs]
  · intro σ
    simp

section Extension

variable (L : IntermediateField F (AlgebraicClosure F))
    [NumberField L] [IsGalois F L] [FiniteDimensional F L]
    [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]

omit [NumberField F] [IsGalois F L] [FiniteDimensional F L] [IsScalarTower E L (AlgebraicClosure F)] in
private theorem lift_cocycle
    (a : cocycles₂ (relativeIdeleClassRepresentation F E))
    (y : relativeIdeleCohomology F L 2)
    (hy : ideleQuotientCohomologyMap F L 2 y = relativeIdeleClassInflation F E L 2 (H2π _ a)) :
    ∃ c : cocycles₂ (relativeIdeleRepresentation F L), ∀ g h,
      (ideleQuotientCoefficients F L).hom (c (g,h)) = ideleClassInclusionLinear F E L
        (a (AlgEquiv.restrictNormalHom E g, AlgEquiv.restrictNormalHom E h)) := by
  let b : cocycles₂ (relativeIdeleClassRepresentation F L) :=
    mapCocycles₂ (AlgEquiv.restrictNormalHom E) (ideleClassInflationCoefficients F E L) a
  have hb : relativeIdeleClassInflation F E L 2 (H2π _ a) = H2π _ b :=
    H2π_comp_map_apply (AlgEquiv.restrictNormalHom E) (ideleClassInflationCoefficients F E L) a
  exact correct (ideleQuotientCoefficients F L) (ideleQuotientCoefficients_surjective F L)
    b y (hy.trans hb)

omit [NumberField F] [NumberField E] [NumberField L] [IsGalois F L] [FiniteDimensional F L]
    [IsScalarTower E L (AlgebraicClosure F)] in
private theorem extend_invariant (hs : Split D.A E) (s : (latticeRepresentation F E D.A).ρ.invariants)
    (hz : (post D.f E).hom s.val = 0) :
    ∃ t : (latticeRepresentation F L D.A).ρ.invariants,
      (post D.f L).hom t.val = 0 ∧ t.val = latticeTower D.A E L hs s.val := by
  have hg (g : Gal(L/F)) : latticeTower D.A E L hs
      ((latticeRepresentation F E D.A).ρ (AlgEquiv.restrictNormalHom E g) s.val) =
      (latticeRepresentation F L D.A).ρ g (latticeTower D.A E L hs s.val) :=
    cocharacterLattice.towerExtension_galois F E L D.A hs (AlgEquiv.restrictNormalHom E g) g
      (fun e => (AlgEquiv.restrictNormal_commutes g E e).symm) s.val
  refine ⟨⟨latticeTower D.A E L hs s.val, fun g => ?_⟩, ?_, rfl⟩
  · rw [← hg, s.property]
  · refine (towerExtension_comp F E L (T := D.A) (T' := D.B) (Additive.ofMul D.f) s.val).symm.trans ?_
    exact (congrArg (cocharacterLattice.towerExtension F E L D.B) hz).trans (map_zero _)

private theorem lift_of_inflation
    (hs : Split D.A E) (ht : Split D.B E)
    (s : (latticeRepresentation F E D.A).ρ.invariants) (hz : (post D.f E).hom s.val = 0)
    (a : cocycles₂ (relativeIdeleClassRepresentation F E))
    (y : relativeIdeleCohomology F L 2)
    (hy : ideleQuotientCohomologyMap F L 2 y = relativeIdeleClassInflation F E L 2 (H2π _ a)) :
    ∃ z : D.adelic.cycles, z.val.2.1 = 1 ∧ ∀ σ τ,
      proj D.A (z.val.1 (σ,τ)) = value E hs (a (res E σ,res E τ) ⊗ₜ[Tate.IntegralScalar.{u}] s.val) := by
  obtain ⟨c,hc⟩ := lift_cocycle E L a y hy
  obtain ⟨t,ht0,hts⟩ := extend_invariant E D L hs s hz
  obtain ⟨z,hz',he⟩ := source_cycle L D (isSplitTorus_tower D.B E L ht) t ht0 c
  refine ⟨z,hz', fun σ τ => ?_⟩
  have hσ (r : Gal F) : AlgEquiv.restrictNormalHom E (res L r) = res E r :=
    restrictNormal_restrictNormal_tower E L r
  rw [he, point_value L (isSplitTorus_tower D.A E L hs), hc, hts, hσ, hσ]
  exact congrArg Additive.toMul (tensorValue_tower D.A E L hs (a (res E σ,res E τ) ⊗ₜ[Tate.IntegralScalar.{u}] s.val))

end Extension

open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension in
/-- Invariant cocharacters killed by the first arrow yield actual adelic
cycles after enlarging the field, with the prescribed projected two-cochain. -/
theorem lift_source [FiniteDimensional F E] (hs : Split D.A E) (ht : Split D.B E)
    (s : (latticeRepresentation F E D.A).ρ.invariants) (hz : (post D.f E).hom s.val = 0)
    (a : cocycles₂ (relativeIdeleClassRepresentation F E)) :
    ∃ z : D.adelic.cycles, z.val.2.1 = 1 ∧ ∀ σ τ,
      proj D.A (z.val.1 (σ,τ)) = value E hs (a (res E σ,res E τ) ⊗ₜ[Tate.IntegralScalar.{u}] s.val) := by
  obtain ⟨v⟩ := GaloisCohomology.nonempty_heightOneSpectrum F
  obtain ⟨L,hL,hgal,hle,hdvd⟩ := GaloisCohomology.exists_le_localDegreesDvd E v
    (Module.finrank F E) Module.finrank_pos.ne'
  have : NumberField L := NumberField.of_module_finite F L
  let _ : Algebra E L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  have := (placeAbove L v).2
  obtain ⟨y,hy⟩ := GaloisCohomology.relativeIdeleClassInflation_mem_range
    (F := F) (E := E) (L := L) v (hdvd (placeAbove L v).1) (H2π _ a)
  exact lift_of_inflation E D L hs ht s hz a y hy

end Langlands.Stabilization.TwistedElliptic.KernelLevel
