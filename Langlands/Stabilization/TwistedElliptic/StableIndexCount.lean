import Langlands.Stabilization.TwistedElliptic.StableIndex
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.IdentityComponentRationalBaseChange
import Langlands.GroupScheme.ComponentGaloisContinuityProof

/-! # The connecting map, the count of fixed cosets and their stable invariance

Labesse, *Stable twisted trace formula: elliptic terms*, Corollary III.1.3. The
connecting map sends the fixed coset of a representative `x` in the centralizer to
the class of its coboundary `x σ(x)⁻¹`, read in the stable centralizer. Its fibres
are the orbits of right multiplication by rational points of the centralizer, the
fixed cosets are finite through the component group of the centralizer over the
algebraic closure, and conjugation by a stable transporter identifies the fixed
cosets at the two ends of a stable conjugacy.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer QuotientIntegration
open GroupScheme.GaloisPointComparison

universe u

namespace StableIndexCount

variable {F : Type u} [Field F]

local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

set_option maxHeartbeats 900000 in
/-- The Galois orbit of a geometric point of a smooth affine group is locally constant. -/
theorem smul_locallyConstant (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [Smooth H.X.hom] (g : Geom H) :
    IsLocallyConstant (fun σ : Gal F => σ • g) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F (AlgebraicClosure F)
    (fun _ : PUnit.{u+1} => GaloisPoint.coordinates F H (AlgebraicClosure F) g)
  have hnear : {τ : Gal F | τ • g = g} ∈ 𝓝 1 := by
    refine (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) _).mpr ⟨E, hE, fun τ hτ => ?_⟩
    change GaloisPoint.conjugate F (AlgebraicClosure F) H τ g = g
    apply (GaloisPoint.coordinates F H (AlgebraicClosure F)).injective
    ext a
    rw [GaloisPoint.coordinates_conjugate]
    exact DFunLike.congr_fun (hfix τ hτ PUnit.unit) a
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hcont : Continuous (fun τ : Gal F => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Filter.Tendsto (fun τ : Gal F => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto σ
  have he : ∀ᶠ τ in 𝓝 σ, (σ⁻¹ * τ) • g = g := ht hnear
  refine he.mono fun τ hτ => ?_
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (σ • ·) hτ

/-- A monomorphism of group schemes is injective on geometric points. -/
theorem onPoints_injective {A B : GroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B)
    [Mono f.hom.hom] : Function.Injective (GaloisH1.onPoints f) := by
  intro x y h
  exact (cancel_mono f.hom.hom).mp h

theorem onPoints_comp {A B C : GroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B) (g : B ⟶ C)
    (x : Geom A) : GaloisH1.onPoints (f ≫ g) x = GaloisH1.onPoints g (GaloisH1.onPoints f x) := by
  change x ≫ (f ≫ g).hom.hom = (x ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

theorem boundary_mul {A : Type*} [Group A] [MulDistribMulAction (Gal F) A] (x y : A) (σ : Gal F) :
    TwistedConjugacy.boundary (Gal F) (y * x) σ =
      y * TwistedConjugacy.boundary (Gal F) x σ * (σ • y)⁻¹ := by
  simp only [TwistedConjugacy.boundary, smul_mul', mul_inv_rev]
  group

theorem boundary_map {A B : GroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B) (x : Geom A)
    (σ : Gal F) : GaloisH1.onPoints f (TwistedConjugacy.boundary (Gal F) x σ) =
      TwistedConjugacy.boundary (Gal F) (GaloisH1.onPoints f x) σ := by
  rw [TwistedConjugacy.boundary, TwistedConjugacy.boundary, map_mul, map_inv,
    GaloisH1.onPoints_smul]

theorem boundary_cocycle {A : Type*} [Group A] [MulDistribMulAction (Gal F) A] (x : A)
    (σ τ : Gal F) : TwistedConjugacy.boundary (Gal F) x (σ * τ) =
      TwistedConjugacy.boundary (Gal F) x σ * σ • TwistedConjugacy.boundary (Gal F) x τ := by
  simp only [TwistedConjugacy.boundary, smul_mul', smul_inv', mul_smul]
  group

/-! ### Rational points inside geometric points -/

section Rational

variable {G : GroupScheme (Spec (CommRingCat.of F))}

theorem geometricPoint_mul (g h : rationalPoints G) :
    geometricPoint (g * h) = geometricPoint g * geometricPoint h := by
  simp only [geometricPoint, map_mul]

theorem geometricPoint_inv (g : rationalPoints G) :
    geometricPoint g⁻¹ = (geometricPoint g)⁻¹ := by
  simp only [geometricPoint, map_inv]

theorem geometricPoint_smul (σ : Gal F) (g : rationalPoints G) :
    σ • geometricPoint g = geometricPoint g :=
  GaloisPoint.conjugate_extend _ _ _ σ _

theorem geometricPoint_map {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (g : rationalPoints G) :
    geometricPoint (rationalPoints.map f g) = GaloisH1.onPoints f (geometricPoint g) := by
  rw [geometricPoint, geometricPoint, rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure F)))) _

theorem geometricPoint_injective [IsAffine G.X.left] :
    Function.Injective (geometricPoint (G := G)) := fun _ _ h =>
  (rationalCoeffEquiv F G).injective (GaloisPoint.extend_injective F (AlgebraicClosure F) G h)

theorem exists_geometricPoint [CharZero F] [IsAffine G.X.left] {y : Geom G}
    (hy : ∀ σ : Gal F, σ • y = y) : ∃ g : rationalPoints G, geometricPoint g = y := by
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) G y).mpr
    ((GaloisPoint.mem_fixedSubgroup _ _ _ y).mpr hy)
  obtain ⟨g, rfl⟩ := (rationalCoeffEquiv F G).surjective z
  exact ⟨g, hz⟩

theorem geometricPoint_eq_constantPoint (p : rationalPoints G) :
    geometricPoint p = G.constantPoint p Ω := by
  apply Over.OverMorphism.ext
  change baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F G p).left =
    baseMap F (AlgebraicClosure F) ≫ p.left
  rw [rationalCoeffEquiv_left]

end Rational

/-! ### The two centralizers on geometric points -/

section Chart

variable {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) (θ : G ≅ G)

theorem mem_full_iff {U : Over (Spec (CommRingCat.of F))} (p : rationalPoints G)
    (t : U ⟶ G.X) :
    t ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier U ↔
      G.constantPoint p U * (t ≫ θ.hom.hom.hom) * (G.constantPoint p U)⁻¹ = t := by
  rw [(full hG θ p).represents.2, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]

theorem mem_geomFull_iff (p : rationalPoints G) (x : Geom G) :
    x ∈ geomFull hG θ p ↔ endpoint θ p x = geometricPoint p := by
  change x ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier Ω ↔
    x⁻¹ * geometricPoint p * (x ≫ θ.hom.hom.hom) = geometricPoint p
  rw [mem_full_iff, ← geometricPoint_eq_constantPoint, mul_inv_eq_iff_eq_mul, mul_assoc,
    inv_mul_eq_iff_eq_mul]

theorem endpoint_geometricPoint (p g : rationalPoints G) :
    endpoint θ p (geometricPoint g) =
      geometricPoint (g⁻¹ * p * rationalPoints.map θ.hom g) := by
  rw [endpoint, geometricPoint_mul, geometricPoint_mul, geometricPoint_inv, geometricPoint_map]
  rfl

theorem mem_centralizer_iff (p g : rationalPoints G) :
    g ∈ (rationalTwist θ).centralizer p ↔ g⁻¹ * p * rationalPoints.map θ.hom g = p :=
  Iff.rfl

theorem geometricPoint_mem_geomFull_iff (p g : rationalPoints G) :
    geometricPoint g ∈ geomFull hG θ p ↔ g ∈ (rationalTwist θ).centralizer p := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rw [mem_geomFull_iff, endpoint_geometricPoint, mem_centralizer_iff]
  exact geometricPoint_injective.eq_iff

variable [CharZero F] (p : rationalPoints G)

/-- The Galois action on the geometric points of the stable centralizer. -/
instance stableAction : MulDistribMulAction (Gal F) (Geom (stable hG θ p)) :=
  GaloisPoint.coefficientAction F (AlgebraicClosure F) (stable hG θ p)

theorem mem_geomStable_iff (y : Geom G) :
    y ∈ geomStable hG θ p ↔ ∃ a, GaloisH1.onPoints (stableι hG θ p) a = y :=
  Iff.rfl

omit [CharZero F] in
theorem mem_geomFull_range (y : Geom G) :
    y ∈ geomFull hG θ p ↔ ∃ a, GaloisH1.onPoints (full hG θ p).hom a = y :=
  Iff.rfl

theorem stableι_closed : IsClosedImmersion (stableι hG θ p).hom.hom.left := by
  have : IsClosedImmersion (full hG θ p).hom.hom.hom.left := (full hG θ p).closed
  rw [stableι, Grp.comp_hom_hom, Over.comp_left]
  infer_instance

theorem stable_injective : Function.Injective (GaloisH1.onPoints (stableι hG θ p)) := by
  have := stableι_closed hG θ p
  have : Mono (stableι hG θ p).hom.hom := Over.mono_of_mono_left _
  exact onPoints_injective _

omit [CharZero F] in
theorem full_injective : Function.Injective (GaloisH1.onPoints (full hG θ p).hom) := by
  have : IsClosedImmersion (full hG θ p).hom.hom.hom.left := (full hG θ p).closed
  have : Mono (full hG θ p).hom.hom.hom := Over.mono_of_mono_left _
  exact onPoints_injective _

theorem onPoints_stableι (a : Geom (stable hG θ p)) :
    GaloisH1.onPoints (stableι hG θ p) a =
      GaloisH1.onPoints (full hG θ p).hom (GaloisH1.onPoints (intoFull hG θ p) a) :=
  onPoints_comp (intoFull hG θ p) (full hG θ p).hom a

theorem geomStable_le_geomFull : geomStable hG θ p ≤ geomFull hG θ p := by
  intro y hy
  obtain ⟨a, rfl⟩ := (mem_geomStable_iff hG θ p y).mp hy
  exact (mem_geomFull_range hG θ p _).mpr ⟨_, (onPoints_stableι hG θ p a).symm⟩

theorem smul_mem_geomStable {t : Geom G} (h : t ∈ geomStable hG θ p) (σ : Gal F) :
    σ • t ∈ geomStable hG θ p := by
  obtain ⟨b, rfl⟩ := (mem_geomStable_iff hG θ p t).mp h
  exact (mem_geomStable_iff hG θ p _).mpr ⟨σ • b, GaloisH1.onPoints_smul _ σ b⟩

theorem geometricPoint_mem_geomStable {g : rationalPoints G} (h : g ∈ stablePoints hG θ p) :
    geometricPoint g ∈ geomStable hG θ p := by
  obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp h
  exact (mem_geomStable_iff hG θ p _).mpr ⟨geometricPoint z, (geometricPoint_map _ z).symm⟩

theorem mem_stablePoints_of_geometricPoint {g : rationalPoints G}
    (h : geometricPoint g ∈ geomStable hG θ p) : g ∈ stablePoints hG θ p := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := stableι_closed hG θ p
  have : IsAffine (stable hG θ p).X.left :=
    isAffine_of_isAffineHom (stableι hG θ p).hom.hom.left
  obtain ⟨b, hb⟩ := (mem_geomStable_iff hG θ p _).mp h
  have hfix : ∀ σ : Gal F, σ • b = b := fun σ => stable_injective hG θ p (by
    rw [GaloisH1.onPoints_smul, hb, geometricPoint_smul])
  obtain ⟨z, hz⟩ := exists_geometricPoint hfix
  exact MonoidHom.mem_range.mpr ⟨z, geometricPoint_injective (by rw [geometricPoint_map, hz, hb])⟩

variable {θ}

theorem geomStable_transport {p q : rationalPoints G} {x : Geom G}
    (hx : endpoint θ p x = geometricPoint q) (hs : IsStableTransporter hG θ p x) (t : Geom G) :
    t ∈ geomStable hG θ q ↔ x * t * x⁻¹ ∈ geomStable hG θ p := by
  have h := (((stableConjugacy hG θ).2 p).2 q x hx hs).1 Ω (𝟙 _) t
  rw [Category.id_comp] at h
  exact h

theorem geomFull_transport {p q : rationalPoints G} {x : Geom G}
    (hx : endpoint θ p x = geometricPoint q) (hs : IsStableTransporter hG θ p x) (t : Geom G) :
    t ∈ geomFull hG θ q ↔ x * t * x⁻¹ ∈ geomFull hG θ p := by
  have h := (((stableConjugacy hG θ).2 p).2 q x hx hs).2.1 Ω (𝟙 _) t
  rw [Category.id_comp] at h
  exact h

variable {p}

theorem transporter_of_rel {x y : Geom G} (hs : IsStableTransporter hG θ p x)
    (h : y * x⁻¹ ∈ geomStable hG θ p) : IsStableTransporter hG θ p y := by
  intro σ
  have he : TwistedConjugacy.boundary (Gal F) y σ =
      (y * x⁻¹) * TwistedConjugacy.boundary (Gal F) x σ * (σ • (y * x⁻¹))⁻¹ := by
    rw [← boundary_mul, inv_mul_cancel_right]
  rw [he]
  exact (geomStable hG θ p).mul_mem ((geomStable hG θ p).mul_mem h (hs σ))
    ((geomStable hG θ p).inv_mem (smul_mem_geomStable hG θ p h σ))

end Chart

/-! ### The coboundary of a stable transporter -/

section Pull

variable [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G} {p : rationalPoints G}

/-- The coboundary `x σ(x)⁻¹`, read in the stable centralizer. -/
def pullValue {x : Geom G} (hx : IsStableTransporter hG θ p x) (σ : Gal F) :
    Geom (stable hG θ p) :=
  Classical.choose ((mem_geomStable_iff hG θ p _).mp (hx σ))

theorem pullValue_spec {x : Geom G} (hx : IsStableTransporter hG θ p x) (σ : Gal F) :
    GaloisH1.onPoints (stableι hG θ p) (pullValue hx σ) = TwistedConjugacy.boundary (Gal F) x σ :=
  Classical.choose_spec ((mem_geomStable_iff hG θ p _).mp (hx σ))

/-- The locally constant cocycle of a stable transporter. -/
def pull {x : Geom G} (hx : IsStableTransporter hG θ p x) : GaloisZ1 (stable hG θ p) :=
  ⟨⟨pullValue hx, fun σ τ => stable_injective hG θ p (by
      rw [map_mul, GaloisH1.onPoints_smul, pullValue_spec, pullValue_spec, pullValue_spec,
        boundary_cocycle])⟩, by
    have : IsAffineHom G.X.hom := hG.isAffineHom
    have : Smooth G.X.hom := hG.smooth
    refine IsLocallyConstant.desc _ (GaloisH1.onPoints (stableι hG θ p)) ?_ (stable_injective hG θ p)
    have he : (GaloisH1.onPoints (stableι hG θ p)) ∘ pullValue hx =
        (fun g => x * g⁻¹) ∘ (fun σ : Gal F => σ • x) := funext (pullValue_spec hx)
    rw [he]
    exact (smul_locallyConstant G x).comp _⟩

theorem pull_congr {x y : Geom G} (hx : IsStableTransporter hG θ p x)
    (hy : IsStableTransporter hG θ p y)
    (h : ∀ σ, TwistedConjugacy.boundary (Gal F) x σ = TwistedConjugacy.boundary (Gal F) y σ) :
    pull hx = pull hy :=
  Subtype.ext (Subtype.ext (funext fun σ => stable_injective hG θ p (by
    change GaloisH1.onPoints _ (pullValue hx σ) = GaloisH1.onPoints _ (pullValue hy σ)
    rw [pullValue_spec, pullValue_spec, h])))

theorem pull_sound {x y : Geom G} (hx : IsStableTransporter hG θ p x)
    (hy : IsStableTransporter hG θ p y) (h : y * x⁻¹ ∈ geomStable hG θ p) :
    (Quotient.mk _ (pull hx) : GaloisH1 (stable hG θ p)) = Quotient.mk _ (pull hy) := by
  obtain ⟨b, hb⟩ := (mem_geomStable_iff hG θ p _).mp h
  apply Quotient.sound
  refine ⟨b⁻¹, fun σ => stable_injective hG θ p ?_⟩
  change GaloisH1.onPoints _ (pullValue hy σ) =
    GaloisH1.onPoints _ ((b⁻¹)⁻¹ * pullValue hx σ * σ • b⁻¹)
  rw [inv_inv, map_mul, map_mul, GaloisH1.onPoints_smul, map_inv, pullValue_spec,
    pullValue_spec, hb, smul_inv', ← boundary_mul, inv_mul_cancel_right]

theorem pull_kernel {x : Geom G} (hx : IsStableTransporter hG θ p x)
    (hf : x ∈ geomFull hG θ p) :
    GaloisH1.map (intoFull hG θ p) (Quotient.mk _ (pull hx)) = GaloisH1.neutral _ := by
  obtain ⟨w, hw⟩ := (mem_geomFull_range hG θ p x).mp hf
  apply Quotient.sound
  refine ⟨w, fun σ => ?_⟩
  have h1 : GaloisH1.onPoints (intoFull hG θ p) (pullValue hx σ) =
      TwistedConjugacy.boundary (Gal F) w σ := by
    apply full_injective hG θ p
    rw [← onPoints_stableι, boundary_map, pullValue_spec, hw]
  change 1 = w⁻¹ * GaloisH1.onPoints (intoFull hG θ p) (pullValue hx σ) * σ • w
  rw [h1, TwistedConjugacy.boundary]
  group

end Pull

/-! ### The connecting map -/

section Connecting

variable [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G} {p : rationalPoints G}

theorem exists_rep (c : FixedComponents hG θ p) :
    ∃ x, x ∈ geomFull hG θ p ∧ Quotient.mk _ x = c.val.val :=
  c.property

/-- A representative of a fixed component in the centralizer. -/
def rep (c : FixedComponents hG θ p) : Geom G :=
  Classical.choose (exists_rep c)

theorem rep_mem (c : FixedComponents hG θ p) : rep c ∈ geomFull hG θ p :=
  (Classical.choose_spec (exists_rep c)).1

theorem rep_mk (c : FixedComponents hG θ p) :
    (Quotient.mk _ (rep c) : LeftQuotient (geomStable hG θ p)) = c.val.val :=
  (Classical.choose_spec (exists_rep c)).2

theorem rep_transporter (c : FixedComponents hG θ p) : IsStableTransporter hG θ p (rep c) :=
  c.val.property _ (rep_mk c)

theorem rep_endpoint (c : FixedComponents hG θ p) : endpoint θ p (rep c) = geometricPoint p :=
  (mem_geomFull_iff hG θ p _).mp (rep_mem c)

theorem rel_of_mk_eq {x y : Geom G}
    (h : (Quotient.mk _ x : LeftQuotient (geomStable hG θ p)) = Quotient.mk _ y) :
    y * x⁻¹ ∈ geomStable hG θ p :=
  QuotientGroup.rightRel_apply.mp (Quotient.exact h)

theorem mk_eq_of_rel {x y : Geom G} (h : y * x⁻¹ ∈ geomStable hG θ p) :
    (Quotient.mk _ x : LeftQuotient (geomStable hG θ p)) = Quotient.mk _ y :=
  Quotient.sound (QuotientGroup.rightRel_apply.mpr h)

/-- The fixed component of a stable transporter lying in the centralizer. -/
def mkFixed (x : Geom G) (hx : IsStableTransporter hG θ p x) (hf : x ∈ geomFull hG θ p) :
    FixedComponents hG θ p :=
  ⟨⟨Quotient.mk _ x, fun _ hy => transporter_of_rel hG hx (rel_of_mk_eq hy.symm)⟩, ⟨x, hf, rfl⟩⟩

theorem fixed_ext {c d : FixedComponents hG θ p} (h : c.val.val = d.val.val) : c = d :=
  Subtype.ext (Subtype.ext h)

/-- The connecting map, through the coboundary of a representative in the centralizer. -/
def connecting (c : FixedComponents hG θ p) : IndexKernel hG θ p :=
  ⟨Quotient.mk _ (pull (rep_transporter c)), pull_kernel _ (rep_mem c)⟩

theorem connecting_val (c : FixedComponents hG θ p) {x : Geom G}
    (hx : Quotient.mk _ x = c.val.val) :
    (connecting c).val = Quotient.mk _ (pull (c.val.property x hx)) :=
  pull_sound _ _ (rel_of_mk_eq ((rep_mk c).trans hx.symm))

theorem connecting_isBoundary : IsBoundary hG θ p connecting := fun c x hx =>
  ⟨pull (c.val.property x hx), connecting_val c hx, pullValue_spec (c.val.property x hx)⟩

theorem connecting_mkFixed {x : Geom G} (hx : IsStableTransporter hG θ p x)
    (hf : x ∈ geomFull hG θ p) :
    (connecting (mkFixed x hx hf)).val = Quotient.mk _ (pull hx) :=
  connecting_val _ rfl

theorem connecting_surjective :
    Function.Surjective (connecting (hG := hG) (θ := θ) (p := p)) := by
  rintro ⟨k, hk⟩
  obtain ⟨z, rfl⟩ := Quotient.exists_rep k
  have hk' : (Quotient.mk _ (GaloisH1.push (intoFull hG θ p) z) :
      GaloisH1 (full hG θ p).group) =
      Quotient.mk _ ⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩ := hk
  obtain ⟨a, ha⟩ := Quotient.exact hk'
  have hz : ∀ σ, GaloisH1.onPoints (intoFull hG θ p) (z.val.val σ) =
      TwistedConjugacy.boundary (Gal F) a σ := fun σ => by
    have h1 : (1 : Geom (full hG θ p).group) =
        a⁻¹ * GaloisH1.onPoints (intoFull hG θ p) (z.val.val σ) * σ • a := ha σ
    rw [TwistedConjugacy.boundary]
    calc _ = a * (a⁻¹ * GaloisH1.onPoints (intoFull hG θ p) (z.val.val σ) * σ • a) *
          (σ • a)⁻¹ := by group
      _ = _ := by rw [← h1, mul_one]
  obtain ⟨x, hxa⟩ : ∃ x, x = GaloisH1.onPoints (full hG θ p).hom a := ⟨_, rfl⟩
  have hb : ∀ σ, TwistedConjugacy.boundary (Gal F) x σ =
      GaloisH1.onPoints (stableι hG θ p) (z.val.val σ) := fun σ => by
    rw [hxa, onPoints_stableι, hz, boundary_map]
  have hs : IsStableTransporter hG θ p x := fun σ =>
    (mem_geomStable_iff hG θ p _).mpr ⟨_, (hb σ).symm⟩
  have hf : x ∈ geomFull hG θ p := (mem_geomFull_range hG θ p x).mpr ⟨a, hxa.symm⟩
  refine ⟨mkFixed x hs hf, Subtype.ext ((connecting_mkFixed hs hf).trans
    (congrArg (Quotient.mk _) ?_))⟩
  exact Subtype.ext (Subtype.ext (funext fun σ =>
    stable_injective hG θ p ((pullValue_spec hs σ).trans (hb σ))))

/-! ### The fibres of the connecting map -/

omit [CharZero F] in
theorem boundary_mul_geometricPoint (x : Geom G) (g : rationalPoints G) (σ : Gal F) :
    TwistedConjugacy.boundary (Gal F) (x * geometricPoint g) σ =
      TwistedConjugacy.boundary (Gal F) x σ := by
  rw [TwistedConjugacy.boundary, TwistedConjugacy.boundary, smul_mul', geometricPoint_smul]
  group

theorem shift_transporter (c₀ : FixedComponents hG θ p) (g : rationalPoints G) :
    IsStableTransporter hG θ p (rep c₀ * geometricPoint g) := fun σ => by
  rw [boundary_mul_geometricPoint]
  exact rep_transporter c₀ σ

theorem shift_mem (c₀ : FixedComponents hG θ p) (g : (rationalTwist θ).centralizer p) :
    rep c₀ * geometricPoint (g : rationalPoints G) ∈ geomFull hG θ p :=
  (geomFull hG θ p).mul_mem (rep_mem c₀) ((geometricPoint_mem_geomFull_iff hG θ p g).mpr g.2)

/-- Right translation of a fixed component by a rational point of the centralizer. -/
def shift (c₀ : FixedComponents hG θ p) (g : (rationalTwist θ).centralizer p) :
    FixedComponents hG θ p :=
  mkFixed _ (shift_transporter c₀ g) (shift_mem c₀ g)

theorem connecting_shift (c₀ : FixedComponents hG θ p) (g : (rationalTwist θ).centralizer p) :
    connecting (shift c₀ g) = connecting c₀ :=
  Subtype.ext ((connecting_mkFixed _ _).trans (congrArg (Quotient.mk _)
    (pull_congr _ _ fun σ => boundary_mul_geometricPoint _ _ σ)))

theorem shift_eq_iff (c₀ : FixedComponents hG θ p) (g g' : (rationalTwist θ).centralizer p) :
    shift c₀ g = shift c₀ g' ↔
      (g' : rationalPoints G) * (g : rationalPoints G)⁻¹ ∈ stablePoints hG θ p := by
  have key : rep c₀ * geometricPoint (g' : rationalPoints G) *
      (rep c₀ * geometricPoint (g : rationalPoints G))⁻¹ =
      rep c₀ * geometricPoint ((g' : rationalPoints G) * (g : rationalPoints G)⁻¹) *
        (rep c₀)⁻¹ := by
    rw [geometricPoint_mul, geometricPoint_inv]
    group
  constructor
  · intro h
    have h1 : rep c₀ * geometricPoint (g' : rationalPoints G) *
        (rep c₀ * geometricPoint (g : rationalPoints G))⁻¹ ∈ geomStable hG θ p :=
      rel_of_mk_eq (congrArg (fun c : FixedComponents hG θ p => c.val.val) h)
    rw [key, ← geomStable_transport hG (rep_endpoint c₀) (rep_transporter c₀)] at h1
    exact mem_stablePoints_of_geometricPoint hG θ p h1
  · intro h
    apply fixed_ext
    apply mk_eq_of_rel
    rw [key, ← geomStable_transport hG (rep_endpoint c₀) (rep_transporter c₀)]
    exact geometricPoint_mem_geomStable hG θ p h

theorem rational_mk_eq_iff (g g' : (rationalTwist θ).centralizer p) :
    (Quotient.mk _ g : RationalComponents hG θ p) = Quotient.mk _ g' ↔
      (g' : rationalPoints G) * (g : rationalPoints G)⁻¹ ∈ stablePoints hG θ p := by
  constructor
  · intro h
    have h1 := Subgroup.mem_subgroupOf.mp (QuotientGroup.rightRel_apply.mp (Quotient.exact h))
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h1
  · intro h
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    apply Subgroup.mem_subgroupOf.mpr
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h

/-- The fibre through `c₀` is parametrized by `I(F) \ G_p(F)`. -/
def fibreMap (c₀ : FixedComponents hG θ p) :
    RationalComponents hG θ p → {c // connecting c = connecting c₀} :=
  Quotient.lift (fun g => ⟨shift c₀ g, connecting_shift c₀ g⟩) (fun g g' h =>
    Subtype.ext ((shift_eq_iff c₀ g g').mpr ((rational_mk_eq_iff g g').mp (Quotient.sound h))))

theorem fibreMap_injective (c₀ : FixedComponents hG θ p) : Function.Injective (fibreMap c₀) := by
  intro a b h
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  obtain ⟨g', rfl⟩ := Quotient.exists_rep b
  exact (rational_mk_eq_iff g g').mpr ((shift_eq_iff c₀ g g').mp (congrArg Subtype.val h))

theorem fibreMap_surjective (c₀ : FixedComponents hG θ p) :
    Function.Surjective (fibreMap c₀) := by
  rintro ⟨c, hc⟩
  have hc' : (Quotient.mk _ (pull (rep_transporter c₀)) : GaloisH1 (stable hG θ p)) =
      Quotient.mk _ (pull (rep_transporter c)) := (congrArg Subtype.val hc).symm
  obtain ⟨a, ha⟩ := Quotient.exact hc'
  have hb : ∀ σ, TwistedConjugacy.boundary (Gal F) (rep c) σ =
      (GaloisH1.onPoints (stableι hG θ p) a)⁻¹ * TwistedConjugacy.boundary (Gal F) (rep c₀) σ *
        σ • GaloisH1.onPoints (stableι hG θ p) a := fun σ => by
    have h1 : pullValue (rep_transporter c) σ =
        a⁻¹ * pullValue (rep_transporter c₀) σ * σ • a := ha σ
    rw [← pullValue_spec (rep_transporter c), h1, map_mul, map_mul, map_inv,
      GaloisH1.onPoints_smul, pullValue_spec]
  have hfix : ∀ σ : Gal F, σ • ((rep c₀)⁻¹ * GaloisH1.onPoints (stableι hG θ p) a * rep c) =
      (rep c₀)⁻¹ * GaloisH1.onPoints (stableι hG θ p) a * rep c := fun σ => by
    have e := hb σ
    rw [TwistedConjugacy.boundary, TwistedConjugacy.boundary] at e
    have e2 : σ • GaloisH1.onPoints (stableι hG θ p) a = σ • rep c₀ * (rep c₀)⁻¹ *
        GaloisH1.onPoints (stableι hG θ p) a * (rep c * (σ • rep c)⁻¹) := by
      rw [e]
      group
    rw [smul_mul', smul_mul', smul_inv', e2]
    group
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨g, hg⟩ := exists_geometricPoint hfix
  have hbs : GaloisH1.onPoints (stableι hG θ p) a ∈ geomStable hG θ p :=
    (mem_geomStable_iff hG θ p _).mpr ⟨a, rfl⟩
  have hgK : g ∈ (rationalTwist θ).centralizer p := by
    rw [← geometricPoint_mem_geomFull_iff hG θ p g, hg]
    exact (geomFull hG θ p).mul_mem ((geomFull hG θ p).mul_mem
      ((geomFull hG θ p).inv_mem (rep_mem c₀)) (geomStable_le_geomFull hG θ p hbs)) (rep_mem c)
  refine ⟨Quotient.mk _ ⟨g, hgK⟩, Subtype.ext (fixed_ext ?_)⟩
  change (Quotient.mk _ (rep c₀ * geometricPoint g) : LeftQuotient (geomStable hG θ p)) =
    c.val.val
  rw [← rep_mk c]
  apply mk_eq_of_rel
  rw [hg]
  have e : rep c * (rep c₀ * ((rep c₀)⁻¹ * GaloisH1.onPoints (stableι hG θ p) a * rep c))⁻¹ =
      (GaloisH1.onPoints (stableι hG θ p) a)⁻¹ := by
    group
  rw [e]
  exact (geomStable hG θ p).inv_mem hbs

theorem fibre_equiv (k : IndexKernel hG θ p) :
    Nonempty ({c // connecting c = k} ≃ RationalComponents hG θ p) := by
  obtain ⟨c₀, rfl⟩ := connecting_surjective k
  exact ⟨(Equiv.ofBijective (fibreMap c₀) ⟨fibreMap_injective c₀, fibreMap_surjective c₀⟩).symm⟩

end Connecting

/-! ### Finiteness through the geometric component group -/

section Finite

open GroupScheme.IdentityComponent

variable [CharZero F]

/-- The geometric component of a geometric point of a smooth affine group, read on the
rational points of the base change to the algebraic closure. -/
def componentHom (H : GroupScheme (Spec (CommRingCat.of F))) [Smooth H.X.hom]
    [IsAffineHom H.X.hom] :
    Geom H →* RationalComponentQuotient (baseChanged F (AlgebraicClosure F) H) :=
  (rationalComponentProjection _).comp
    (baseChangeCoeffEquiv F (AlgebraicClosure F) H).symm.toMonoidHom

omit [CharZero F] in
theorem componentHom_eq_one {H : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom]
    [IsAffineHom H.X.hom] {y : Geom H} (hy : componentHom H y = 1) :
    ∃ w : Geom (identityComponent H), GaloisH1.onPoints (identityComponentι H) w = y := by
  have hy' : (baseChangeCoeffEquiv F (AlgebraicClosure F) H).symm y ∈
      rationalIdentitySubgroup (baseChanged F (AlgebraicClosure F) H) := by
    rw [← ker_rationalComponentProjection]
    exact hy
  obtain ⟨z, hz⟩ := (mem_rationalIdentitySubgroup _ _).mp hy'
  refine ⟨baseChangeCoeffEquiv F (AlgebraicClosure F) (identityComponent H)
    (z ≫ (baseChangeIso H (algebraMap F (AlgebraicClosure F))).inv.hom.hom), ?_⟩
  have hmap : rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map (identityComponentι H))
      (z ≫ (baseChangeIso H (algebraMap F (AlgebraicClosure F))).inv.hom.hom) =
      (baseChangeCoeffEquiv F (AlgebraicClosure F) H).symm y := by
    rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, baseChangeIso_inv_comp, hz]
  rw [GaloisH1.onPoints, ← baseChangeCoeffEquiv_map, hmap, MulEquiv.apply_symm_apply]

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- The geometric points of the centralizer whose image lies in the stable centralizer. -/
def fullStable : Subgroup (Geom (full hG θ p).group) :=
  (geomStable hG θ p).comap (GaloisH1.onPoints (full hG θ p).hom)

theorem ker_le_fullStable : (componentHom (full hG θ p).group).ker ≤ fullStable hG θ p := by
  intro y hy
  obtain ⟨w, rfl⟩ := componentHom_eq_one (MonoidHom.mem_ker.mp hy)
  have hmem : GaloisH1.onPoints (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom) w ∈
      (SubgroupFunctor.range (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom)).carrier
        Ω := SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩
  have h := neutral_le_stable hG θ p Ω hmem
  change GaloisH1.onPoints (full hG θ p).hom
    (GaloisH1.onPoints (identityComponentι (full hG θ p).group) w) ∈ geomStable hG θ p
  rw [← onPoints_comp]
  exact h

/-- A preimage in the centralizer of the chosen representative. -/
def fullRep (c : FixedComponents hG θ p) : Geom (full hG θ p).group :=
  Classical.choose ((mem_geomFull_range hG θ p _).mp (rep_mem c))

theorem fullRep_spec (c : FixedComponents hG θ p) :
    GaloisH1.onPoints (full hG θ p).hom (fullRep hG θ p c) = rep c :=
  Classical.choose_spec ((mem_geomFull_range hG θ p _).mp (rep_mem c))

theorem finite_fixedComponents : Finite (FixedComponents hG θ p) := by
  have : (fullStable hG θ p).FiniteIndex :=
    Subgroup.finiteIndex_of_le (ker_le_fullStable hG θ p)
  have : Finite (Quotient (QuotientGroup.rightRel (fullStable hG θ p))) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm
  refine Finite.of_injective (fun c : FixedComponents hG θ p =>
    (Quotient.mk _ (fullRep hG θ p c) : Quotient (QuotientGroup.rightRel (fullStable hG θ p)))) ?_
  intro c d h
  have h1 : GaloisH1.onPoints (full hG θ p).hom (fullRep hG θ p d * (fullRep hG θ p c)⁻¹) ∈
      geomStable hG θ p := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  rw [map_mul, map_inv, fullRep_spec, fullRep_spec] at h1
  apply fixed_ext
  rw [← rep_mk c, ← rep_mk d]
  exact mk_eq_of_rel h1

end Finite

/-! ### Transport along a stable conjugacy -/

section Invariance

variable [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) {θ : G ≅ G} {p q : rationalPoints G} {x : Geom G}

omit [CharZero F] in
theorem reverse_endpoint (hx : endpoint θ p x = geometricPoint q) :
    endpoint θ q x⁻¹ = geometricPoint p := by
  rw [endpoint, ← hx, endpoint, inv_inv, map_inv]
  group

theorem reverse_transporter (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) : IsStableTransporter hG θ q x⁻¹ := fun σ => by
  rw [geomStable_transport hG hx hs]
  have he : x * TwistedConjugacy.boundary (Gal F) x⁻¹ σ * x⁻¹ =
      (TwistedConjugacy.boundary (Gal F) x σ)⁻¹ := by
    simp [TwistedConjugacy.boundary, smul_inv']
  rw [he]
  exact (geomStable hG θ p).inv_mem (hs σ)

theorem conj_transporter (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) {y : Geom G} (hy : IsStableTransporter hG θ q y)
    (hf : y ∈ geomFull hG θ q) : IsStableTransporter hG θ p (x * y * x⁻¹) := fun σ => by
  have hyq : endpoint θ q y = geometricPoint q := (mem_geomFull_iff hG θ q y).mp hf
  have e : TwistedConjugacy.boundary (Gal F) (x * y * x⁻¹) σ =
      (x * (y * (x⁻¹ * (TwistedConjugacy.boundary (Gal F) x σ)⁻¹ * x) * y⁻¹) * x⁻¹) *
        (x * TwistedConjugacy.boundary (Gal F) y σ * x⁻¹) *
          TwistedConjugacy.boundary (Gal F) x σ := by
    simp only [TwistedConjugacy.boundary, smul_mul', smul_inv']
    group
  rw [e]
  have h1 : x⁻¹ * (TwistedConjugacy.boundary (Gal F) x σ)⁻¹ * x ∈ geomStable hG θ q := by
    rw [geomStable_transport hG hx hs]
    have e1 : x * (x⁻¹ * (TwistedConjugacy.boundary (Gal F) x σ)⁻¹ * x) * x⁻¹ =
        (TwistedConjugacy.boundary (Gal F) x σ)⁻¹ := by
      group
    rw [e1]
    exact (geomStable hG θ p).inv_mem (hs σ)
  have h2 := (geomStable_transport hG hyq hy _).mp h1
  refine (geomStable hG θ p).mul_mem ((geomStable hG θ p).mul_mem ?_ ?_) (hs σ)
  · exact (geomStable_transport hG hx hs _).mp h2
  · exact (geomStable_transport hG hx hs _).mp (hy σ)

/-- Conjugation by a stable transporter on fixed components. -/
def conjMap (hx : endpoint θ p x = geometricPoint q) (hs : IsStableTransporter hG θ p x)
    (c : FixedComponents hG θ q) : FixedComponents hG θ p :=
  mkFixed (x * rep c * x⁻¹) (conj_transporter hG hx hs (rep_transporter c) (rep_mem c))
    ((geomFull_transport hG hx hs _).mp (rep_mem c))

theorem conjMap_val (hx : endpoint θ p x = geometricPoint q) (hs : IsStableTransporter hG θ p x)
    (c : FixedComponents hG θ q) {y : Geom G} (hy : Quotient.mk _ y = c.val.val) :
    (conjMap hG hx hs c).val.val = Quotient.mk _ (x * y * x⁻¹) := by
  change (Quotient.mk _ (x * rep c * x⁻¹) : LeftQuotient (geomStable hG θ p)) = _
  apply mk_eq_of_rel
  have h := rel_of_mk_eq ((rep_mk c).trans hy.symm)
  rw [geomStable_transport hG hx hs] at h
  have e : x * y * x⁻¹ * (x * rep c * x⁻¹)⁻¹ = x * (y * (rep c)⁻¹) * x⁻¹ := by
    group
  rw [e]
  exact h

theorem conjMap_conjMap {x' : Geom G} (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) (hx' : endpoint θ q x' = geometricPoint p)
    (hs' : IsStableTransporter hG θ q x') (h : x' * x = 1) (c : FixedComponents hG θ q) :
    conjMap hG hx' hs' (conjMap hG hx hs c) = c := by
  apply fixed_ext
  rw [conjMap_val hG hx' hs' _ (y := x * rep c * x⁻¹) rfl, ← rep_mk c]
  have hx'' : x' = x⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [hx'']
  congr 1
  group

/-- Conjugation by a stable transporter identifies the fixed components at both ends. -/
def conjEquiv (hx : endpoint θ p x = geometricPoint q) (hs : IsStableTransporter hG θ p x) :
    FixedComponents hG θ q ≃ FixedComponents hG θ p where
  toFun := conjMap hG hx hs
  invFun := conjMap hG (reverse_endpoint hx) (reverse_transporter hG hx hs)
  left_inv c := conjMap_conjMap hG hx hs _ _ (inv_mul_cancel x) c
  right_inv c := conjMap_conjMap hG (reverse_endpoint hx) (reverse_transporter hG hx hs) hx hs
    (mul_inv_cancel x) c

end Invariance

end StableIndexCount

open StableIndexCount

/-- Labesse III.1.3: the connecting map from the Galois-fixed geometric components of the
centralizer onto the kernel of `H¹(F, I_p) → H¹(F, G_p)`, with fibres `I_p(F) \ G_p(F)`;
the resulting count `ι̃ = ι · j`, and the invariance of `ι̃` under stable conjugacy. -/
theorem stableIndexCount : StableIndexStatement.{u} := by
  intro F _ _ G hG θ p
  have hsurj := connecting_surjective (hG := hG) (θ := θ) (p := p)
  have hfin := finite_fixedComponents hG θ p
  have hone : IsStableTransporter hG θ p 1 := fun σ => by
    rw [TwistedConjugacy.boundary, smul_one, inv_one, mul_one]
    exact (geomStable hG θ p).one_mem
  have hne : Nonempty (FixedComponents hG θ p) := ⟨mkFixed 1 hone (geomFull hG θ p).one_mem⟩
  have hfinK : Finite (IndexKernel hG θ p) := Finite.of_surjective _ hsurj
  have hneK : Nonempty (IndexKernel hG θ p) := hne.map connecting
  have hcount : tildeIota hG θ p = iota hG θ p * j hG θ p := by
    rw [tildeIota, iota, j, mul_comm, ← Nat.card_prod]
    exact Nat.card_congr ((Equiv.sigmaFiberEquiv connecting).symm.trans
      ((Equiv.sigmaCongrRight fun k => (fibre_equiv k).some).trans (Equiv.sigmaEquivProd _ _)))
  refine ⟨⟨connecting, connecting_isBoundary, hsurj, fibre_equiv⟩, Nat.card_pos, Nat.card_pos,
    hcount, ?_⟩
  rintro q ⟨x, hx, hs⟩
  exact Nat.card_congr (conjEquiv hG hx hs).symm

end Langlands.Stabilization.TwistedElliptic
