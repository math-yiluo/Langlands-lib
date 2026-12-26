import Langlands.Stabilization.TwistedElliptic.EllipticClasses
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.Endoscopy.Rigid.TorusKernelDivision
import Langlands.GroupScheme.Absolute.RegularCocharacterDescent

/-! # Ellipticity is invariant under stable conjugacy -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer
open Langlands.Endoscopy.TransferFactor GroupScheme.GaloisPointComparison

universe u

namespace EllipticTransport

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

/-- The twisted adjoint action at a rational point, on geometric points. -/
theorem adjoint_points (θ : G ≅ G) (q : rationalPoints G) (y : Geom G) :
    G.affinePointsTarget (adjointAt θ q).hom _ y =
      geometricPoint q * G.affinePointsTarget θ.hom _ y * (geometricPoint q)⁻¹ := by
  have hq : geometricPoint q = G.constantPoint q Ω := by
    apply Over.OverMorphism.ext
    change baseMap F (AlgebraicClosure F) ≫
        (GaloisPointComparison.rationalCoeffEquiv F G q).left =
      baseMap F (AlgebraicClosure F) ≫ q.left
    rw [GaloisPointComparison.rationalCoeffEquiv_left]
  rw [hq, adjointAt, Iso.trans_hom, affinePointsTarget_apply, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, affinePointsTarget_apply]

/-- Over the algebraic closure, the twisted adjoint action at the endpoint of `x` is the
conjugate of the one at the origin by `x`. -/
theorem adjoint_baseChange [IsAffineHom G.X.hom] [Smooth G.X.hom] (θ : G ≅ G)
    {p q : rationalPoints G} {x : Geom G} (hx : endpoint θ p x = geometricPoint q) :
    let g := (basePoints F K G).symm x
    let GK := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
    (GroupScheme.baseChange (algebraBaseMap F K)).map (adjointAt θ q).hom =
      (GK.innerIso g).hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map
        (adjointAt θ p).hom ≫ (GK.innerIso g⁻¹).hom := by
  intro g GK
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))
  apply Grp.hom_ext
  apply baseChange_hom_ext_of_basePoints
  intro t
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [basePoints_comp_baseChange, basePoints_comp_innerIso, basePoints_comp_baseChange,
    basePoints_comp_innerIso, map_inv, MulEquiv.apply_symm_apply, adjoint_points,
    adjoint_points, ← hx, endpoint]
  simp only [map_mul, map_inv]
  group

/-- Quasi-semisimplicity is carried along a transporter. -/
theorem quasiSemisimple [IsAffineHom G.X.hom] [Smooth G.X.hom] (θ : G ≅ G)
    {p q : rationalPoints G} {x : Geom G} (hx : endpoint θ p x = geometricPoint q)
    (hp : IsQuasiSemisimple θ p) : IsQuasiSemisimple θ q := by
  obtain ⟨B, T, b, t, ⟨hb, ht, f, hf⟩, hbr, htr⟩ := hp
  have hid : (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
      ((basePoints F K G).symm x)⁻¹).hom ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
      ((basePoints F K G).symm x)).hom = 𝟙 _ := by
    rw [← innerIso_mul_hom, mul_inv_cancel, innerIso_one_hom]
  have key := adjoint_baseChange θ hx
  simp only at key
  refine ⟨B, T, b ≫ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
      ((basePoints F K G).symm x)⁻¹).hom,
    t ≫ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
      ((basePoints F K G).symm x)⁻¹).hom,
    ⟨hb.comp_iso _, ht.comp_iso _, f, by rw [← Category.assoc, hf]⟩, ?_, ?_⟩
  · change SubgroupFunctor.range (_ ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map
      (adjointAt θ q).hom) = _
    rw [key]
    simp only [Category.assoc, reassoc_of% hid]
    rw [← Category.assoc]
    exact (SubgroupFunctor.range_comp_iso_eq_iff _ _ _).mpr hbr
  · change SubgroupFunctor.range (_ ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map
      (adjointAt θ q).hom) = _
    rw [key]
    simp only [Category.assoc, reassoc_of% hid]
    rw [← Category.assoc]
    exact (SubgroupFunctor.range_comp_iso_eq_iff _ _ _).mpr htr

variable [CharZero F]

omit [CharZero F] in
/-- A central morphism has central geometric points. -/
theorem central_commute {H : GroupScheme (Spec (CommRingCat.of F))} {c : H ⟶ G}
    (hc : IsCentral c) (s : Geom H) (y : Geom G) :
    Commute (GaloisH1.onPoints c s) y :=
  commute_of_mem_center (hc Ω s) y

/-- Homomorphisms out of an affine group of finite type agree once they agree on geometric
points. -/
theorem hom_ext_geom {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] [IsAffineHom G.X.hom] {f₁ f₂ : H ⟶ G}
    (h : ∀ s : Geom H, GaloisH1.onPoints f₁ s = GaloisH1.onPoints f₂ s) : f₁ = f₂ := by
  apply Grp.hom_ext
  exact Langlands.Endoscopy.Rigid.hom_ext_of_affinePoints (AlgebraicClosure F) _ _ fun s => h s

/-- Conjugation by a geometric point `x` of a homomorphism `j`, over the algebraic closure. -/
abbrev conjHom {B : GroupScheme (Spec (CommRingCat.of F))} (j : B ⟶ G) (x : Geom G) :
    (GroupScheme.baseChange (algebraBaseMap F K)).obj B ⟶
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G :=
  (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
      ((basePoints F K G).symm x)).hom

omit [CharZero F] in
/-- The conjugate of `j` by `x` is Galois compatible once conjugation by `x` and by each of its
Galois conjugates agree on the image of `j`. -/
theorem conjHom_compat [IsAffineHom G.X.hom] {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom B.X.hom] [Smooth B.X.hom] (j : B ⟶ G) (x : Geom G)
    (hx : ∀ (σ : Gal F) (t : Geom B), (σ • x) * GaloisH1.onPoints j t * (σ • x)⁻¹ =
      x * GaloisH1.onPoints j t * x⁻¹) (σ : K ≃ₐ[F] K) :
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map (conjHom j x) ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) G).hom =
      (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) B).hom ≫ conjHom j x := by
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj B).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd B.X.hom (algebraBaseMap F K)))
  have hj : (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        (descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) G ((basePoints F K G).symm x))).hom = conjHom j x := by
    apply Grp.hom_ext
    apply baseChange_hom_ext_of_basePoints
    intro t
    simp only [conjHom, Grp.comp_hom_hom, ← Category.assoc]
    rw [basePoints_comp_innerIso, basePoints_comp_innerIso, basePoints_comp_baseChange,
      basePoints_descentBasePoint, MulEquiv.apply_symm_apply]
    exact hx σ (basePoints F K B t)
  rw [conjHom, descent_conjugate_inclusion, descentBaseChangeIso_naturality, Category.assoc, hj]

/-- Galois descent of a conjugate of a homomorphism. If conjugation by `x` and by each of its
Galois conjugates agree on the image of `j`, then `x j(·) x⁻¹` is a homomorphism over `F`. -/
theorem exists_conj_descent [IsAffineHom G.X.hom] {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom B.X.hom] [Smooth B.X.hom] (j : B ⟶ G) (x : Geom G)
    (hx : ∀ (σ : Gal F) (t : Geom B), (σ • x) * GaloisH1.onPoints j t * (σ • x)⁻¹ =
      x * GaloisH1.onPoints j t * x⁻¹) :
    ∃ ψ : B ⟶ G, ∀ t : Geom B, GaloisH1.onPoints ψ t = x * GaloisH1.onPoints j t * x⁻¹ := by
  have : IsGalois F K := ⟨⟩
  have hc := conjHom_compat j x hx
  obtain ⟨ψ, hψ⟩ := Descent.GaloisHom.exists_hom (conjHom j x) hc
  refine ⟨ψ, fun t => ?_⟩
  have h1 := congrArg (fun φ => basePoints F K G ((basePoints F K B).symm t ≫ φ.hom.hom)) hψ
  simp only [conjHom] at h1
  rw [basePoints_comp_baseChange, basePoints_comp_baseChange_innerIso,
    MulEquiv.apply_symm_apply] at h1
  rw [GaloisH1.onPoints, GaloisH1.onPoints]
  exact h1

set_option quotPrecheck false in
/-- The algebraic closure `Spec F̄ ⟶ Spec F` as a test scheme over `Spec F`. -/
local notation "pt" =>
  (Over.map (toAlgebraicClosure F)).obj (Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F)))))

omit [CharZero F] in
/-- Geometric points are the points over the algebraic-closure test scheme. -/
theorem exists_pt {X : Over (Spec (CommRingCat.of F))} (z : pt ⟶ X) :
    ∃ z' : Ω ⟶ X, z'.left = z.left :=
  ⟨Over.homMk z.left (by simp), rfl⟩

omit [CharZero F] in
/-- Geometric points are the points over the algebraic-closure test scheme. -/
theorem exists_pt' {X : Over (Spec (CommRingCat.of F))} (z : Ω ⟶ X) :
    ∃ z' : pt ⟶ X, z'.left = z.left :=
  ⟨Over.homMk z.left (by simp), rfl⟩

omit [CharZero F] in
theorem onPoints_comp {H M : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ M) (g : M ⟶ G)
    (s : Geom H) : GaloisH1.onPoints (f ≫ g) s = GaloisH1.onPoints g (GaloisH1.onPoints f s) := by
  simp only [GaloisH1.onPoints, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

omit [CharZero F] in
theorem closed_inj {H : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (hf : IsClosedSubgroup f) : Function.Injective (GaloisH1.onPoints f) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono f.hom.hom).mp h

omit [CharZero F] in
theorem cancel_closed {H M : GroupScheme (Spec (CommRingCat.of F))} {j : M ⟶ G}
    (hj : IsClosedSubgroup j) {f g : H ⟶ M} (h : f ≫ j = g ≫ j) : f = g := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have hjrep : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨Over.mono_of_mono_left _, rfl⟩
  exact hjrep.hom_ext h

set_option backward.isDefEq.respectTransparency.types false in
/-- A homomorphism whose geometric points are central is central. -/
theorem isCentral_of_geom {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (c : H ⟶ G)
    (h : ∀ (s : Geom H) (y : Geom G), Commute (GaloisH1.onPoints c s) y) : IsCentral c := by
  have : IsAffineHom (H ⊗ G).X.hom := by
    let : IsAffineHom (Limits.pullback.fst H.X.hom G.X.hom) :=
      MorphismProperty.pullback_fst _ _ inferInstance
    change IsAffineHom (Limits.pullback.fst H.X.hom G.X.hom ≫ H.X.hom)
    infer_instance
  have : LocallyOfFiniteType (H ⊗ G).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.fst H.X.hom G.X.hom ≫ H.X.hom)
    infer_instance
  have key : (CartesianMonoidalCategory.fst H.X G.X ≫ c.hom.hom) *
      CartesianMonoidalCategory.snd H.X G.X =
      CartesianMonoidalCategory.snd H.X G.X *
        (CartesianMonoidalCategory.fst H.X G.X ≫ c.hom.hom) := by
    refine Langlands.Endoscopy.Rigid.hom_ext_of_affinePoints (G := H ⊗ G) (AlgebraicClosure F)
      _ _ fun z => ?_
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc]
    exact (h (z ≫ CartesianMonoidalCategory.fst H.X G.X)
      (z ≫ CartesianMonoidalCategory.snd H.X G.X)).eq
  intro T x T' a w
  change (a ≫ x ≫ c.hom.hom) * w = w * (a ≫ x ≫ c.hom.hom)
  have := congrArg (fun m => CartesianMonoidalCategory.lift (a ≫ x) w ≫ m) key
  simp only [MonObj.comp_mul, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd] at this
  simpa only [Category.assoc] using this

variable (hG : IsConnectedReductive G)

/-- Conjugation by a stable transporter carries `I_q` into `I_p`. -/
theorem conj_mem {θ : G ≅ G} {p q : rationalPoints G} {y : Geom G}
    (hy : endpoint θ p y = geometricPoint q) (hys : IsStableTransporter hG θ p y) {a : Geom G} :
    a ∈ geomStable hG θ q ↔ y * a * y⁻¹ ∈ geomStable hG θ p := by
  have ht := (((stableConjugacy hG θ).2 p).2 q y hy hys).1 Ω (𝟙 _) a
  rw [Category.id_comp] at ht
  exact ht

/-- **Transport of the split component.** A split component of `I_p` that is the split component
of the twisted centre factors through `I_q` as a split component of `I_q`. -/
theorem splitComponent {θ : G ≅ G} {p q : rationalPoints G} {x : Geom G}
    (hx : endpoint θ p x = geometricPoint q) (hs : IsStableTransporter hG θ p x)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ stable hG θ p}
    (ha : IsSplitComponent a) (ht : IsTwistedSplitComponent θ (a ≫ stableι hG θ p)) :
    ∃ a' : A.toGrp ⟶ stable hG θ q, IsSplitComponent a' ∧
      a' ≫ stableι hG θ q = a ≫ stableι hG θ p := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hιp : IsClosedSubgroup (stableι hG θ p) := (stableCentralizer hG θ p).1
  have hιq : IsClosedSubgroup (stableι hG θ q) := (stableCentralizer hG θ q).1
  have hZq : twistedCenter θ ≤ SubgroupFunctor.range (stableι hG θ q) :=
    (stableCentralizer hG θ q).2.2.1
  have : IsAffineHom (stable hG θ p).X.hom := hιp.isAffineHom
  have : IsAffineHom A.toGrp.X.hom := ha.1.1.1.isAffineHom
  have : Smooth A.toGrp.X.hom := ha.1.1.1.smooth
  have hcentral : IsCentral (a ≫ stableι hG θ p) :=
    (isCentral_iff_range_le_center _).mpr
      (ht.2.1.trans (show twistedCenter θ ≤ center G from fun _ _ hy => hy.1))
  have hcont : SubgroupFunctor.range (a ≫ stableι hG θ p) ≤
      SubgroupFunctor.range (stableι hG θ q) := ht.2.1.trans hZq
  let a'd := ht.1.factorInClosedSubgroup hιq hcont
  have ha'ι : a'd.val ≫ stableι hG θ q = a ≫ stableι hG θ p := a'd.property.2
  have : IsClosedImmersion (stableι hG θ q).hom.hom.left := hιq
  have : Mono (stableι hG θ q).hom.hom := Over.mono_of_mono_left _
  refine ⟨a'd.val, ⟨⟨a'd.property.1,
    IsCentral.of_comp inferInstance (by rw [ha'ι]; exact hcentral)⟩, ?_⟩, ha'ι⟩
  intro A' i' hi' f hf
  have : IsAffineHom A'.toGrp.X.hom := hi'.1.1.isAffineHom
  have : Smooth A'.toGrp.X.hom := hi'.1.1.smooth
  -- Conjugation by `x` carries `I_q` into `I_p`, and `i'` is central in `I_q`.
  have hcommq : ∀ (t : Geom A'.toGrp) {c : Geom G}, c ∈ geomStable hG θ q →
      Commute (GaloisH1.onPoints (i' ≫ stableι hG θ q) t) c := by
    rintro t _ ⟨w, rfl⟩
    rw [onPoints_comp]
    exact (central_commute hi'.2 t w).map (GaloisH1.onPoints (stableι hG θ q))
  have hcomm : ∀ (σ : Gal F) (t : Geom A'.toGrp),
      (σ • x) * GaloisH1.onPoints (i' ≫ stableι hG θ q) t * (σ • x)⁻¹ =
        x * GaloisH1.onPoints (i' ≫ stableι hG θ q) t * x⁻¹ := by
    intro σ t
    set u := GaloisH1.onPoints (i' ≫ stableι hG θ q) t
    set b := TwistedConjugacy.boundary (Gal F) x σ
    have e1 : σ • x = b⁻¹ * x := by
      simp only [b, TwistedConjugacy.boundary, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    have hb : x⁻¹ * b * x ∈ geomStable hG θ q := by
      apply (conj_mem hG hx hs).mpr
      rw [show x * (x⁻¹ * b * x) * x⁻¹ = b by group]
      exact hs σ
    have hc' := (hcommq t hb).eq
    have h2 : x * u * x⁻¹ * b = b * (x * u * x⁻¹) := by
      calc x * u * x⁻¹ * b = x * (u * (x⁻¹ * b * x)) * x⁻¹ := by group
        _ = x * (x⁻¹ * b * x * u) * x⁻¹ := by rw [hc']
        _ = b * (x * u * x⁻¹) := by group
    rw [e1]
    calc b⁻¹ * x * u * (b⁻¹ * x)⁻¹ = b⁻¹ * (x * u * x⁻¹ * b) := by group
      _ = b⁻¹ * (b * (x * u * x⁻¹)) := by rw [h2]
      _ = x * u * x⁻¹ := by group
  obtain ⟨ψ₀, hψ₀⟩ := exists_conj_descent (i' ≫ stableι hG θ q) x hcomm
  have hψ₀mem : ∀ t : Geom A'.toGrp, GaloisH1.onPoints ψ₀ t ∈ geomStable hG θ p := by
    intro t
    rw [hψ₀]
    exact (conj_mem hG hx hs).mp ⟨GaloisH1.onPoints i' t, (onPoints_comp _ _ t).symm⟩
  -- Factor `ψ₀` through `I_p`.
  have hrange : SubgroupFunctor.range ψ₀ ≤ SubgroupFunctor.range (stableι hG θ p) := by
    apply range_le_of_algebraicClosurePoints ψ₀ (stableι hG θ p) hιp
    intro z
    obtain ⟨z', hz'⟩ := exists_pt z
    obtain ⟨w, hw⟩ := hψ₀mem z'
    obtain ⟨w', hw'⟩ := exists_pt' w
    refine SubgroupFunctor.mem_range.mpr ⟨w', ?_⟩
    apply Over.OverMorphism.ext
    have hw2 := congrArg CommaMorphism.left hw
    simp only [GaloisH1.onPoints, affinePointsTarget_apply, Over.comp_left] at hw2
    simp only [Over.comp_left, hw', hw2, hz']
  have hjrep : (SubgroupFunctor.range (stableι hG θ p)).IsRepresentedBy (stableι hG θ p) := by
    have : IsClosedImmersion (stableι hG θ p).hom.hom.left := hιp
    exact ⟨Over.mono_of_mono_left _, rfl⟩
  let ψ := hjrep.factorHom ψ₀ hrange
  have hψ : ψ ≫ stableι hG θ p = ψ₀ := hjrep.factorHom_comp ψ₀ hrange
  have hψc : IsCentral ψ := by
    apply isCentral_of_geom
    intro s y
    show _ * _ = _ * _
    apply closed_inj _ hιp
    rw [map_mul, map_mul, ← onPoints_comp, hψ, hψ₀]
    have hy : x⁻¹ * GaloisH1.onPoints (stableι hG θ p) y * x ∈ geomStable hG θ q := by
      apply (conj_mem hG hx hs).mpr
      rw [show x * (x⁻¹ * GaloisH1.onPoints (stableι hG θ p) y * x) * x⁻¹ =
        GaloisH1.onPoints (stableι hG θ p) y by group]
      exact ⟨y, rfl⟩
    have hc := (hcommq s hy).eq
    calc x * GaloisH1.onPoints (i' ≫ stableι hG θ q) s * x⁻¹ *
          GaloisH1.onPoints (stableι hG θ p) y =
        x * (GaloisH1.onPoints (i' ≫ stableι hG θ q) s *
          (x⁻¹ * GaloisH1.onPoints (stableι hG θ p) y * x)) * x⁻¹ := by group
      _ = x * ((x⁻¹ * GaloisH1.onPoints (stableι hG θ p) y * x) *
          GaloisH1.onPoints (i' ≫ stableι hG θ q) s) * x⁻¹ := by rw [hc]
      _ = GaloisH1.onPoints (stableι hG θ p) y *
          (x * GaloisH1.onPoints (i' ≫ stableι hG θ q) s * x⁻¹) := by group
  obtain ⟨g', hg'⟩ := IsSplitComponent.exists_factor ha hi'.1.1 hψc
  have hg'ψ₀ : g' ≫ a ≫ stableι hG θ p = ψ₀ := by rw [← Category.assoc, hg', hψ]
  have hfi : f ≫ i' ≫ stableι hG θ q = a ≫ stableι hG θ p := by
    rw [← Category.assoc, hf, ha'ι]
  -- Points of `a ≫ ι_p` are central in `G`.
  have hcen : ∀ (s : Geom A.toGrp) (y : Geom G),
      Commute (GaloisH1.onPoints (a ≫ stableι hG θ p) s) y := central_commute hcentral
  refine ⟨g', ?_, ?_⟩
  · apply cancel_closed ha.1.1.2
    apply cancel_closed hιp
    apply hom_ext_geom
    intro s
    simp only [Category.assoc, Category.id_comp]
    rw [hg'ψ₀, onPoints_comp f ψ₀, hψ₀, ← onPoints_comp f (i' ≫ stableι hG θ q), hfi,
      ← (hcen s x).eq]
    group
  · apply cancel_closed hi'.1.2
    apply cancel_closed hιq
    apply hom_ext_geom
    intro t
    simp only [Category.assoc, Category.id_comp]
    rw [hfi, hg'ψ₀]
    have hc : Commute (GaloisH1.onPoints ψ₀ t) x := by
      rw [← hg'ψ₀, onPoints_comp g' (a ≫ stableι hG θ p)]
      exact hcen _ x
    calc GaloisH1.onPoints ψ₀ t = x⁻¹ * GaloisH1.onPoints ψ₀ t * x := by
          rw [mul_assoc, hc.eq]; group
      _ = GaloisH1.onPoints (i' ≫ stableι hG θ q) t := by rw [hψ₀ t]; group

/-- **Ellipticity is invariant under stable conjugacy.** -/
theorem isElliptic {θ : G ≅ G} {p q : rationalPoints G} (hpq : StablyConjugate hG θ p q)
    (hp : IsElliptic hG θ p) : IsElliptic hG θ q := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨x, hx, hs⟩ := hpq
  obtain ⟨hqs, A, a, ha, ht⟩ := hp
  obtain ⟨a', ha', he⟩ := splitComponent hG hx hs ha ht
  exact ⟨quasiSemisimple θ hx hqs, A, a', ha', by rw [he]; exact ht⟩

end EllipticTransport

end Langlands.Stabilization.TwistedElliptic
