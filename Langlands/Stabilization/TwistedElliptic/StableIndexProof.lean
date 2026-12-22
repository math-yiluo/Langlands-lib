import Langlands.Stabilization.TwistedElliptic.StableIndex
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.Ngo.LieOrbital

/-! # Fixed components and the rational centralizer index -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer QuotientIntegration
open GroupScheme.GaloisPointComparison GaloisH1
open TwistedConjugacy (boundary)

universe u

namespace StableIndex

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

private theorem closed_inj (f : H ⟶ G) (hf : IsClosedSubgroup f) :
    Function.Injective (onPoints f) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono f.hom.hom).mp h

private theorem fixed_geo (r : rationalPoints G) (σ : Gal F) :
    σ • geometricPoint r = geometricPoint r := GaloisPoint.conjugate_extend _ _ _ σ _

private theorem geo_mul (r s : rationalPoints G) :
    geometricPoint (r * s) = geometricPoint r * geometricPoint s := by
  simp only [geometricPoint, map_mul]

private theorem geo_inv (r : rationalPoints G) :
    geometricPoint r⁻¹ = (geometricPoint r)⁻¹ := by
  simp only [geometricPoint, map_inv]

private theorem geo_map (f : H ⟶ G) (r : rationalPoints H) :
    geometricPoint (rationalPoints.map f r) = onPoints f (geometricPoint r) := by
  rw [geometricPoint, rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (H.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure F)))) (rationalCoeffEquiv F H r)

variable [CharZero F]

private theorem descend [IsAffineHom G.X.hom] {x : Geom G} (hx : ∀ σ : Gal F, σ • x = x) :
    ∃ r : rationalPoints G, geometricPoint r = x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) G x).mpr hx
  obtain ⟨r, rfl⟩ := (rationalCoeffEquiv F G).surjective z
  exact ⟨r, hz⟩

private theorem mem_geo [IsAffineHom G.X.hom] (f : H ⟶ G) (hf : IsClosedSubgroup f)
    (r : rationalPoints G) :
    geometricPoint r ∈ (onPoints f).range ↔ r ∈ (rationalPoints.map f).range := by
  constructor
  · rintro ⟨x, hx⟩
    have : IsAffineHom H.X.hom := hf.isAffineHom
    obtain ⟨s, hs⟩ := descend (x := x) (fun σ => closed_inj f hf (by
      rw [onPoints_smul, hx, fixed_geo]))
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    refine ⟨s, (rationalCoeffEquiv F G).injective
      (GaloisPoint.extend_injective F (AlgebraicClosure F) G ?_)⟩
    change geometricPoint (rationalPoints.map f s) = geometricPoint r
    rw [geo_map, hs, hx]
  · rintro ⟨s, rfl⟩
    exact ⟨_, (geo_map f s).symm⟩

variable (hG : IsConnectedReductive G) {θ : G ≅ G} {p q : rationalPoints G} {x y : Geom G}

private theorem mem_full (θ : G ≅ G) (p r : rationalPoints G) :
    geometricPoint r ∈ geomFull hG θ p ↔ r ∈ (rationalTwist θ).centralizer p := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have hr := (schemeCentralizer G θ p (full hG θ p).group (full hG θ p).hom
    (full hG θ p).represents).1
  rw [← hr]
  exact mem_geo (full hG θ p).hom (full hG θ p).closed r

private theorem mem_stable (θ : G ≅ G) (p r : rationalPoints G) :
    geometricPoint r ∈ geomStable hG θ p ↔ r ∈ stablePoints hG θ p := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  exact mem_geo (stableι hG θ p) (stableCentralizer hG θ p).1 r

omit [CharZero F] in
private theorem full_endpoint (hx : x ∈ geomFull hG θ p) : endpoint θ p x = geometricPoint p := by
  have hp : geometricPoint p = G.constantPoint p Ω := by
    apply Over.OverMorphism.ext
    change baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F G p).left =
      baseMap F (AlgebraicClosure F) ≫ p.left
    rw [rationalCoeffEquiv_left]
  change x ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier Ω at hx
  rw [(full hG θ p).represents.2, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, ← hp, mul_inv_eq_iff_eq_mul] at hx
  rw [endpoint, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact hx

private theorem transport (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) (t : Geom G) :
    (t ∈ geomStable hG θ q ↔ x * t * x⁻¹ ∈ geomStable hG θ p) ∧
    (t ∈ geomFull hG θ q ↔ x * t * x⁻¹ ∈ geomFull hG θ p) := by
  obtain ⟨hi, hc, -⟩ := ((stableConjugacy hG θ).2 p).2 q x hx hs
  have h₁ := hi Ω (𝟙 _) t
  have h₂ := hc Ω (𝟙 _) t
  rw [Category.id_comp] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem normalizes (hx : x ∈ geomFull hG θ p)
    (hs : IsStableTransporter hG θ p x) (t : Geom G) :
    t ∈ geomStable hG θ p ↔ x * t * x⁻¹ ∈ geomStable hG θ p :=
  (transport hG (full_endpoint hG hx) hs t).1

private theorem change_rep (hs : IsStableTransporter hG θ p x)
    (hy : y * x⁻¹ ∈ geomStable hG θ p) : IsStableTransporter hG θ p y := by
  intro σ
  obtain ⟨a, ha⟩ := (show y * x⁻¹ ∈ (onPoints (stableι hG θ p)).range from hy)
  have hσ : σ • (y * x⁻¹) ∈ geomStable hG θ p :=
    ⟨_, (onPoints_smul (stableι hG θ p) σ a).trans (congrArg (σ • ·) ha)⟩
  have e : boundary (Gal F) y σ =
      y * x⁻¹ * boundary (Gal F) x σ * (σ • (y * x⁻¹))⁻¹ := by
    rw [boundary, boundary, smul_mul', smul_inv']
    group
  rw [e]
  exact (geomStable hG θ p).mul_mem ((geomStable hG θ p).mul_mem hy (hs σ))
    ((geomStable hG θ p).inv_mem hσ)

private def component (hx : x ∈ geomFull hG θ p) (hs : IsStableTransporter hG θ p x) :
    FixedComponents hG θ p :=
  ⟨⟨Quotient.mk _ x, fun _ hy =>
    change_rep hG hs (QuotientGroup.rightRel_apply.mp (Quotient.exact hy.symm))⟩, x, hx, rfl⟩

private theorem component_eq {c d : FixedComponents hG θ p}
    (hc : Quotient.mk _ x = c.val.val) (hd : Quotient.mk _ y = d.val.val) :
    c = d ↔ y * x⁻¹ ∈ geomStable hG θ p := by
  rw [Subtype.ext_iff, Subtype.ext_iff, ← hc, ← hd, Quotient.eq, QuotientGroup.rightRel_apply]

private theorem into_comp (θ : G ≅ G) (p : rationalPoints G) (a : Geom (stable hG θ p)) :
    onPoints (full hG θ p).hom (onPoints (intoFull hG θ p) a) =
      onPoints (stableι hG θ p) a := by
  simp only [onPoints, affinePointsTarget_apply, stableι, intoFull, Grp.comp_hom_hom, Category.assoc]

/-- Lift the boundary through the injective stable inclusion, including continuity. -/
private theorem lift_boundary (hs : IsStableTransporter hG θ p x) :
    ∃ z : GaloisZ1 (stable hG θ p), ∀ σ : Gal F,
      onPoints (stableι hG θ p) (z.val.val σ) = boundary (Gal F) x σ := by
  have h (σ : Gal F) : ∃ a, onPoints (stableι hG θ p) a = boundary (Gal F) x σ := hs σ
  choose z hz using h
  have hi := closed_inj _ (stableCentralizer hG θ p).1
  refine ⟨⟨⟨z, ?_⟩, ?_⟩, hz⟩
  · intro σ τ
    apply hi
    rw [map_mul, onPoints_smul, hz, hz, hz]
    simp only [boundary, mul_smul, smul_mul', smul_inv']
    group
  · have : IsAffineHom G.X.hom := hG.isAffineHom
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    have : Smooth G.X.hom := hG.smooth
    have lc : IsLocallyConstant (fun σ : Gal F => σ • x) :=
      GaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) G x
    rw [IsLocallyConstant.iff_eventually_eq] at lc ⊢
    intro σ
    filter_upwards [lc σ] with τ hτ
    apply hi
    rw [hz, hz, boundary, boundary, hτ]

omit [CharZero F] in
private theorem class_eq_iff (f : H ⟶ G) (hf : IsClosedSubgroup f) (z w : GaloisZ1 H) :
    (Quotient.mk _ z : GaloisH1 H) = Quotient.mk _ w ↔
      ∃ a ∈ (onPoints f).range, ∀ σ : Gal F,
        onPoints f (w.val.val σ) = a⁻¹ * onPoints f (z.val.val σ) * σ • a := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨_, ⟨a, rfl⟩, fun σ => ?_⟩
    rw [ha σ, map_mul, map_mul, map_inv, onPoints_smul]
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    refine ⟨a, fun σ => closed_inj f hf ?_⟩
    rw [map_mul, map_mul, map_inv, onPoints_smul, ha]

/-- Equal cosets give cohomologous lifted boundaries. -/
private theorem same_class {z w : GaloisZ1 (stable hG θ p)}
    (hz : ∀ σ, onPoints (stableι hG θ p) (z.val.val σ) = boundary (Gal F) x σ)
    (hw : ∀ σ, onPoints (stableι hG θ p) (w.val.val σ) = boundary (Gal F) y σ)
    (h : y * x⁻¹ ∈ geomStable hG θ p) :
    (Quotient.mk _ z : GaloisH1 (stable hG θ p)) = Quotient.mk _ w := by
  apply (class_eq_iff _ (stableCentralizer hG θ p).1 z w).mpr
  refine ⟨(y * x⁻¹)⁻¹, (geomStable hG θ p).inv_mem h, fun σ => ?_⟩
  rw [hw, hz]
  simp only [boundary, smul_mul', smul_inv']
  group

private theorem boundary_exists (θ : G ≅ G) (p : rationalPoints G) :
    ∃ d : FixedComponents hG θ p → IndexKernel hG θ p, IsBoundary hG θ p d := by
  have aux (c : FixedComponents hG θ p) : ∃ k : IndexKernel hG θ p,
      ∀ x : Geom G, Quotient.mk _ x = c.val.val →
        ∃ z : GaloisZ1 (stable hG θ p), k.val = Quotient.mk _ z ∧
          ∀ σ, onPoints (stableι hG θ p) (z.val.val σ) = boundary (Gal F) x σ := by
    obtain ⟨x, ⟨t, ht⟩, hx⟩ := c.property
    obtain ⟨z, hz⟩ := lift_boundary hG (c.val.property x hx)
    refine ⟨⟨Quotient.mk _ z, ?_⟩, ?_⟩
    · change (Quotient.mk _ (push (intoFull hG θ p) z) : GaloisH1 _) = neutral _
      apply Quotient.sound
      refine ⟨t, fun σ => ?_⟩
      change 1 = t⁻¹ * onPoints (intoFull hG θ p) (z.val.val σ) * σ • t
      apply closed_inj _ (full hG θ p).closed
      change onPoints (full hG θ p).hom t = x at ht
      rw [map_one, map_mul, map_mul, map_inv, into_comp, onPoints_smul, ht, hz, boundary]
      group
    · intro y hy
      obtain ⟨w, hw⟩ := lift_boundary hG (c.val.property y hy)
      exact ⟨w, same_class hG hz hw (QuotientGroup.rightRel_apply.mp
        (Quotient.exact (hx.trans hy.symm))), hw⟩
  choose d hd using aux
  exact ⟨d, hd⟩

variable {d : FixedComponents hG θ p → IndexKernel hG θ p}

private theorem boundary_value (hd : IsBoundary hG θ p d)
    {c : FixedComponents hG θ p} (hx : Quotient.mk _ x = c.val.val)
    {z : GaloisZ1 (stable hG θ p)}
    (hz : ∀ σ, onPoints (stableι hG θ p) (z.val.val σ) = boundary (Gal F) x σ) :
    (d c).val = Quotient.mk _ z := by
  obtain ⟨w, hw, hw'⟩ := hd c x hx
  exact hw.trans (same_class hG hw' hz (by simp))

/-- A trivialization of the pushed-forward class produces a fixed component. -/
private theorem boundary_surj (hd : IsBoundary hG θ p d) : Function.Surjective d := by
  rintro ⟨k, hk⟩
  obtain ⟨z, rfl⟩ := Quotient.exists_rep k
  change (Quotient.mk _ (push (intoFull hG θ p) z) : GaloisH1 _) = neutral _ at hk
  obtain ⟨t, ht⟩ := Quotient.exact hk
  let x := onPoints (full hG θ p).hom t
  have hz (σ : Gal F) : onPoints (stableι hG θ p) (z.val.val σ) = boundary (Gal F) x σ := by
    have e := ht σ
    change 1 = t⁻¹ * onPoints (intoFull hG θ p) (z.val.val σ) * σ • t at e
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, mul_one, ← mul_inv_eq_iff_eq_mul] at e
    rw [← into_comp, ← e, map_mul, map_inv, onPoints_smul]
    rfl
  have hs : IsStableTransporter hG θ p x := fun σ => ⟨_, hz σ⟩
  refine ⟨component hG (x := x) ⟨t, rfl⟩ hs, Subtype.ext ?_⟩
  exact boundary_value hG hd (x := x) rfl hz

/-- Cohomologous boundaries differ by a stable left factor and a rational right factor. -/
private theorem rational_factor (hd : IsBoundary hG θ p d) {c b : FixedComponents hG θ p}
    (hx : x ∈ geomFull hG θ p) (hc : Quotient.mk _ x = c.val.val)
    (hy : y ∈ geomFull hG θ p) (hb : Quotient.mk _ y = b.val.val) (he : d c = d b) :
    ∃ r : (rationalTwist θ).centralizer p, y * (x * geometricPoint r.val)⁻¹ ∈ geomStable hG θ p := by
  obtain ⟨z, hz, hz'⟩ := hd c x hc
  obtain ⟨w, hw, hw'⟩ := hd b y hb
  obtain ⟨a, ha, h⟩ := (class_eq_iff _ (stableCentralizer hG θ p).1 z w).mp
    (hz.symm.trans ((congrArg Subtype.val he).trans hw))
  have hf (σ : Gal F) : σ • (x⁻¹ * a * y) = x⁻¹ * a * y := by
    have e := h σ
    rw [hw', hz', boundary, boundary] at e
    rw [smul_mul', smul_mul', smul_inv']
    calc
      _ = x⁻¹ * a * (a⁻¹ * (x * (σ • x)⁻¹) * σ • a) * σ • y := by group
      _ = _ := by rw [← e]; group
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨r, hr⟩ := descend hf
  have hac : a ∈ geomFull hG θ p := by
    obtain ⟨t, rfl⟩ := ha
    exact ⟨_, into_comp hG θ p t⟩
  have rc := (mem_full hG θ p r).mp (by
    rw [hr]
    exact (geomFull hG θ p).mul_mem ((geomFull hG θ p).mul_mem
      ((geomFull hG θ p).inv_mem hx) hac) hy)
  refine ⟨⟨r, rc⟩, ?_⟩
  change y * (x * geometricPoint r)⁻¹ ∈ geomStable hG θ p
  rw [hr, show y * (x * (x⁻¹ * a * y))⁻¹ = a⁻¹ by group]
  exact (geomStable hG θ p).inv_mem ha

private theorem quotient_equiv {A B : Type*} (s : Setoid A) (f : A → B)
    (he : ∀ a b, f a = f b ↔ s.r a b) (hf : Function.Surjective f) :
    Nonempty (B ≃ Quotient s) := by
  let g : Quotient s → B := Quotient.lift f (fun a b => (he a b).mpr)
  refine ⟨(Equiv.ofBijective g ⟨?_, ?_⟩).symm⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => exact fun h => Quotient.sound ((he x y).mp h)
  · intro b
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨Quotient.mk _ a, rfl⟩

/-- With `x` chosen above `k`, right translation `r ↦ I x r` identifies the fibre. -/
private theorem fibre (hd : IsBoundary hG θ p d) (k : IndexKernel hG θ p) :
    Nonempty ({c // d c = k} ≃ RationalComponents hG θ p) := by
  obtain ⟨c, rfl⟩ := boundary_surj hG hd k
  obtain ⟨x, hx, hc⟩ := c.property
  have hs := c.val.property x hc
  obtain ⟨z, hz, hz'⟩ := hd c x hc
  have aux (r : (rationalTwist θ).centralizer p) :
      ∃ b : {b // d b = d c}, Quotient.mk _ (x * geometricPoint r.val) = b.val.val.val := by
    have hxr := (geomFull hG θ p).mul_mem hx ((mem_full hG θ p r.val).mpr r.property)
    have e (σ : Gal F) : boundary (Gal F) (x * geometricPoint r.val) σ = boundary (Gal F) x σ := by
      rw [boundary, boundary, smul_mul', fixed_geo]
      group
    have ht : IsStableTransporter hG θ p (x * geometricPoint r.val) := by
      intro σ
      rw [e]
      exact hs σ
    refine ⟨⟨component hG hxr ht, Subtype.ext ?_⟩, rfl⟩
    exact (boundary_value hG hd (x := x * geometricPoint r.val) rfl
      (z := z) (fun σ => (hz' σ).trans (e σ).symm)).trans hz.symm
  choose f hf using aux
  refine quotient_equiv (QuotientGroup.rightRel ((stablePoints hG θ p).subgroupOf
    ((rationalTwist θ).centralizer p))) f ?_ ?_
  · intro r s
    rw [Subtype.ext_iff, component_eq hG (hf r) (hf s), QuotientGroup.rightRel_apply]
    change _ ↔ s.val * r.val⁻¹ ∈ stablePoints hG θ p
    rw [← mem_stable hG θ p, geo_mul, geo_inv, normalizes hG hx hs
      (geometricPoint s.val * (geometricPoint r.val)⁻¹)]
    simp only [mul_inv_rev, mul_assoc]
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy, hyb⟩ := b.property
    obtain ⟨r, hr⟩ := rational_factor hG hd hx hc hy hyb hb.symm
    exact ⟨r, Subtype.ext ((component_eq hG (hf r) hyb).mpr hr)⟩

open IdentityComponent

omit [CharZero F] in
/-- A section in the identity component after base change is an original
identity-component point with coefficients in the larger field. -/
private theorem neutral_after_extension (C : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (r : rationalPoints (baseChanged F (AlgebraicClosure F) C))
    (hr : r ∈ rationalIdentitySubgroup (baseChanged F (AlgebraicClosure F) C)) :
    baseChangeCoeffEquiv F (AlgebraicClosure F) C r ∈
      (SubgroupFunctor.range (identityComponentι C)).carrier Ω := by
  obtain ⟨y, rfl⟩ := (mem_rationalIdentitySubgroup _ _).mp hr
  let φ := algebraMap F (AlgebraicClosure F)
  let t := y ≫ (baseChangeIso C φ).inv.hom.hom
  have he : rationalPoints.map ((GroupScheme.baseChange (specMap φ)).map
      (identityComponentι C)) t =
      y ≫ (identityComponentι (baseChanged F (AlgebraicClosure F) C)).hom.hom := by
    dsimp only [t]
    rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, baseChangeIso_inv_comp]
  refine SubgroupFunctor.mem_range.mpr ⟨baseChangeCoeffEquiv F (AlgebraicClosure F)
    (identityComponent C) t, ?_⟩
  rw [← he]
  exact (baseChangeCoeffEquiv_map F (AlgebraicClosure F) (identityComponentι C) t).symm

/-- Choose full-centralizer lifts. Equality in the finite component quotient
of the base change forces equality of the original cosets. -/
private theorem finite_components (θ : G ≅ G) (p : rationalPoints G) :
    Finite (FixedComponents hG θ p) := by
  let C := (full hG θ p).group
  let D := baseChanged F (AlgebraicClosure F) C
  let e := baseChangeCoeffEquiv F (AlgebraicClosure F) C
  let i := onPoints (full hG θ p).hom
  have aux (c : FixedComponents hG θ p) :
      ∃ r : rationalPoints D, Quotient.mk _ (i (e r)) = c.val.val := by
    obtain ⟨x, ⟨t, ht⟩, hx⟩ := c.property
    obtain ⟨r, rfl⟩ := e.surjective t
    exact ⟨r, (congrArg (Quotient.mk _) ht).trans hx⟩
  choose r hr using aux
  refine Finite.of_injective (fun c => rationalComponentProjection D (r c)) ?_
  intro c b h
  change rationalComponentProjection D (r c) = rationalComponentProjection D (r b) at h
  have h₁ : r b * (r c)⁻¹ ∈ rationalIdentitySubgroup D := by
    rw [← ker_rationalComponentProjection]
    change rationalComponentProjection D (r b * (r c)⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have h₂ := neutral_after_extension C _ h₁
  apply (component_eq hG (hr c) (hr b)).mpr
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
  apply neutral_le_stable hG θ p Ω
  obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp h₂
  refine SubgroupFunctor.mem_range.mpr ⟨u, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, hu]
  rfl

/-- For the transported representative the discrepancy of the Galois action
is a conjugation by a stable element. -/
private theorem transport_fixed (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) (hy : y ∈ geomFull hG θ q)
    (ht : IsStableTransporter hG θ q y) : IsStableTransporter hG θ p (x * y * x⁻¹) := by
  intro σ
  let a := boundary (Gal F) x σ
  let b := x⁻¹ * a⁻¹ * x
  have hb : b ∈ geomStable hG θ q := by
    apply (transport hG hx hs b).1.mpr
    rw [show x * b * x⁻¹ = a⁻¹ by dsimp only [b]; group]
    exact (geomStable hG θ p).inv_mem (hs σ)
  have h := (geomStable hG θ q).mul_mem ((normalizes hG hy ht b).mp hb) (ht σ)
  have e : boundary (Gal F) (x * y * x⁻¹) σ =
      x * (y * b * y⁻¹ * boundary (Gal F) y σ) * x⁻¹ * a := by
    simp only [b, a, boundary, smul_mul', smul_inv']
    group
  rw [e]
  exact (geomStable hG θ p).mul_mem ((transport hG hx hs _).1.mp h) (hs σ)

private theorem transport_le (h : StablyConjugate hG θ p q) :
    tildeIota hG θ q ≤ tildeIota hG θ p := by
  obtain ⟨x, hx, hs⟩ := h
  have aux (c : FixedComponents hG θ q) : ∃ y, y ∈ geomFull hG θ q ∧
      Quotient.mk _ y = c.val.val := c.property
  choose y hy hc using aux
  let f (c : FixedComponents hG θ q) : FixedComponents hG θ p :=
    component hG ((transport hG hx hs (y c)).2.mp (hy c))
      (transport_fixed hG hx hs (hy c) (c.val.property _ (hc c)))
  have : Finite (FixedComponents hG θ p) := finite_components hG θ p
  apply Nat.card_le_card_of_injective f
  intro c b he
  have hf (c) : Quotient.mk _ (x * y c * x⁻¹) = (f c).val.val := rfl
  have hbc := (component_eq hG (hf c) (hf b)).mp he
  apply (component_eq hG (hc c) (hc b)).mpr
  apply (transport hG hx hs _).1.mpr
  rw [show x * (y b * (y c)⁻¹) * x⁻¹ = x * y b * x⁻¹ * (x * y c * x⁻¹)⁻¹ by group]
  exact hbc

end StableIndex

open StableIndex

/-- The fixed component count is the rational index times the cardinality of
the pointed kernel and is invariant under stable transport. -/
theorem stableIndex : StableIndexStatement.{u} := by
  intro F _ _ G hG θ p
  obtain ⟨d, hd⟩ := boundary_exists hG θ p
  have surj := boundary_surj hG hd
  have fib := fibre hG hd
  have : Finite (FixedComponents hG θ p) := finite_components hG θ p
  have : Nonempty (FixedComponents hG θ p) :=
    ⟨component hG (geomFull hG θ p).one_mem (fun σ => by simp [boundary])⟩
  have : Finite (IndexKernel hG θ p) := Finite.of_surjective d surj
  have : Nonempty (IndexKernel hG θ p) := Nonempty.map d inferInstance
  refine ⟨⟨d, hd, surj, fib⟩, Nat.card_pos, Nat.card_pos, ?_, fun q h => ?_⟩
  · let e : FixedComponents hG θ p ≃ IndexKernel hG θ p × RationalComponents hG θ p :=
      (Equiv.sigmaFiberEquiv d).symm.trans ((Equiv.sigmaCongrRight
        (fun k => (fib k).some)).trans (Equiv.sigmaEquivProd _ _))
    exact (Nat.card_congr (e.trans (Equiv.prodComm _ _))).trans (Nat.card_prod _ _)
  · exact le_antisymm (transport_le hG ((stableConjugacy hG θ).1.symm h)) (transport_le hG h)

end Langlands.Stabilization.TwistedElliptic
