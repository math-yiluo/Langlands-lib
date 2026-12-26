import Langlands.Stabilization.TwistedElliptic.EllipticClasses
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.Ngo.LieOrbital
import Langlands.Stabilization.TwistedElliptic.EllipticTransport

/-! # Rational elliptic classes inside a stable class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer
open GroupScheme.GaloisPointComparison GaloisH1
open TwistedConjugacy (boundary)

universe u

namespace EllipticClasses

open EllipticTransport (closed_inj conj_mem)

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

/-- An equivalence relation admits a set of representatives. -/
theorem exists_representatives {X : Type*} {R : X → X → Prop} (hR : Equivalence R) :
    ∃ Γ : Set X, ∀ p, ∃! q : Γ, R p q := by
  let s : Setoid X := ⟨R, hR⟩
  refine ⟨Set.range (fun c : Quotient s => c.out), fun p =>
    ⟨⟨(Quotient.mk s p).out, ⟨_, rfl⟩⟩, hR.symm (Quotient.mk_out (s := s) p), ?_⟩⟩
  rintro ⟨_, ⟨c, rfl⟩⟩ h
  apply Subtype.ext
  change c.out = (Quotient.mk s p).out
  congr 1
  rw [← Quotient.out_eq c]
  exact (Quotient.sound (s := s) h).symm

/-- Rational twisted conjugacy is an equivalence relation. -/
theorem conj_equivalence (θ : G ≅ G) :
    Equivalence (fun p q : rationalPoints G => (rationalTwist θ).IsConjugate ⊤ p q) := by
  have one (p : rationalPoints G) : (rationalTwist θ).conj 1 p = p :=
    ((rationalTwist θ).centralizer p).one_mem
  refine ⟨fun p => ⟨1, trivial, one p⟩, ?_, ?_⟩
  · rintro p q ⟨x, -, rfl⟩
    exact ⟨x⁻¹, trivial, by rw [← TwistedSpace.conj_mul, mul_inv_cancel, one]⟩
  · rintro p q r ⟨x, -, rfl⟩ ⟨y, -, rfl⟩
    exact ⟨x * y, trivial, TwistedSpace.conj_mul _ _ _ _⟩

theorem fixed_geo (r : rationalPoints G) (σ : Gal F) :
    σ • geometricPoint r = geometricPoint r := GaloisPoint.conjugate_extend _ _ _ σ _

theorem geo_mul (r s : rationalPoints G) :
    geometricPoint (r * s) = geometricPoint r * geometricPoint s := by
  simp only [geometricPoint, map_mul]

theorem geo_inv (r : rationalPoints G) :
    geometricPoint r⁻¹ = (geometricPoint r)⁻¹ := by
  simp only [geometricPoint, map_inv]

theorem geo_map (f : H ⟶ G) (r : rationalPoints H) :
    geometricPoint (rationalPoints.map f r) = onPoints f (geometricPoint r) := by
  rw [geometricPoint, rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (H.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure F)))) (rationalCoeffEquiv F H r)

theorem geo_injective [IsAffineHom G.X.hom] :
    Function.Injective (geometricPoint : rationalPoints G → Geom G) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact fun r s h => (rationalCoeffEquiv F G).injective
    (GaloisPoint.extend_injective F (AlgebraicClosure F) G h)

/-- The geometric point of a rational conjugate is the endpoint of its conjugator. -/
theorem geo_conj (θ : G ≅ G) (g q : rationalPoints G) :
    geometricPoint ((rationalTwist θ).conj g q) = endpoint θ q (geometricPoint g) := by
  change geometricPoint (g⁻¹ * q * rationalPoints.map θ.hom g) = _
  rw [geo_mul, geo_mul, geo_inv, geo_map]
  rfl

theorem endpoint_mul (θ : G ≅ G) {p q : rationalPoints G} {x : Geom G}
    (h : endpoint θ p x = geometricPoint q) (y : Geom G) :
    endpoint θ p (x * y) = endpoint θ q y := by
  rw [endpoint, endpoint, ← h, endpoint, map_mul]
  group

variable [CharZero F]

theorem descend [IsAffineHom G.X.hom] {x : Geom G} (hx : ∀ σ : Gal F, σ • x = x) :
    ∃ r : rationalPoints G, geometricPoint r = x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) G x).mpr hx
  obtain ⟨r, rfl⟩ := (rationalCoeffEquiv F G).surjective z
  exact ⟨r, hz⟩

variable (hG : IsConnectedReductive G) {θ : G ≅ G} {p q : rationalPoints G} {x y : Geom G}

omit [CharZero F] in
theorem mem_full_iff : x ∈ geomFull hG θ p ↔ endpoint θ p x = geometricPoint p := by
  have hp : geometricPoint p = G.constantPoint p Ω := by
    apply Over.OverMorphism.ext
    change baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F G p).left =
      baseMap F (AlgebraicClosure F) ≫ p.left
    rw [rationalCoeffEquiv_left]
  change x ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier Ω ↔ _
  rw [(full hG θ p).represents.2, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, ← hp, mul_inv_eq_iff_eq_mul,
    endpoint, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact Iff.rfl

theorem stable_le_full (θ : G ≅ G) (p : rationalPoints G) {a : Geom G}
    (ha : a ∈ geomStable hG θ p) : a ∈ geomFull hG θ p := by
  obtain ⟨t, rfl⟩ := ha
  refine ⟨onPoints (intoFull hG θ p) t, ?_⟩
  simp only [onPoints, affinePointsTarget_apply, stableι, intoFull, Grp.comp_hom_hom,
    Category.assoc]

theorem change_rep (hs : IsStableTransporter hG θ p x)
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

/-- The class `c` is represented by a lift of the coboundary of `x`. -/
def Inv (θ : G ≅ G) (p : rationalPoints G) (x : Geom G) (c : GaloisH1 (stable hG θ p)) : Prop :=
  ∃ z : GaloisZ1 (stable hG θ p), c = Quotient.mk _ z ∧
    ∀ σ : Gal F, onPoints (stableι hG θ p) (z.val.val σ) = boundary (Gal F) x σ

theorem Inv.transporter {c : GaloisH1 (stable hG θ p)} (h : Inv hG θ p x c) :
    IsStableTransporter hG θ p x := by
  obtain ⟨z, -, hz⟩ := h
  exact fun σ => ⟨_, hz σ⟩

theorem exists_inv (hs : IsStableTransporter hG θ p x) :
    ∃ c, Inv hG θ p x c := by
  have h (σ : Gal F) : ∃ a, onPoints (stableι hG θ p) a = boundary (Gal F) x σ := hs σ
  choose z hz using h
  have hi := closed_inj _ (stableCentralizer hG θ p).1
  refine ⟨_, ⟨⟨⟨z, ?_⟩, ?_⟩, rfl, hz⟩⟩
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
theorem class_eq_iff (f : H ⟶ G) (hf : IsClosedSubgroup f) (z w : GaloisZ1 H) :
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

/-- Left translation by the stable centralizer does not change the class. -/
theorem Inv.left {c : GaloisH1 (stable hG θ p)} (h : Inv hG θ p x c) {a : Geom G}
    (ha : a ∈ geomStable hG θ p) : Inv hG θ p (a * x) c := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨w, hw⟩ := exists_inv hG (change_rep hG (Inv.transporter hG ⟨z, rfl, hz⟩)
    (show a * x * x⁻¹ ∈ geomStable hG θ p by rwa [mul_inv_cancel_right]))
  obtain ⟨w, rfl, hw'⟩ := hw
  refine ⟨w, (class_eq_iff _ (stableCentralizer hG θ p).1 z w).mpr ⟨a⁻¹,
    (geomStable hG θ p).inv_mem ha, fun σ => ?_⟩, hw'⟩
  rw [hw', hz]
  simp only [boundary, smul_mul', smul_inv']
  group

/-- Right translation by a rational point does not change the coboundary. -/
theorem Inv.right {c : GaloisH1 (stable hG θ p)} (h : Inv hG θ p x c) (g : rationalPoints G) :
    Inv hG θ p (x * geometricPoint g) c := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨z, rfl, fun σ => ?_⟩
  rw [hz, boundary, boundary, smul_mul', fixed_geo]
  group

theorem Inv.unique {c d : GaloisH1 (stable hG θ p)} (hc : Inv hG θ p x c)
    (hd : Inv hG θ p x d) : c = d := by
  obtain ⟨z, rfl, hz⟩ := hc
  obtain ⟨w, rfl, hw⟩ := hd
  refine (class_eq_iff _ (stableCentralizer hG θ p).1 z w).mpr
    ⟨1, (geomStable hG θ p).one_mem, fun σ => ?_⟩
  rw [hw, hz]
  simp

/-- Two representatives of one class differ by a stable left and a rational right factor. -/
theorem Inv.factor {c : GaloisH1 (stable hG θ p)} (hx : Inv hG θ p x c) (hy : Inv hG θ p y c) :
    ∃ a ∈ geomStable hG θ p, ∃ g : rationalPoints G, geometricPoint g = x⁻¹ * a * y := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨w, hzw, hw⟩ := hy
  obtain ⟨a, ha, h⟩ := (class_eq_iff _ (stableCentralizer hG θ p).1 z w).mp hzw
  have hf (σ : Gal F) : σ • (x⁻¹ * a * y) = x⁻¹ * a * y := by
    have e := h σ
    rw [hw, hz, boundary, boundary] at e
    rw [smul_mul', smul_mul', smul_inv']
    calc
      _ = x⁻¹ * a * (a⁻¹ * (x * (σ • x)⁻¹) * σ • a) * σ • y := by group
      _ = _ := by rw [← e]; group
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨r, hr⟩ := descend hf
  exact ⟨a, ha, r, hr⟩

/-- A coboundary always dies in the ambient cohomology. -/
theorem Inv.kernel {c : GaloisH1 (stable hG θ p)} (h : Inv hG θ p x c) :
    GaloisH1.map (stableι hG θ p) c = GaloisH1.neutral G := by
  obtain ⟨z, rfl, hz⟩ := h
  apply Quotient.sound
  refine ⟨x, fun σ => ?_⟩
  change 1 = x⁻¹ * onPoints (stableι hG θ p) (z.val.val σ) * σ • x
  rw [hz, boundary]
  group

theorem exists_kernel (hs : IsStableTransporter hG θ p x) :
    ∃ k : RationalKernel hG θ p, Inv hG θ p x k.val := by
  obtain ⟨c, hc⟩ := exists_inv hG hs
  exact ⟨⟨c, Inv.kernel hG hc⟩, hc⟩

/-- A coboundary of a point of `G_p` dies in the cohomology of `G_p`. -/
theorem Inv.indexKernel {c : GaloisH1 (stable hG θ p)} (h : Inv hG θ p x c)
    (hx : x ∈ geomFull hG θ p) :
    GaloisH1.map (intoFull hG θ p) c = GaloisH1.neutral _ := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨t, ht⟩ := hx
  apply Quotient.sound
  refine ⟨t, fun σ => ?_⟩
  change 1 = t⁻¹ * onPoints (intoFull hG θ p) (z.val.val σ) * σ • t
  apply closed_inj _ (full hG θ p).closed
  change onPoints (full hG θ p).hom t = x at ht
  have hc : onPoints (full hG θ p).hom (onPoints (intoFull hG θ p) (z.val.val σ)) =
      onPoints (stableι hG θ p) (z.val.val σ) := by
    simp only [onPoints, affinePointsTarget_apply, stableι, intoFull, Grp.comp_hom_hom,
      Category.assoc]
  rw [map_one, map_mul, map_mul, map_inv, hc, onPoints_smul, ht, hz, boundary]
  group

/-- Every class in the kernel for `G_p` is the coboundary of a point of `G_p`. -/
theorem exists_full (j : IndexKernel hG θ p) :
    ∃ u ∈ geomFull hG θ p, Inv hG θ p u j.val := by
  obtain ⟨k, hk⟩ := j
  obtain ⟨z, rfl⟩ := Quotient.exists_rep k
  change (Quotient.mk _ (push (intoFull hG θ p) z) : GaloisH1 _) = neutral _ at hk
  obtain ⟨t, ht⟩ := Quotient.exact hk
  refine ⟨onPoints (full hG θ p).hom t, ⟨t, rfl⟩, z, rfl, fun σ => ?_⟩
  have e := ht σ
  change 1 = t⁻¹ * onPoints (intoFull hG θ p) (z.val.val σ) * σ • t at e
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, mul_one, ← mul_inv_eq_iff_eq_mul] at e
  have hc : onPoints (full hG θ p).hom (onPoints (intoFull hG θ p) (z.val.val σ)) =
      onPoints (stableι hG θ p) (z.val.val σ) := by
    simp only [onPoints, affinePointsTarget_apply, stableι, intoFull, Grp.comp_hom_hom,
      Category.assoc]
  rw [← hc, ← e, map_mul, map_inv, onPoints_smul]
  rfl

/-- Composition with a stable transporter from `p` to `q`. -/
theorem transporter_mul (hy : endpoint θ p y = geometricPoint q)
    (hys : IsStableTransporter hG θ p y) (hx : IsStableTransporter hG θ q x) :
    IsStableTransporter hG θ p (y * x) := by
  intro σ
  have ht := (((stableConjugacy hG θ).2 p).2 q y hy hys).1 Ω (𝟙 _) (boundary (Gal F) x σ)
  rw [Category.id_comp] at ht
  have e : boundary (Gal F) (y * x) σ =
      y * boundary (Gal F) x σ * y⁻¹ * boundary (Gal F) y σ := by
    simp only [boundary, smul_mul', mul_inv_rev]
    group
  rw [e]
  exact (geomStable hG θ p).mul_mem (ht.mp (hx σ)) (hys σ)

theorem transporter_inv_mul (hy : endpoint θ p y = geometricPoint q)
    (hys : IsStableTransporter hG θ p y) (hx : IsStableTransporter hG θ p x) :
    IsStableTransporter hG θ q (y⁻¹ * x) := by
  intro σ
  apply (conj_mem hG hy hys).mpr
  have e : y * boundary (Gal F) (y⁻¹ * x) σ * y⁻¹ =
      boundary (Gal F) x σ * (boundary (Gal F) y σ)⁻¹ := by
    simp only [boundary, smul_mul', smul_inv', mul_inv_rev, inv_inv]
    group
  rw [e]
  exact (geomStable hG θ p).mul_mem (hx σ) ((geomStable hG θ p).inv_mem (hys σ))

variable (θ) in
/-- Every kernel class at an elliptic point is represented by an element of `Γ`. -/
theorem exists_represents
    (h1 : ∀ p q : rationalPoints G, IsElliptic hG θ p → StablyConjugate hG θ p q →
      IsElliptic hG θ q)
    {Γ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ) (hp : IsElliptic hG θ p)
    (k : RationalKernel hG θ p) : ∃ q : Γ, Represents hG θ p k q.val.val := by
  obtain ⟨w, hw⟩ := Quotient.exists_rep k.val
  have hk := k.property
  rw [← hw] at hk
  change (Quotient.mk _ (push (stableι hG θ p) w) : GaloisH1 _) = neutral _ at hk
  obtain ⟨t, ht⟩ := Quotient.exact hk
  have hz (σ : Gal F) : onPoints (stableι hG θ p) (w.val.val σ) = boundary (Gal F) t σ := by
    have e := ht σ
    change 1 = t⁻¹ * onPoints (stableι hG θ p) (w.val.val σ) * σ • t at e
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, mul_one, ← mul_inv_eq_iff_eq_mul] at e
    rw [← e]
    rfl
  have hinv : Inv hG θ p t k.val := ⟨w, hw.symm, hz⟩
  have hs : IsStableTransporter hG θ p t := hinv.transporter
  obtain ⟨f, -, hf, -⟩ := ((stableConjugacy hG θ).2 p).1
  let c : FixedCosets hG θ p := ⟨Quotient.mk _ t, fun _ hy =>
    change_rep hG hs (QuotientGroup.rightRel_apply.mp (Quotient.exact hy.symm))⟩
  have hgeo : geometricPoint (f c).val = endpoint θ p t := hf c t rfl
  obtain ⟨⟨g₀, hg₀⟩, ⟨g, -, hg⟩, -⟩ := hΓ ⟨(f c).val, h1 p _ hp (f c).property⟩
  refine ⟨⟨g₀, hg₀⟩, t * geometricPoint g, ?_, hinv.right hG g⟩
  rw [endpoint_mul θ hgeo.symm, ← geo_conj, hg]

variable (θ) in
/-- Two elements of `Γ` representing one kernel class coincide. -/
theorem represents_unique {Γ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ)
    {k : RationalKernel hG θ p} {q₁ q₂ : Γ} (h₁ : Represents hG θ p k q₁.val.val)
    (h₂ : Represents hG θ p k q₂.val.val) : q₁ = q₂ := by
  obtain ⟨x₁, e₁, i₁⟩ := h₁
  obtain ⟨x₂, e₂, i₂⟩ := h₂
  obtain ⟨a, ha, g, hg⟩ := Inv.factor hG (c := k.val) i₁ i₂
  have hc : (rationalTwist θ).conj g q₁.val.val = q₂.val.val := by
    have : IsAffineHom G.X.hom := hG.isAffineHom
    apply geo_injective
    rw [geo_conj, ← endpoint_mul θ e₁, hg, ← e₂,
      show x₁ * (x₁⁻¹ * a * x₂) = a * x₂ by group,
      endpoint_mul θ ((mem_full_iff hG).mp (stable_le_full hG θ p ha))]
  obtain ⟨q, -, hq⟩ := hΓ q₂.val
  rw [hq q₂ ((conj_equivalence θ).refl _),
    hq q₁ ((conj_equivalence θ).symm ⟨g, trivial, hc⟩)]

variable (θ) in
/-- The counting part of V.2.1, given the stability of ellipticity. -/
theorem counting
    (h1 : ∀ p q : rationalPoints G, IsElliptic hG θ p → StablyConjugate hG θ p q →
      IsElliptic hG θ q)
    (Γ S : Set (EllipticPoint hG θ)) (hΓ : IsGamma hG θ Γ) (hS : IsSigma hG θ S) :
    ∃ r : GroupedClasses hG θ S → Γ, IsClassMap hG θ r ∧
      ∀ q : Γ, Nonempty ({z // r z = q} ≃ IndexKernel hG θ q.val.val) := by
  have hE (z : GroupedClasses hG θ S) :
      ∃! q : Γ, Represents hG θ z.1.val.val z.2 q.val.val := by
    obtain ⟨q, hq⟩ := exists_represents hG θ h1 hΓ z.1.val.property z.2
    exact ⟨q, hq, fun q' hq' => represents_unique hG θ hΓ hq' hq⟩
  choose r hr using hE
  have hcl : IsClassMap hG θ r := fun z q =>
    ⟨fun h => h ▸ (hr z).1, fun h => ((hr z).2 q h).symm⟩
  refine ⟨r, hcl, fun q => ?_⟩
  obtain ⟨p₀, hp₀, hu⟩ := hS q.val
  obtain ⟨y, hy, hys⟩ := (stableConjugacy hG θ).1.symm hp₀
  choose u huf hui using exists_full hG (θ := θ) (p := q.val.val)
  have hK (j : IndexKernel hG θ q.val.val) :
      ∃ k : RationalKernel hG θ p₀.val.val, Inv hG θ p₀.val.val (y * u j) k.val :=
    exists_kernel hG (transporter_mul hG hy hys (hui j).transporter)
  choose k hk using hK
  have he (j : IndexKernel hG θ q.val.val) :
      endpoint θ p₀.val.val (y * u j) = geometricPoint q.val.val := by
    rw [endpoint_mul θ hy, ← (mem_full_iff hG).mp (huf j)]
  refine ⟨(Equiv.ofBijective (fun j => ⟨⟨p₀, k j⟩, (hcl _ _).mpr ⟨y * u j, he j, hk j⟩⟩)
    ⟨fun j j' hjj => ?_, fun ⟨⟨p, k'⟩, hz⟩ => ?_⟩).symm⟩
  · have hkk : k j = k j' := by
      have := congrArg Subtype.val hjj
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
      exact this
    obtain ⟨a, ha, g, hg⟩ := Inv.factor hG (hk j) (hkk ▸ hk j')
    have hb : y⁻¹ * a⁻¹ * y ∈ geomStable hG θ q.val.val := by
      apply (conj_mem hG hy hys).mpr
      rw [show y * (y⁻¹ * a⁻¹ * y) * y⁻¹ = a⁻¹ by group]
      exact (geomStable hG θ _).inv_mem ha
    have h' := ((hui j).right hG g).left hG hb
    rw [hg, show y⁻¹ * a⁻¹ * y * (u j * ((y * u j)⁻¹ * a * (y * u j'))) = u j' by group] at h'
    exact Subtype.ext (h'.unique hG (hui j'))
  · obtain ⟨x, ex, ix⟩ := (hcl _ _).mp hz
    have hst : StablyConjugate hG θ p.val.val q.val.val := ⟨x, ex, Inv.transporter hG ix⟩
    obtain rfl : p = p₀ := hu p ((stableConjugacy hG θ).1.symm hst)
    have hux : endpoint θ q.val.val (y⁻¹ * x) = geometricPoint q.val.val := by
      rw [← endpoint_mul θ hy, mul_inv_cancel_left, ex]
    obtain ⟨c, hc⟩ := exists_inv hG (transporter_inv_mul hG hy hys (Inv.transporter hG ix))
    let j : IndexKernel hG θ q.val.val := ⟨c, hc.indexKernel hG ((mem_full_iff hG).mpr hux)⟩
    refine ⟨j, Subtype.ext ?_⟩
    obtain ⟨a, ha, g, hg⟩ := Inv.factor hG (c := c) (hui j) hc
    have hb : y * a⁻¹ * y⁻¹ ∈ geomStable hG θ p.val.val :=
      (conj_mem hG hy hys).mp ((geomStable hG θ _).inv_mem ha)
    have h' := ((hk j).right hG g).left hG hb
    rw [hg, show y * a⁻¹ * y⁻¹ * (y * u j * ((u j)⁻¹ * a * (y⁻¹ * x))) = x by group] at h'
    change (⟨p, k j⟩ : GroupedClasses hG θ S) = ⟨p, k'⟩
    rw [Subtype.ext (h'.unique hG ix)]

end EllipticClasses

open EllipticClasses in
/-- Labesse V.2.1, for a connected reductive group `G` over a number field `F` and an
`F`-automorphism `θ`: ellipticity is stable under stable conjugacy, both systems of
representatives exist, and for any two systems of representatives there is a class map whose
fibre at `q` is in bijection with `ker[H¹(F, I_q) → H¹(F, G_q)]`, where `I_q` is the stable
twisted centralizer and `G_q` the full twisted centralizer of `qθ`. -/
theorem ellipticClasses : EllipticClassesStatement.{u} := by
  intro F _ _ G hG θ
  have h1 : ∀ p q : rationalPoints G, IsElliptic hG θ p → StablyConjugate hG θ p q →
      IsElliptic hG θ q := fun _ _ hp hpq => EllipticTransport.isElliptic hG hpq hp
  refine ⟨h1, ?_, ?_, fun Γ S hΓ hS => counting hG θ h1 Γ S hΓ hS⟩
  · obtain ⟨Γ, hΓ⟩ := exists_representatives
      (R := fun p q : EllipticPoint hG θ => (rationalTwist θ).IsConjugate ⊤ p.val q.val)
      ⟨fun p => (conj_equivalence θ).refl p.val, fun h => (conj_equivalence θ).symm h,
        fun h h' => (conj_equivalence θ).trans h h'⟩
    exact ⟨Γ, hΓ⟩
  · obtain ⟨S, hS⟩ := exists_representatives
      (R := fun p q : EllipticPoint hG θ => StablyConjugate hG θ p.val q.val)
      ⟨fun p => (stableConjugacy hG θ).1.refl p.val, fun h => (stableConjugacy hG θ).1.symm h,
        fun h h' => (stableConjugacy hG θ).1.trans h h'⟩
    exact ⟨S, hS⟩

end Langlands.Stabilization.TwistedElliptic
