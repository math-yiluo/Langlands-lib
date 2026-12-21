import Langlands.TraceFormula.GeometricKernel.Structure
import Langlands.Representation.LanglandsClassification.StandardParabolicDatum
import Langlands.Endoscopy.Truncation.SplitCentreProof
import Langlands.Global.AdelicGroupRationalTopology

/-! # Rational Levi coordinates and normalizers on the adelic radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite NumberField
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global Global.AdelicGroupPoints TwistedParabolic

section Restrict

variable {X : Type*} [Group X] [TopologicalSpace X]

/-- Restriction of a topological group automorphism to a subgroup that it
preserves in both directions. -/
def restrictEquiv (φ : X ≃ₜ* X) (H : Subgroup X) (hφ : ∀ x, φ x ∈ H ↔ x ∈ H) :
    H ≃ₜ* H where
  toFun x := ⟨φ x, (hφ x).2 x.2⟩
  invFun y := ⟨φ.symm y.val, (hφ _).1 (by rw [φ.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x)
  right_inv y := Subtype.ext (φ.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul φ x.val y.val)
  continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem restrictEquiv_apply (φ : X ≃ₜ* X) (H : Subgroup X)
    (hφ : ∀ x, φ x ∈ H ↔ x ∈ H) (x : H) : (restrictEquiv φ H hφ x : X) = φ x := rfl

variable [IsTopologicalGroup X]

/-- Conjugation `x ↦ g x g⁻¹` as a topological group automorphism. -/
def conjEquiv (g : X) : X ≃ₜ* X where
  toMulEquiv := MulAut.conj g
  continuous_toFun := by
    show Continuous fun x => g * x * g⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := by
    show Continuous fun x => g⁻¹ * x * g
    exact (continuous_const.mul continuous_id).mul continuous_const

@[simp] theorem conjEquiv_apply (g x : X) : conjEquiv g x = g * x * g⁻¹ := rfl

end Restrict

section Points

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (J : Set (characterLattice T))

omit [IsAffineHom G.X.hom] in
/-- A group-scheme morphism commutes with the principal maps. -/
theorem map_rational {H : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (y : RationalGroupPoints F H) :
    AdelicGroupPoints.map F H G f (AdelicGroupPoints.rational F H y) =
      AdelicGroupPoints.rational F G (y ≫ f.hom.hom) :=
  (DFunLike.congr_fun (AdelicGroupPoints.rational_naturality F H f) y).symm

omit [NumberField F] in
/-- The represented radical is the standard unipotent functor. -/
theorem radical_eq : radical i ν J = standardUnipotent i ν J :=
  (Standard.isRepresentedBy_unipotentHom i ν J).2

omit [NumberField F] in
/-- On every test scheme the standard parabolic normalizes the radical. -/
theorem conj_mem_radical {S : Over (Spec (CommRingCat.of F))} {g u : S ⟶ G.X}
    (hg : g ∈ (standardParabolic i ν J).carrier S) (hu : u ∈ (radical i ν J).carrier S) :
    g * u * g⁻¹ ∈ (radical i ν J).carrier S := by
  rw [radical_eq] at hu ⊢
  rw [mem_standardUnipotent] at hu ⊢
  intro ζ hζ
  exact Dynamic.conj_mem_unipotent _ ((mem_standardParabolic i ν).1 hg ζ hζ) (hu ζ hζ)

omit [NumberField F] in
theorem radical_le_parabolic {S : Over (Spec (CommRingCat.of F))} {u : S ⟶ G.X}
    (hu : u ∈ (radical i ν J).carrier S) : u ∈ (standardParabolic i ν J).carrier S := by
  rw [radical_eq] at hu
  exact standardUnipotent_le_standardParabolic i ν J S hu

/-- The rational parabolic consists of the principal images of the rational
points of the standard parabolic functor. -/
theorem mem_parabolic_iff (x : AdelicGroupPoints F G) :
    x ∈ parabolic i ν J ↔ ∃ q : RationalGroupPoints F G,
      q ∈ (standardParabolic i ν J).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))) ∧
      AdelicGroupPoints.rational F G q = x := by
  rw [← (Standard.isRepresentedBy_parabolicHom i ν J).2]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y ≫ (Standard.parabolicHom i ν J).hom.hom, ⟨y, rfl⟩,
      (map_rational _ y).symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, map_rational _ y⟩

/-- The rational Levi consists of the principal images of the rational points of
the standard Levi functor. -/
theorem mem_levi_iff (x : AdelicGroupPoints F G) :
    x ∈ levi i ν J ↔ ∃ q : RationalGroupPoints F G,
      q ∈ (standardLevi i ν J).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))) ∧
      AdelicGroupPoints.rational F G q = x := by
  rw [← (Standard.isRepresentedBy_leviHom i ν J).2]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y ≫ (Standard.leviHom i ν J).hom.hom, ⟨y, rfl⟩,
      (map_rational _ y).symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, map_rational _ y⟩

/-- The lattice consists of the principal images of the rational points of the
radical. -/
theorem mem_lattice_iff (n : unipotent i ν J) :
    n ∈ lattice i ν J ↔ ∃ q : RationalGroupPoints F G,
      q ∈ (radical i ν J).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))) ∧
      AdelicGroupPoints.rational F G q = n.val := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.val, q.property, congrArg Subtype.val hq⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨⟨q, hq⟩, Subtype.ext h⟩

theorem levi_le_parabolic : levi i ν J ≤ parabolic i ν J := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := (mem_levi_iff i ν J x).1 hx
  exact (mem_parabolic_iff i ν J _).2
    ⟨q, standardLevi_le_standardParabolic i ν J _ hq, rfl⟩

theorem lattice_mem_parabolic (r : lattice i ν J) :
    (r.val : AdelicGroupPoints F G) ∈ parabolic i ν J := by
  obtain ⟨q, hq, h⟩ := (mem_lattice_iff i ν J r.val).1 r.property
  exact (mem_parabolic_iff i ν J _).2 ⟨q, radical_le_parabolic i ν J hq, h⟩

theorem mem_standardParabolic_of_mem_parabolic {x : AdelicGroupPoints F G}
    (hx : x ∈ parabolic i ν J) :
    x ∈ (standardParabolic i ν J).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (AdeleRing (𝓞 F) F)))) := by
  obtain ⟨q, hq, rfl⟩ := (mem_parabolic_iff i ν J x).1 hx
  exact (standardParabolic i ν J).comp_mem _ hq

omit [NumberField F] [IsAffineHom G.X.hom] in
theorem inv_hom_comp (θ : G ≅ G) {S : Over (Spec (CommRingCat.of F))} (x : S ⟶ G.X) :
    (x ≫ θ.inv.hom.hom) ≫ θ.hom.hom.hom = x := by
  rw [Category.assoc, ← Grp.comp_hom_hom, θ.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

omit [NumberField F] [IsAffineHom G.X.hom] in
/-- A subgroup functor preserved by `θ` contains a point exactly when it
contains the image of that point under `θ`. -/
theorem comp_mem_iff (θ : G ≅ G) {H : SubgroupFunctor G} (hH : H = H.comap θ.hom)
    {S : Over (Spec (CommRingCat.of F))} (x : S ⟶ G.X) :
    x ≫ θ.hom.hom.hom ∈ H.carrier S ↔ x ∈ H.carrier S := by
  have h : (x ∈ H.carrier S) = (x ∈ (H.comap θ.hom).carrier S) := by rw [← hH]
  rw [h]
  exact Iff.rfl

omit [NumberField F] in
theorem comp_mem_radical_iff (θ : G ≅ G)
    (hU : standardUnipotent i ν J = (standardUnipotent i ν J).comap θ.hom)
    {S : Over (Spec (CommRingCat.of F))} (x : S ⟶ G.X) :
    x ≫ θ.hom.hom.hom ∈ (radical i ν J).carrier S ↔ x ∈ (radical i ν J).carrier S := by
  rw [radical_eq]
  exact comp_mem_iff θ hU x

omit [IsAffineHom G.X.hom] in
theorem adelicPointsIso_rational (θ : G ≅ G) (q : RationalGroupPoints F G) :
    adelicPointsIso F θ (AdelicGroupPoints.rational F G q) =
      AdelicGroupPoints.rational F G (q ≫ θ.hom.hom.hom) :=
  map_rational θ.hom q

theorem parabolic_le_rational : parabolic i ν J ≤ rationalSubgroup F G := by
  intro x hx
  obtain ⟨q, -, rfl⟩ := (mem_parabolic_iff i ν J x).1 hx
  exact ⟨q, rfl⟩

theorem parabolic_conj_mem_unipotent {t n : AdelicGroupPoints F G}
    (ht : t ∈ parabolic i ν J) (hn : n ∈ unipotent i ν J) :
    t * n * t⁻¹ ∈ unipotent i ν J :=
  conj_mem_radical i ν J (mem_standardParabolic_of_mem_parabolic i ν J ht) hn

theorem parabolic_conj_lattice {t : AdelicGroupPoints F G} (ht : t ∈ parabolic i ν J)
    (r : lattice i ν J) : ∃ r' : lattice i ν J, r'.val.val = t * r.val.val * t⁻¹ := by
  obtain ⟨q₀, hq₀, rfl⟩ := (mem_parabolic_iff i ν J t).1 ht
  obtain ⟨u, hu, hr⟩ := (mem_lattice_iff i ν J r.val).1 r.property
  have h := conj_mem_radical i ν J hq₀ hu
  refine ⟨⟨AdelicSubgroupPoints.rational F G _ ⟨_, h⟩, ⟨_, h⟩, rfl⟩, ?_⟩
  show AdelicGroupPoints.rational F G (q₀ * u * q₀⁻¹) = _
  rw [map_mul, map_mul, map_inv, hr]

theorem adelicPointsIso_mem_parabolic (θ : G ≅ G)
    (hP : standardParabolic i ν J = (standardParabolic i ν J).comap θ.hom)
    (p : AdelicGroupPoints F G) :
    adelicPointsIso F θ p ∈ parabolic i ν J ↔ p ∈ parabolic i ν J := by
  constructor
  · intro hp
    obtain ⟨q, hq, hqp⟩ := (mem_parabolic_iff i ν J _).1 hp
    refine (mem_parabolic_iff i ν J p).2 ⟨q ≫ θ.inv.hom.hom, ?_, ?_⟩
    · exact (comp_mem_iff θ hP _).1 (by rw [inv_hom_comp]; exact hq)
    · apply (adelicPointsIso F θ).injective
      rw [adelicPointsIso_rational, inv_hom_comp, hqp]
  · intro hp
    obtain ⟨q, hq, rfl⟩ := (mem_parabolic_iff i ν J p).1 hp
    rw [adelicPointsIso_rational]
    exact (mem_parabolic_iff i ν J _).2 ⟨_, (comp_mem_iff θ hP q).2 hq, rfl⟩

omit [NumberField F] in
/-- Levi-first products of points, read through the multiplication morphism. -/
theorem mul_comp_parabolicHom {S : Over (Spec (CommRingCat.of F))}
    (x : S ⟶ (Standard.leviScheme i ν J).X) (z : S ⟶ (Standard.unipotentScheme i ν J).X) :
    (x ≫ (Standard.leviHom i ν J).hom.hom) * (z ≫ (Standard.unipotentHom i ν J).hom.hom) =
      (lift x z ≫ subgroupMultiplication (Standard.leviToParabolic i ν J)
        (Standard.unipotentToParabolic i ν J)) ≫ (Standard.parabolicHom i ν J).hom.hom := by
  rw [comp_subgroupMultiplication, MonObj.mul_comp, Category.assoc, Category.assoc,
    ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Standard.leviToParabolic_comp,
    Standard.unipotentToParabolic_comp]

/-- The rational Levi times the rational lattice is the rational parabolic. -/
theorem exists_leviLatticeEquiv [IsAffine G.X.left]
    [Mono (Standard.parabolicHom i ν J).hom.hom]
    [IsIso (subgroupMultiplication (Standard.leviToParabolic i ν J)
      (Standard.unipotentToParabolic i ν J))] :
    ∃ e : levi i ν J × lattice i ν J ≃ parabolic i ν J,
      ∀ m r, (e (m, r)).val = m.val * r.val.val := by
  let f : levi i ν J × lattice i ν J → parabolic i ν J := fun mr =>
    ⟨mr.1.val * mr.2.val.val,
      mul_mem (levi_le_parabolic i ν J mr.1.2) (lattice_mem_parabolic i ν J mr.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨_, _, ⟨x₁, rfl⟩, rfl⟩, ⟨_, ⟨⟨u₁, hu₁⟩, rfl⟩⟩⟩
        ⟨⟨_, _, ⟨x₂, rfl⟩, rfl⟩, ⟨_, ⟨⟨u₂, hu₂⟩, rfl⟩⟩⟩ h
      obtain ⟨z₁, rfl⟩ := SubgroupFunctor.mem_range.1 hu₁
      obtain ⟨z₂, rfl⟩ := SubgroupFunctor.mem_range.1 hu₂
      have h': AdelicGroupPoints.map F _ G (Standard.leviHom i ν J)
            (AdelicGroupPoints.rational F _ x₁) *
            AdelicGroupPoints.rational F G (z₁ ≫ (Standard.unipotentHom i ν J).hom.hom) =
          AdelicGroupPoints.map F _ G (Standard.leviHom i ν J)
            (AdelicGroupPoints.rational F _ x₂) *
            AdelicGroupPoints.rational F G (z₂ ≫ (Standard.unipotentHom i ν J).hom.hom) :=
        congrArg Subtype.val h
      rw [map_rational, map_rational, ← map_mul, ← map_mul] at h'
      have h'' := AdelicGroupPoints.rational_injective F G h'
      have h3 : (lift x₁ z₁ ≫ subgroupMultiplication (Standard.leviToParabolic i ν J)
            (Standard.unipotentToParabolic i ν J)) ≫ (Standard.parabolicHom i ν J).hom.hom =
          (lift x₂ z₂ ≫ subgroupMultiplication (Standard.leviToParabolic i ν J)
            (Standard.unipotentToParabolic i ν J)) ≫ (Standard.parabolicHom i ν J).hom.hom := by
        rw [← mul_comp_parabolicHom, ← mul_comp_parabolicHom]
        exact h''
      rw [cancel_mono, cancel_mono] at h3
      have hx := congrArg (· ≫ fst _ _) h3
      have hz := congrArg (· ≫ snd _ _) h3
      simp only [lift_fst, lift_snd] at hx hz
      subst hx hz
      rfl
    · intro t
      obtain ⟨q, hq, hqt⟩ := (mem_parabolic_iff i ν J t.val).1 t.2
      obtain ⟨y, rfl⟩ : ∃ y, y ≫ (Standard.parabolicHom i ν J).hom.hom = q := by
        rw [← (Standard.isRepresentedBy_parabolicHom i ν J).2] at hq
        exact hq
      obtain ⟨x, z, hxz⟩ : ∃ x z, lift x z ≫ subgroupMultiplication
          (Standard.leviToParabolic i ν J) (Standard.unipotentToParabolic i ν J) = y := by
        refine ⟨(y ≫ inv (subgroupMultiplication (Standard.leviToParabolic i ν J)
            (Standard.unipotentToParabolic i ν J))) ≫ fst _ _,
          (y ≫ inv (subgroupMultiplication (Standard.leviToParabolic i ν J)
            (Standard.unipotentToParabolic i ν J))) ≫ snd _ _, ?_⟩
        rw [lift_comp_fst_snd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      refine ⟨(⟨_, AdelicGroupPoints.rational F _ x, ⟨x, rfl⟩, rfl⟩,
        ⟨_, ⟨z ≫ (Standard.unipotentHom i ν J).hom.hom, z, rfl⟩, rfl⟩), Subtype.ext ?_⟩
      show AdelicGroupPoints.map F _ G (Standard.leviHom i ν J)
          (AdelicGroupPoints.rational F _ x) *
          AdelicGroupPoints.rational F G (z ≫ (Standard.unipotentHom i ν J).hom.hom) = t.val
      have h3 : (x ≫ (Standard.leviHom i ν J).hom.hom) *
          (z ≫ (Standard.unipotentHom i ν J).hom.hom) =
            y ≫ (Standard.parabolicHom i ν J).hom.hom := by
        rw [mul_comp_parabolicHom, hxz]
      rw [map_rational, ← map_mul, ← hqt]
      exact congrArg (AdelicGroupPoints.rational F G) h3
  exact ⟨Equiv.ofBijective f hf, fun _ _ => rfl⟩

theorem adelicPointsIso_mem_unipotent (θ : G ≅ G)
    (hU : standardUnipotent i ν J = (standardUnipotent i ν J).comap θ.hom)
    (x : AdelicGroupPoints F G) :
    adelicPointsIso F θ x ∈ unipotent i ν J ↔ x ∈ unipotent i ν J :=
  comp_mem_radical_iff i ν J θ hU x

/-- Conjugation by a rational Levi point after `θ` is an automorphism of the
adelic radical preserving its rational lattice. -/
theorem exists_unipotentAut [IsAffine G.X.left] (θ : G ≅ G)
    (hU : standardUnipotent i ν J = (standardUnipotent i ν J).comap θ.hom)
    (m : levi i ν J) :
    ∃ a : unipotent i ν J ≃ₜ* unipotent i ν J,
      (∀ n : unipotent i ν J, (a n).val = m.val * adelicPointsIso F θ n.val * m.val⁻¹) ∧
      ∀ n, n ∈ lattice i ν J ↔ a n ∈ lattice i ν J := by
  have hmP : m.val ∈ parabolic i ν J := levi_le_parabolic i ν J m.2
  obtain ⟨q₀, hq₀, hm⟩ := (mem_parabolic_iff i ν J m.val).1 hmP
  have hφ : ∀ x, ((adelicPointsIso F θ).trans (conjEquiv m.val)) x ∈ unipotent i ν J ↔
      x ∈ unipotent i ν J := by
    intro x
    show m.val * adelicPointsIso F θ x * m.val⁻¹ ∈ unipotent i ν J ↔ _
    rw [← adelicPointsIso_mem_unipotent i ν J θ hU x]
    constructor
    · intro h
      have h' := parabolic_conj_mem_unipotent i ν J (inv_mem hmP) h
      simpa [mul_assoc] using h'
    · exact parabolic_conj_mem_unipotent i ν J hmP
  refine ⟨restrictEquiv ((adelicPointsIso F θ).trans (conjEquiv m.val)) _ hφ,
    fun n => rfl, ?_⟩
  intro n
  constructor
  · intro hn
    obtain ⟨u, hu, hun⟩ := (mem_lattice_iff i ν J n).1 hn
    refine (mem_lattice_iff i ν J _).2 ⟨q₀ * (u ≫ θ.hom.hom.hom) * q₀⁻¹,
      conj_mem_radical i ν J hq₀ ((comp_mem_radical_iff i ν J θ hU u).2 hu), ?_⟩
    show _ = m.val * adelicPointsIso F θ n.val * m.val⁻¹
    rw [map_mul, map_mul, map_inv, hm, ← hun, adelicPointsIso_rational]
  · intro hn
    obtain ⟨v, hv, hvn⟩ := (mem_lattice_iff i ν J _).1 hn
    have hv' : q₀⁻¹ * v * q₀⁻¹⁻¹ ∈ (radical i ν J).carrier _ :=
      conj_mem_radical i ν J (inv_mem hq₀) hv
    rw [inv_inv] at hv'
    refine (mem_lattice_iff i ν J n).2 ⟨(q₀⁻¹ * v * q₀) ≫ θ.inv.hom.hom,
      (comp_mem_radical_iff i ν J θ hU _).1 (by rw [inv_hom_comp]; exact hv'), ?_⟩
    apply (adelicPointsIso F θ).injective
    rw [adelicPointsIso_rational, inv_hom_comp, map_mul, map_mul, map_inv, hm, hvn]
    show m.val⁻¹ * (m.val * adelicPointsIso F θ n.val * m.val⁻¹) * m.val = _
    group

end Points

section Roots

theorem orbit_perm_apply {A : Type*} {Δ : Set A} (σ : Equiv.Perm Δ) (a : Δ) :
    orbit σ (σ a) = orbit σ a :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

/-- The based action fixes every orbit-union of simple roots. -/
theorem image_roots {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm) :
    b.image (roots b.perm I) = roots b.perm I := by
  ext a
  constructor
  · rintro ⟨c, ⟨hc, hcI⟩, rfl⟩
    have h := (mem_roots b.perm I (b.perm ⟨c, hc⟩)).2 (by rw [orbit_perm_apply]; exact hcI)
    rwa [BasedAction.perm_val] at h
  · rintro ⟨ha, haI⟩
    refine ⟨(b.perm.symm ⟨a, ha⟩).val, (mem_roots b.perm I _).2 ?_, ?_⟩
    · rw [← orbit_perm_apply b.perm (b.perm.symm ⟨a, ha⟩), Equiv.apply_symm_apply]
      exact haI
    · rw [← BasedAction.perm_val b, Equiv.apply_symm_apply]

end Roots

/-- The structure hypotheses of descent and unfolding hold at every index fixed
by the based automorphism. -/
theorem kernelStructure : StructureStatement := by
  intro F _ _ G _ _ hG T i _ hi ν hν θ b hb I J U P M N Λ Z τ
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hJ : roots b.perm I ⊆ simpleRelativeRoots i ν := roots_subset b.perm I
  obtain ⟨hP, -, hU⟩ := hb _ hJ
  rw [image_roots] at hP hU
  have hS := Standard.parabolicStructure i ν hG hi hν _ hJ
  have : Mono (Standard.parabolicHom i ν (roots b.perm I)).hom.hom :=
    (Standard.isRepresentedBy_parabolicHom i ν _).1
  have := hS.2.2.2
  exact ⟨hS.2.2.1.1.smooth, hS.2.2.1.1.connectedSpace, hS.2.2.1.1.isUnipotent,
    parabolic_le_rational i ν _, lattice_mem_parabolic i ν _,
    fun t ht n hn => parabolic_conj_mem_unipotent i ν _ ht hn,
    fun t ht r => parabolic_conj_lattice i ν _ ht r,
    adelicPointsIso_mem_parabolic i ν _ θ hP,
    Endoscopy.Truncation.adelicPointsIso_mem_canonicalSubgroup_iff θ,
    exists_leviLatticeEquiv i ν _,
    fun m => exists_unipotentAut i ν _ θ hU m⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
