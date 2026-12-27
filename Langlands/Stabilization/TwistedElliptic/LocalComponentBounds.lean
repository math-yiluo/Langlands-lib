import Langlands.Stabilization.TwistedElliptic.QuasiTamagawa
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.FiniteEtaleImage

/-! # Local component orders: positivity and the bound by fixed components -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Components

open GroupScheme IdentityComponent

universe u

variable {F : Type u} [Field F] (I : GroupScheme (Spec (CommRingCat.of F)))
  [Smooth I.X.hom] [IsAffineHom I.X.hom]

/-- The points of the identity component, as a subgroup of the points with coefficients
in `A`. -/
abbrev identityPoints (A : Type u) [CommRing A] [Algebra F A] :
    Subgroup (I.affinePoints (CommAlgCat.of F A)) :=
  ((identityComponent I).affinePointsTarget (identityComponentι I) (CommAlgCat.of F A)).range

/-- A point lies in the identity component exactly when its image does. -/
theorem mem_identityPoints_iff {A : Type u} [CommRing A] [Algebra F A]
    (x : I.affinePoints (CommAlgCat.of F A)) :
    x ∈ identityPoints I A ↔
      Set.range x.left ⊆ Set.range (identityComponentι I).hom.hom.left := by
  constructor
  · rintro ⟨y, rfl⟩
    rintro _ ⟨p, rfl⟩
    exact ⟨y.left p, by simp [affinePointsTarget_apply]⟩
  · intro h
    exact ⟨FiniteEtaleImage.liftOver (identityComponentι I).hom.hom x h,
      FiniteEtaleImage.liftOver_fac _ _ _⟩

/-- Coefficient extension preserves identity-component points. -/
theorem affineMap_mem_identityPoints {A B : Type u} [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] (f : A →ₐ[F] B) {x : I.affinePoints (CommAlgCat.of F A)}
    (hx : x ∈ identityPoints I A) : Lie.affineMap I f x ∈ identityPoints I B := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨Lie.affineMap (identityComponent I) f y, by
    simp [affinePointsTarget_apply, Lie.affineMap_apply]⟩

omit [Smooth I.X.hom] [IsAffineHom I.X.hom] in
/-- Between fields, coefficient extension does not change the image of a point. -/
theorem range_affineMap_left {A B : Type u} [Field A] [Algebra F A] [Field B] [Algebra F B]
    (f : A →ₐ[F] B) (x : I.affinePoints (CommAlgCat.of F A)) :
    Set.range (Lie.affineMap I f x).left = Set.range x.left := by
  rw [Lie.affineMap_apply, Over.comp_left]
  apply subset_antisymm
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ p).symm⟩
  · rintro _ ⟨p, rfl⟩
    have hB : Nonempty ↥((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F B))).left :=
      (inferInstance : Nonempty (Spec (CommRingCat.of B)))
    have hA : Subsingleton ↥((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F A))).left :=
      (inferInstance : Subsingleton (Spec (CommRingCat.of A)))
    obtain ⟨q⟩ := hB
    refine ⟨q, ?_⟩
    rw [Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _

/-- Between fields, a point lies in the identity component exactly when its extension does. -/
theorem affineMap_mem_identityPoints_iff {A B : Type u} [Field A] [Algebra F A]
    [Field B] [Algebra F B] (f : A →ₐ[F] B) (x : I.affinePoints (CommAlgCat.of F A)) :
    Lie.affineMap I f x ∈ identityPoints I B ↔ x ∈ identityPoints I A := by
  rw [mem_identityPoints_iff, mem_identityPoints_iff, range_affineMap_left]

/-- Over a field, the identity-component points have finite index. -/
theorem identityPoints_finiteIndex (L : Type u) [Field L] [Algebra F L] :
    (identityPoints I L).FiniteIndex := by
  let e := GaloisPointComparison.baseChangeCoeffEquiv F L I
  have hle : rationalIdentitySubgroup (GaloisPointComparison.baseChanged F L I) ≤
      (identityPoints I L).comap e.toMonoidHom := by
    intro z hz
    obtain ⟨w, rfl⟩ := (mem_rationalIdentitySubgroup _ z).1 hz
    change e _ ∈ identityPoints I L
    refine ⟨GaloisPointComparison.baseChangeCoeffEquiv F L (identityComponent I)
      (w ≫ (baseChangeIso I (algebraMap F L)).inv.hom.hom), ?_⟩
    rw [← GaloisPointComparison.baseChangeCoeffEquiv_map]
    congr 1
    rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, baseChangeIso_inv_comp]
  have : Finite (_ ⧸ rationalIdentitySubgroup (GaloisPointComparison.baseChanged F L I)) :=
    finite_rationalComponentQuotient _
  have : (rationalIdentitySubgroup (GaloisPointComparison.baseChanged F L I)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have : ((identityPoints I L).comap e.toMonoidHom).FiniteIndex :=
    Subgroup.finiteIndex_of_le hle
  have h := Subgroup.index_comap_of_surjective (H := identityPoints I L)
    (f := e.toMonoidHom) e.surjective
  exact ⟨h ▸ Subgroup.FiniteIndex.index_ne_zero⟩

/-- Over a field, there are finitely many components reached by points. -/
instance finite_image (L : Type u) [Field L] [Algebra F L] : Finite (Image I L) := by
  have := identityPoints_finiteIndex I L
  exact Finite.of_equiv _
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (identityPoints I L)).symm

instance finite_fixed (K : Type u) [Field K] [Algebra F K] : Finite (Fixed I K) :=
  Subtype.finite

/-- Extension of coefficients from `K` to its algebraic closure. -/
abbrev closureExtension (K : Type u) [Field K] [Algebra F K] :
    I.affinePoints (CommAlgCat.of F K) →*
      I.affinePoints (CommAlgCat.of F (AlgebraicClosure K)) :=
  Lie.affineMap I (IsScalarTower.toAlgHom F K (AlgebraicClosure K))

/-- The class of a point over `K`, viewed over the algebraic closure. -/
def toClosure (K : Type u) [Field K] [Algebra F K] :
    Image I K → Image I (AlgebraicClosure K) :=
  Quotient.lift
    (fun x => (Quotient.mk _ (closureExtension I K x) : Image I (AlgebraicClosure K)))
    (fun a b h => Quotient.sound (by
      have h' : b * a⁻¹ ∈ identityPoints I K := QuotientGroup.rightRel_apply.1 h
      apply QuotientGroup.rightRel_apply.2
      rw [← map_inv, ← map_mul]
      exact affineMap_mem_identityPoints I _ h'))

theorem toClosure_mk (K : Type u) [Field K] [Algebra F K]
    (x : I.affinePoints (CommAlgCat.of F K)) :
    toClosure I K (Quotient.mk _ x) = Quotient.mk _ (closureExtension I K x) :=
  rfl

theorem toClosure_injective (K : Type u) [Field K] [Algebra F K] :
    Function.Injective (toClosure I K) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      rw [toClosure_mk, toClosure_mk] at h
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.2
      have h' := QuotientGroup.rightRel_apply.1 (Quotient.exact h)
      rw [← map_inv, ← map_mul] at h'
      exact (affineMap_mem_identityPoints_iff I _ _).1 h'

/-- Classes coming from `K` are fixed by the absolute Galois group of `K`. -/
theorem toClosure_mem_fixed (K : Type u) [Field K] [Algebra F K] (c : Image I K) :
    ∀ (x : Lie.AffinePoints I (AlgebraicClosure K)), Quotient.mk _ x = toClosure I K c →
      ∀ σ : Gal K, Quotient.mk _ (Lie.affineMap I (σ.restrictScalars F).toAlgHom x) =
        toClosure I K c := by
  induction c using Quotient.inductionOn with
  | h y =>
    intro x hx σ
    rw [toClosure_mk] at hx ⊢
    have hσ : (σ.restrictScalars F).toAlgHom.comp
        (IsScalarTower.toAlgHom F K (AlgebraicClosure K)) =
        IsScalarTower.toAlgHom F K (AlgebraicClosure K) := by
      ext a
      exact σ.commutes a
    have hfix : Lie.affineMap I (σ.restrictScalars F).toAlgHom (closureExtension I K y) =
        closureExtension I K y := by
      rw [closureExtension, ← Lie.affineMap_comp, hσ]
    have h' := QuotientGroup.rightRel_apply.1 (Quotient.exact hx)
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.2
    rw [← hfix, ← map_inv, ← map_mul]
    exact affineMap_mem_identityPoints I _ h'

/-- The injection of the classes over `K` into the Galois-fixed classes. -/
def toFixed (K : Type u) [Field K] [Algebra F K] : Image I K → Fixed I K :=
  fun c => ⟨toClosure I K c, toClosure_mem_fixed I K c⟩

theorem toFixed_injective (K : Type u) [Field K] [Algebra F K] :
    Function.Injective (toFixed I K) :=
  fun _ _ h => toClosure_injective I K (congrArg Subtype.val h)

theorem orders_bounds (K : Type u) [Field K] [Algebra F K] :
    0 < (orders I K).1 ∧ (orders I K).1 ≤ (orders I K).2 := by
  have : Nonempty (Image I K) := ⟨Quotient.mk _ 1⟩
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _ (toFixed_injective I K)⟩

theorem localOrders_bounds [NumberField F] :
    ∀ v, 0 < (localOrders I v).1 ∧ (localOrders I v).1 ≤ (localOrders I v).2 := by
  rintro (w | v)
  · exact orders_bounds I _
  · exact orders_bounds I _

end Langlands.Stabilization.TwistedElliptic.Components
