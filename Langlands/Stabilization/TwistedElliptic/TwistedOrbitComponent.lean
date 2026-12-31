import Langlands.Stabilization.TwistedElliptic.TwistedOrbitGeometry
import Langlands.Stabilization.TwistedElliptic.TwistedOrbitValuation
import Langlands.GroupScheme.IdentityComponent
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Inertia and the identity component over an algebraically closed constant field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.OrbitInertia
open GroupScheme GroupScheme.Lie
universe u

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

abbrev pts (F : SubgroupFunctor G) (A : Type u) [CommRing A] [Algebra K A] :
    Subgroup (AffinePoints G A) :=
  F.carrier ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K A)))

theorem map_mem {F : SubgroupFunctor G} {x : AffinePoints G A}
    (hx : x ∈ pts F A) (f : A →ₐ[K] B) : affineMap G f x ∈ pts F B :=
  F.comp_mem _ hx

variable [Smooth H.X.hom] [IsAffineHom H.X.hom] (i : H ⟶ G)

abbrev fullPts (i : H ⟶ G) (A : Type u) [CommRing A] [Algebra K A] :=
  pts (SubgroupFunctor.range i) A

abbrev neutralPts (i : H ⟶ G) (A : Type u) [CommRing A] [Algebra K A] :=
  pts (SubgroupFunctor.range (identityComponentι H ≫ i)) A

theorem neutral_le : neutralPts i A ≤ fullPts i A := by
  intro x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι H).hom.hom, Category.assoc _ _ _⟩

variable [IsAffineHom G.X.hom] [IsClosedImmersion i.hom.hom.left]

/-- Equations on the ambient group for the union of all the nonidentity components. -/
theorem awayEquations :
    ∃ s : Set (coordinateAlgebra G), ∀ {E : Type u} [Field E] [Algebra K E]
      (x : AffinePoints G E), x ∈ fullPts i E →
        (x ∉ neutralPts i E ↔ ∀ a ∈ s, pointCoordinates G x a = 0) := by
  let Z := i.hom.hom.left '' (IdentityComponent.identitySet H)ᶜ
  have hZ : IsClosed Z := i.hom.hom.left.isClosedMap _
    (IdentityComponent.isClopen_identitySet H).isOpen.isClosed_compl
  obtain ⟨s, hs⟩ := equations (G := G) Z hZ
  refine ⟨s, ?_⟩
  intro E _ _ x hx
  rw [← hs]
  constructor
  · intro hn
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine ⟨y.left (IsLocalRing.closedPoint E), ?_, rfl⟩
    intro hy
    apply hn
    have h : Set.range y.left ⊆ Set.range (identityComponentι H).hom.hom.left := by
      rw [IdentityComponent.range_identityComponentι]
      rintro _ ⟨v, rfl⟩
      rw [show v = IsLocalRing.closedPoint E from @Subsingleton.elim (Spec (CommRingCat.of E)) _ _ _]
      exact hy
    refine SubgroupFunctor.mem_range.mpr
      ⟨FiniteEtaleImage.liftOver (identityComponentι H).hom.hom y h, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, FiniteEtaleImage.liftOver_fac]
  · rintro ⟨z, hz, he⟩ hn
    obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hn
    have he' : z = (identityComponentι H).hom.hom.left (w.left (IsLocalRing.closedPoint E)) :=
      i.hom.hom.left.injective he
    apply hz
    rw [he']
    change _ ∈ connectedComponent (IdentityComponent.identityPoint H)
    rw [← IdentityComponent.range_identityComponentι]
    exact ⟨_, rfl⟩

variable {U : Type u} [Field U] [Algebra K U]

/-- A right translate of the identity component by a constant point contains `d`. -/
theorem adjust [IsAlgClosed K] (d : AffinePoints G U) (hd : d ∈ fullPts i U) :
    ∃ z : AffinePoints G K, d * (affineMap G (Algebra.ofId K U) z)⁻¹ ∈ neutralPts i U := by
  obtain ⟨s, hs⟩ := awayEquations i
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hd
  let X : AffinePoints H U := x
  let f := pointCoordinates H X
  have : Algebra.FiniteType K (coordinateAlgebra H) := coordinateAlgebraFiniteType H
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (RingHom.ker f.toRingHom)
    (RingHom.ker_isPrime f.toRingHom).ne_top
  obtain ⟨φ, hφ⟩ := StabilizerImageDichotomy.exists_algHom_of_isMaximal (k := K) m
  let y := (pointCoordinates H).symm φ
  let z : AffinePoints G K := y ≫ i.hom.hom
  let u := (pointCoordinates H).symm (AlgHom.id K (coordinateAlgebra H))
  let P : AffinePoints G (coordinateAlgebra H) :=
    (u ≫ i.hom.hom) * (affineMap G (Algebra.ofId K (coordinateAlgebra H)) z)⁻¹
  have hP {R : Type u} [CommRing R] [Algebra K R] (g : coordinateAlgebra H →ₐ[K] R) :
      affineMap G g P = ((pointCoordinates H).symm g ≫ i.hom.hom) *
        (affineMap G (Algebra.ofId K R) z)⁻¹ := by
    have hu : affineMap H g u = (pointCoordinates H).symm g := by
      apply (pointCoordinates H).injective
      dsimp only [u]
      rw [pointCoordinates_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have hg : g.comp (Algebra.ofId K (coordinateAlgebra H)) = Algebra.ofId K R := AlgHom.ext g.commutes
    dsimp only [P]
    rw [map_mul, map_inv, ← affineMap_comp, hg, ← hu, affineMap_apply, affineMap_apply H,
      Category.assoc]
  have hp : affineMap G φ P = 1 := by
    rw [hP, show Algebra.ofId K K = AlgHom.id K K from rfl, affineMap_id]
    exact mul_inv_cancel z
  have hpf : affineMap G f P = (x ≫ i.hom.hom) * (affineMap G (Algebra.ofId K U) z)⁻¹ := by
    rw [hP, show (pointCoordinates H).symm f = X from Equiv.symm_apply_apply _ _]
  refine ⟨z, ?_⟩
  rw [← hpf]
  by_contra hn
  have hf : affineMap G f P ∈ fullPts i U := by
    rw [hpf]
    exact (fullPts i U).mul_mem (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
      ((fullPts i U).inv_mem (map_mem (F := SubgroupFunctor.range i)
        (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩) _))
  apply (hs (1 : AffinePoints G K) (Subgroup.one_mem _)).mpr _ (Subgroup.one_mem _)
  intro a ha
  rw [← hp, pointCoordinates_naturality, AlgHom.comp_apply]
  apply (hφ _).mpr
  apply hle
  have hx := (hs _ hf).mp hn a ha
  rw [pointCoordinates_naturality, AlgHom.comp_apply] at hx
  exact hx

variable (V : ValuationSubring U) [Algebra K V] [IsScalarTower K V U]

/-- The inertial difference of an integral conjugator reduces to the identity. -/
theorem integralNeutral (t : U →ₐ[K] U) (ht : Inertial V t.toRingHom)
    (b : AffinePoints G V) (c : AffinePoints G U)
    (he : c = affineMap G (IsScalarTower.toAlgHom K V U) b *
      (affineMap G t (affineMap G (IsScalarTower.toAlgHom K V U) b))⁻¹)
    (hc : c ∈ fullPts i U) : c ∈ neutralPts i U := by
  let j := IsScalarTower.toAlgHom K V U
  have hm (x : V) : t x ∈ V := by
    obtain ⟨y, hy, _⟩ := ht x
    have h : (y : U) + x = t x := by rw [hy]; exact sub_add_cancel _ _
    rw [← h]
    exact V.add_mem _ _ y.property x.property
  let tV : V →ₐ[K] V :=
    { (t.toRingHom.comp V.subtype).codRestrict V hm with
      commutes' := fun k => Subtype.ext (show t (j (algebraMap K V k)) = j (algebraMap K V k) by
        rw [j.commutes, t.commutes]) }
  let m := IsLocalRing.maximalIdeal V
  let κ := V ⧸ m
  let : Field κ := Ideal.Quotient.field m
  let ρ := Ideal.Quotient.mkₐ K m
  have hr : ρ.comp tV = ρ := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, hy, hy'⟩ := ht x
    rw [AlgHom.comp_apply, ← sub_eq_zero, ← map_sub,
      show tV x - x = y from Subtype.ext hy.symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy'
  let a := b * (affineMap G tV b)⁻¹
  have ha : affineMap G ρ a = 1 := by
    dsimp only [a]
    rw [map_mul, map_inv, ← affineMap_comp, hr, mul_inv_cancel]
  have he' : c = affineMap G j a := by
    rw [he]
    dsimp only [a]
    rw [map_mul, map_inv, ← affineMap_comp, ← affineMap_comp]
    rfl
  obtain ⟨s, hs⟩ := awayEquations i
  by_contra hn
  apply (hs (1 : AffinePoints G κ) (Subgroup.one_mem _)).mpr _ (Subgroup.one_mem _)
  intro x hx
  have h := (hs _ hc).mp hn x hx
  rw [he', pointCoordinates_naturality, AlgHom.comp_apply] at h
  rw [← ha, pointCoordinates_naturality, AlgHom.comp_apply,
    show pointCoordinates G a x = 0 from Subtype.ext h, map_zero]

/-- Under a closed orbit hypothesis, inertia acts trivially on the component
of a conjugator over a valuation ring containing the ground field. -/
theorem inertiaNeutral [IsAlgClosed K] [IsAlgClosed U]
    [LocallyOfFiniteType G.X.hom] [IsDomain (coordinateAlgebra G)]
    (θ : G ≅ G) (q : AffinePoints G K) (hcl : ClosedClass θ q)
    (hi : ∀ d : AffinePoints G U, orb θ q d = affineMap G (Algebra.ofId K U) q → d ∈ fullPts i U)
    (t : U →ₐ[K] U) (ht : Inertial V t.toRingHom)
    (p : AffinePoints G V) (g : AffinePoints G U)
    (hp : affineMap G (IsScalarTower.toAlgHom K V U) p = orb θ q g)
    (hc : g * (affineMap G t g)⁻¹ ∈ fullPts i U) :
    g * (affineMap G t g)⁻¹ ∈ neutralPts i U := by
  obtain ⟨b, hb⟩ := liftOrbit V θ q hcl p g hp
  let j := IsScalarTower.toAlgHom K V U
  let d := g * (affineMap G j b)⁻¹
  have hd : d ∈ fullPts i U := by
    apply hi
    have he : orb θ q g = orb θ q (affineMap G j b) := by rw [← map_orb, hb]; exact hp.symm
    dsimp only [d]
    rw [orb, act_mul]
    change act θ (orb θ q g) _ = _
    rw [he, orb, ← act_mul, mul_inv_cancel]
    simp only [act, inv_one, one_mul, MonObj.one_comp, mul_one]
  obtain ⟨z, hz⟩ := adjust i d hd
  let b' := affineMap G (Algebra.ofId K V) z * b
  let e := d * (affineMap G (Algebra.ofId K U) z)⁻¹
  have eg : g = e * affineMap G j b' := by
    have hj : j.comp (Algebra.ofId K V) = Algebra.ofId K U := AlgHom.ext j.commutes
    dsimp only [e, d, b']
    rw [map_mul, ← affineMap_comp, hj]
    group
  have he : e ∈ neutralPts i U := hz
  have ht' : affineMap G t e ∈ neutralPts i U := map_mem he t
  let c := g * (affineMap G t g)⁻¹
  have hc' : e⁻¹ * c * affineMap G t e ∈ neutralPts i U := by
    apply integralNeutral i V t ht b'
    · dsimp only [c]
      rw [eg, map_mul (affineMap G t)]
      group
      rfl
    · exact (fullPts i U).mul_mem ((fullPts i U).mul_mem
        ((fullPts i U).inv_mem (neutral_le i he)) hc) (neutral_le i ht')
  have h := (neutralPts i U).mul_mem ((neutralPts i U).mul_mem he hc')
    ((neutralPts i U).inv_mem ht')
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at h

end Langlands.Stabilization.TwistedElliptic.OrbitInertia
