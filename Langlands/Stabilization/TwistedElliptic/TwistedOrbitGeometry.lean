import Langlands.Stabilization.TwistedElliptic.TwistedOrbitLifting
import Langlands.GroupScheme.Lie.GroupAlgebraCoordinates
import Langlands.GroupScheme.StabilizerImageDichotomy

/-! # Integral lifting for a closed twisted conjugacy class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.OrbitInertia
open GroupScheme GroupScheme.Lie
universe u

variable {K : Type u} [Field K] {U : Type u} [Field U] [IsAlgClosed U] [Algebra K U]
  (V : ValuationSubring U) [Algebra K V]

/-- A denominator in the source coordinates of a morphism to its image. -/
private theorem denominator {B : Type u} [CommRing B] [Algebra K B] [IsDomain B]
    [Algebra.FiniteType K B] (T : B →ₐ[K] B) :
    ∃ a, T a ≠ 0 ∧ ∀ (p : B →ₐ[K] V) (g : B →ₐ[K] U),
      (∀ x, g (T x) = (p x : U)) → IsUnit (p a) → ∃ b : B →ₐ[K] V, ∀ x, b (T x) = p x := by
  let R := T.range
  have : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType K R B
  obtain ⟨d, hd, hl⟩ := liftOnOpen R B
  obtain ⟨a, ha⟩ := T.rangeRestrict_surjective d
  have ea : T a = d.val := congrArg Subtype.val ha
  refine ⟨a, fun h => hd (Subtype.ext (ea.symm.trans h)), ?_⟩
  intro p g hp hu
  have hmem (r : R) : g r ∈ V := by
    obtain ⟨x, hx⟩ := r.property
    change T x = r.val at hx
    rw [← hx, hp]
    exact (p x).property
  let f := (g.toRingHom.comp R.val.toRingHom).codRestrict V hmem
  have hf (x : B) : f (T.rangeRestrict x) = p x := Subtype.ext (hp x)
  obtain ⟨b, hb⟩ := hl V f (by rw [← ha, hf]; exact hu)
  have eb (x : B) : b (T x) = p x := (hb (T.rangeRestrict x)).trans (hf x)
  exact ⟨{ b with commutes' := fun k => by rw [← p.commutes k, ← eb, T.commutes]; rfl }, eb⟩

variable {G : GroupScheme (Spec (CommRingCat.of K))} (θ : G ≅ G)
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

def act (p g : AffinePoints G A) : AffinePoints G A :=
  g⁻¹ * p * (g ≫ θ.hom.hom.hom)

theorem act_mul (p g h : AffinePoints G A) : act θ p (g * h) = act θ (act θ p g) h := by
  simp only [act, mul_inv_rev, MonObj.mul_comp, mul_assoc]

theorem map_act (f : A →ₐ[K] B) (p g : AffinePoints G A) :
    affineMap G f (act θ p g) = act θ (affineMap G f p) (affineMap G f g) := by
  simp only [act, map_mul, map_inv, affineMap_apply, Category.assoc]

def orb (q : AffinePoints G K) (g : AffinePoints G A) : AffinePoints G A :=
  act θ (affineMap G (Algebra.ofId K A) q) g

theorem map_orb (f : A →ₐ[K] B) (q : AffinePoints G K) (g : AffinePoints G A) :
    affineMap G f (orb θ q g) = orb θ q (affineMap G f g) := by
  have h : f.comp (Algebra.ofId K A) = Algebra.ofId K B := AlgHom.ext f.commutes
  rw [orb, map_act, ← affineMap_comp, h, orb]

variable [IsAffineHom G.X.hom]

private def universal (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom] :
    AffinePoints G (coordinateAlgebra G) :=
  (pointCoordinates G).symm (AlgHom.id K _)

private theorem universal_eval (p : AffinePoints G A) :
    affineMap G (pointCoordinates G p) (universal G) = p := by
  apply (pointCoordinates G).injective
  rw [pointCoordinates_naturality, universal, Equiv.apply_symm_apply]
  rfl

private def pull (q : AffinePoints G K) : coordinateAlgebra G →ₐ[K] coordinateAlgebra G :=
  pointCoordinates G (orb θ q (universal G))

private theorem pull_eval (q : AffinePoints G K) (g : AffinePoints G A)
    (x : coordinateAlgebra G) :
    pointCoordinates G g (pull θ q x) = pointCoordinates G (orb θ q g) x := by
  change (AlgHom.comp (pointCoordinates G g) (pointCoordinates G (orb θ q (universal G)))) x = _
  rw [← pointCoordinates_naturality, map_orb, universal_eval]

/-- One set of coordinates detects the closed locus over every field extension. -/
theorem equations (Z : Set G.X.left) (hZ : IsClosed Z) :
    ∃ s : Set (coordinateAlgebra G), ∀ {E : Type u} [Field E] [Algebra K E]
      (p : AffinePoints G E), p.left (IsLocalRing.closedPoint E) ∈ Z ↔
        ∀ a ∈ s, pointCoordinates G p a = 0 := by
  let W : Set (PrimeSpectrum (coordinateAlgebra G)) := (coordinateIso G).hom.left ⁻¹' Z
  have hW : IsClosed W := hZ.preimage (coordinateIso G).hom.left.continuous
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus W).mp hW
  refine ⟨s, ?_⟩
  intro E _ _ p
  obtain ⟨f, rfl⟩ := (pointCoordinates G).symm.surjective p
  rw [Equiv.apply_symm_apply]
  change PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint E) ∈ W ↔ _
  rw [hs, PrimeSpectrum.mem_zeroLocus]
  change (∀ ⦃a⦄, a ∈ s → f a ∈ IsLocalRing.maximalIdeal E) ↔ _
  simp only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- Closedness on points of the ground field. -/
def ClosedClass (q : AffinePoints G K) : Prop :=
  ∃ Z : Set G.X.left, IsClosed Z ∧ ∀ y : AffinePoints G K,
    y.left (IsLocalRing.closedPoint K) ∈ Z ↔ ∃ g : AffinePoints G K, y = orb θ q g

variable [IsAlgClosed K] [LocallyOfFiniteType G.X.hom] [IsDomain (coordinateAlgebra G)]

private theorem detect {x : coordinateAlgebra G}
    (h : ∀ p : AffinePoints G K, pointCoordinates G p x = 0) : x = 0 := by
  have : Algebra.FiniteType K (coordinateAlgebra G) := coordinateAlgebraFiniteType G
  apply IsNilpotent.eq_zero
  apply StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := K)
  intro f
  simpa only [Equiv.apply_symm_apply] using h ((pointCoordinates G).symm f)

omit [IsAlgClosed K] [LocallyOfFiniteType G.X.hom] [IsDomain (coordinateAlgebra G)] in
section
private def translate (z : AffinePoints G K) (p : AffinePoints G A) :=
  act θ p (affineMap G (Algebra.ofId K A) z)

omit [IsAffineHom G.X.hom] in
private theorem map_translate (z : AffinePoints G K) (p : AffinePoints G A) (f : A →ₐ[K] B) :
    affineMap G f (translate θ z p) = translate θ z (affineMap G f p) := by
  have h : f.comp (Algebra.ofId K A) = Algebra.ofId K B := AlgHom.ext f.commutes
  rw [translate, map_act, ← affineMap_comp, h, translate]

private theorem translate_eval (z : AffinePoints G K) (p : AffinePoints G A)
    (x : coordinateAlgebra G) : pointCoordinates G p
      (pointCoordinates G (translate θ z (universal G)) x) =
      pointCoordinates G (translate θ z p) x := by
  change (AlgHom.comp (pointCoordinates G p) (pointCoordinates G (translate θ z (universal G)))) x = _
  rw [← pointCoordinates_naturality, map_translate, universal_eval]

end

variable [IsScalarTower K V U]

omit [IsAlgClosed U] in
private theorem specialize (q : AffinePoints G K) (hc : ClosedClass θ q)
    (p : AffinePoints G V) (g : AffinePoints G U)
    (hp : affineMap G (IsScalarTower.toAlgHom K V U) p = orb θ q g) :
    ∃ v : AffinePoints G K, ∀ x, pointCoordinates G p x ∈ IsLocalRing.maximalIdeal V →
      pointCoordinates G (orb θ q v) x = 0 := by
  have : Algebra.FiniteType K (coordinateAlgebra G) := coordinateAlgebraFiniteType G
  let P := Ideal.comap (pointCoordinates G p).toRingHom (IsLocalRing.maximalIdeal V)
  obtain ⟨m, hm, hP⟩ := Ideal.exists_le_maximal P (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨φ, hφ⟩ := StabilizerImageDichotomy.exists_algHom_of_isMaximal (k := K) m
  let y := (pointCoordinates G).symm φ
  have hy (x) (hx : pointCoordinates G p x ∈ IsLocalRing.maximalIdeal V) :
      pointCoordinates G y x = 0 := by
    rw [show pointCoordinates G y = φ from Equiv.apply_symm_apply _ _]
    exact (hφ x).mpr (hP hx)
  obtain ⟨Z, hZ, hz⟩ := hc
  obtain ⟨s, hs⟩ := equations (G := G) Z hZ
  have h : y.left (IsLocalRing.closedPoint K) ∈ Z := by
    apply (hs y).mpr
    intro a ha
    have ht : pull θ q a = 0 := by
      apply detect (G := G)
      intro w
      rw [pull_eval]
      exact (hs _).mp ((hz _).mpr ⟨w, rfl⟩) a ha
    apply hy
    have he : (pointCoordinates G p a : U) = 0 := by
      change (AlgHom.comp (IsScalarTower.toAlgHom K V U) (pointCoordinates G p)) a = 0
      rw [← pointCoordinates_naturality G (IsScalarTower.toAlgHom K V U) p, hp, ← pull_eval, ht, map_zero]
    rw [show pointCoordinates G p a = 0 from Subtype.ext he]
    exact Ideal.zero_mem _
  obtain ⟨v, hv⟩ := (hz y).mp h
  exact ⟨v, hv ▸ hy⟩

/-- A point of the class over the fraction field extending to a valuation ring
is obtained by twisted conjugation by a point of the group over that ring. -/
theorem liftOrbit (q : AffinePoints G K) (hc : ClosedClass θ q)
    (p : AffinePoints G V) (g : AffinePoints G U)
    (hp : affineMap G (IsScalarTower.toAlgHom K V U) p = orb θ q g) :
    ∃ b : AffinePoints G V, orb θ q b = p := by
  have : Algebra.FiniteType K (coordinateAlgebra G) := coordinateAlgebraFiniteType G
  obtain ⟨a, ha, hl⟩ := denominator V (pull θ q)
  obtain ⟨v, hv⟩ := specialize V θ q hc p g hp
  obtain ⟨w, hw⟩ : ∃ w : AffinePoints G K, pointCoordinates G w (pull θ q a) ≠ 0 :=
    not_forall.mp (fun h => ha (detect (G := G) h))
  let z := v⁻¹ * w
  have hu : IsUnit (pointCoordinates G (translate θ z p) a) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← translate_eval]
    intro hm
    apply hw
    have hx := hv _ hm
    rw [translate_eval, translate, show Algebra.ofId K K = AlgHom.id K K from rfl,
      affineMap_id, orb, ← act_mul, show v * z = w from mul_inv_cancel_left v w] at hx
    rw [pull_eval]
    exact hx
  let g' := g * affineMap G (Algebra.ofId K U) z
  have he (x) : pointCoordinates G g' (pull θ q x) =
      (pointCoordinates G (translate θ z p) x : U) := by
    change _ = (AlgHom.comp (IsScalarTower.toAlgHom K V U)
      (pointCoordinates G (translate θ z p))) x
    rw [pull_eval, ← pointCoordinates_naturality G (IsScalarTower.toAlgHom K V U) (translate θ z p),
      map_translate, hp, translate,
      orb, orb, ← act_mul]
  obtain ⟨b, hb⟩ := hl _ _ he hu
  let b' := (pointCoordinates G).symm b
  have hb' : orb θ q b' = translate θ z p := by
    apply (pointCoordinates G).injective
    apply AlgHom.ext
    intro x
    rw [← pull_eval, show pointCoordinates G b' = b from Equiv.apply_symm_apply _ _]
    exact hb x
  refine ⟨b' * (affineMap G (Algebra.ofId K V) z)⁻¹, ?_⟩
  rw [orb, act_mul]
  change act θ (orb θ q b') _ = _
  rw [hb', translate, ← act_mul, mul_inv_cancel]
  simp only [act, inv_one, one_mul, MonObj.one_comp, mul_one]

end Langlands.Stabilization.TwistedElliptic.OrbitInertia
