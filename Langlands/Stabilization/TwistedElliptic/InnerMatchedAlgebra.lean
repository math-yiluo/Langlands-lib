import Langlands.Stabilization.TwistedElliptic.InnerOutsideDescent
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # Matching of the two representations over geometric coefficient algebras -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic GeometricTransport GaloisPointComparison

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace TraceDensity

/-- One change of basis over a coefficient algebra for two families of
matrices indexed by the same type. -/
def ConjugateOver {k : Type u} [CommRing k] {S : Type v} [CommRing S] {I : Type w}
    {n : ℕ} (j : k →+* S) (M N : I → Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ A : (Matrix (Fin n) (Fin n) S)ˣ, ∀ i,
    j.mapMatrix (N i) = A.val * j.mapMatrix (M i) * (A⁻¹).val

end TraceDensity

variable {F : Type u} [Field F] {B H : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}

local notation "K" => AlgebraicClosure F
local notation "𝒜" => CommAlgCat.of F (AlgebraicClosure F)
local notation "J" => GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "b" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace GeometricTransport

private theorem intertwine_scheme (hB : IsConnectedReductive B)
    (e : overClosure B ≅ overClosure H) (ρ : MatrixRepresentation B (Fin n))
    (τ : MatrixRepresentation H (Fin n)) (A : (Matrix (Fin n) (Fin n) K)ˣ)
    (hA : ∀ x : Geom B, A * ρ.affineMatrix 𝒜 x * A⁻¹ = τ.affineMatrix 𝒜 (geomIso e x)) :
    let E := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) 𝒜
    let m := (geomEquiv J).symm (E.symm A)
    (b).map ρ ≫ ((overClosure J).innerIso m).hom = e.hom ≫ (b).map τ := by
  intro E m
  have := hB.baseChange_toAlgebraicClosure.smooth
  have := (isConnectedReductive_generalLinear F (Fin n)).baseChange_toAlgebraicClosure.isAffineHom
  have : IsReduced (overClosure B).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ (overClosure B).X.hom
  refine ext_of_points _ _ fun x => ?_
  apply (geomEquiv J).injective
  apply E.injective
  rw [map_comp_innerIso_hom, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  have hm : E (geomEquiv J m) = A := by
    simp only [m, MulEquiv.apply_symm_apply]
  rw [hm]
  have ht : rationalPoints.map (e.hom ≫ (b).map τ) x =
      rationalPoints.map ((b).map τ) (rationalPoints.map e.hom x) := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
      Grp.comp_hom_hom, Category.assoc]
  rw [ht, show geomEquiv J (rationalPoints.map ((b).map ρ) x) = _ from
    baseChangeCoeffEquiv_map F K ρ x,
    show geomEquiv J (rationalPoints.map ((b).map τ) (rationalPoints.map e.hom x)) = _ from
      baseChangeCoeffEquiv_map F K τ _]
  have h := hA (geomEquiv B x)
  simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
  exact h

private theorem intertwine_points {C : GroupScheme (Spec (CommRingCat.of F))}
    (e : overClosure B ≅ overClosure H) (i : B ⟶ C) (j : H ⟶ C)
    (m : rationalPoints (overClosure C))
    (he : (b).map i ≫ ((overClosure C).innerIso m).hom = e.hom ≫ (b).map j)
    (S : Type u) [CommRing S] [Algebra K S] [Algebra F S] [IsScalarTower F K S] :
    ∃ c : Lie.AffinePoints C S, ∀ x : Lie.AffinePoints B S,
      c * (x ≫ i.hom.hom) * c⁻¹ = transport e S x ≫ j.hom.hom := by
  let T := Lie.affineBaseChangeEquiv F K C S
  let U := Lie.affineBaseChangeEquiv F K B S
  refine ⟨T ((overClosure C).constantPoint m _), fun x => ?_⟩
  let z := U.symm x
  have hi : T (z ≫ ((b).map i).hom.hom) = x ≫ i.hom.hom :=
    (Lie.affineBaseChangeEquiv_target F K i z).trans
      (congrArg (fun w => w ≫ i.hom.hom) (U.apply_symm_apply x))
  have hj : T ((z ≫ e.hom.hom.hom) ≫ ((b).map j).hom.hom) = transport e S x ≫ j.hom.hom :=
    Lie.affineBaseChangeEquiv_target F K j (z ≫ e.hom.hom.hom)
  have h := congrArg (fun f : overClosure B ⟶ overClosure C => T (z ≫ f.hom.hom)) he
  dsimp only at h
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    comp_innerIso_hom, map_mul, map_mul, map_inv, hi, hj] at h
  exact h

theorem intertwine_algebra (hB : IsConnectedReductive B)
    (e : overClosure B ≅ overClosure H) (ρ : MatrixRepresentation B (Fin n))
    (τ : MatrixRepresentation H (Fin n)) (A : (Matrix (Fin n) (Fin n) K)ˣ)
    (hA : ∀ x : Geom B, A * ρ.affineMatrix 𝒜 x * A⁻¹ = τ.affineMatrix 𝒜 (geomIso e x))
    (S : Type u) [CommRing S] [Algebra K S] [Algebra F S] [IsScalarTower F K S] :
    ∃ C : (Matrix (Fin n) (Fin n) S)ˣ, ∀ x : Lie.AffinePoints B S,
      C * ρ.affineMatrix (CommAlgCat.of F S) x * C⁻¹ =
        τ.affineMatrix (CommAlgCat.of F S) (transport e S x) := by
  let E := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) 𝒜
  let m := (geomEquiv J).symm (E.symm A)
  let D := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) (CommAlgCat.of F S)
  obtain ⟨c, hc⟩ := intertwine_points e ρ τ m (intertwine_scheme hB e ρ τ A hA) S
  refine ⟨D c, fun x => ?_⟩
  have h := congrArg D (hc x)
  rw [map_mul, map_mul, map_inv] at h
  exact h

theorem conjugate_over (hB : IsConnectedReductive B)
    (e : overClosure B ≅ overClosure H) (ρ : MatrixRepresentation B (Fin n))
    (τ : MatrixRepresentation H (Fin n)) (A : (Matrix (Fin n) (Fin n) K)ˣ)
    (hA : ∀ x : Geom B, A * ρ.affineMatrix 𝒜 x * A⁻¹ = τ.affineMatrix 𝒜 (geomIso e x))
    {k S : Type u} [CommRing k] [Algebra F k] [CommRing S] [Algebra K S] [Algebra F S]
    [IsScalarTower F K S] (j : k →ₐ[F] S) (z : Lie.AffinePoints H S) {I : Type v}
    (g : I → Lie.AffinePoints B k) (f : I → Lie.AffinePoints H k)
    (hf : ∀ a, Lie.affineMap H j (f a) =
      z * transport e S (Lie.affineMap B j (g a)) * z⁻¹) :
    TraceDensity.ConjugateOver j.toRingHom
      (fun a => (ρ.affineMatrix (CommAlgCat.of F k) (g a)).val)
      (fun a => (τ.affineMatrix (CommAlgCat.of F k) (f a)).val) := by
  obtain ⟨C, hC⟩ := intertwine_algebra hB e ρ τ A hA S
  let Z := τ.affineMatrix (CommAlgCat.of F S) z
  refine ⟨Z * C, fun a => ?_⟩
  have h : τ.affineMatrix (CommAlgCat.of F S) (Lie.affineMap H j (f a)) =
      Z * C * ρ.affineMatrix (CommAlgCat.of F S) (Lie.affineMap B j (g a)) * (Z * C)⁻¹ := by
    rw [hf, map_mul, map_mul, map_inv, ← hC, mul_inv_rev]
    simp only [Z, mul_assoc]
  rw [Lie.affineMap_apply, Lie.affineMap_apply, MatrixRepresentation.affineMatrix_naturality,
    MatrixRepresentation.affineMatrix_naturality] at h
  exact congrArg Units.val h

private theorem specialize_conjugate [NumberField F] (e : overClosure B ≅ overClosure H)
    (p : Place F) (z : WidePoints H) (g : AdelicGroupPoints F B) (f : AdelicGroupPoints F H)
    (hg : extend H f = z * transport e (GeomAdeles F) (extend B g) * z⁻¹) :
    let j : placeCompletion F p →ₐ[F] K ⊗[F] (placeCompletion F p) :=
      Algebra.TensorProduct.includeRight
    let w := Lie.affineMap H ((specialize p).restrictScalars F) z
    Lie.affineMap H j (AdelicGroupPoints.atPlace F H p f) =
      w * transport e _ (Lie.affineMap B j (AdelicGroupPoints.atPlace F B p g)) * w⁻¹ := by
  intro j w
  have ht := congrArg (Lie.affineMap H ((specialize p).restrictScalars F)) hg
  rw [map_mul, map_mul, map_inv, ← transport_natural e (specialize p),
    specialize_extend p f, specialize_extend p g] at ht
  exact ht

end GeometricTransport

namespace Enlargement.Inner

open TraceDensity

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D} {x : WidePoints P.H}

theorem Matched.conjugate_at_place {ρ : MatrixRepresentation Y.B (Fin n)}
    {τ : MatrixRepresentation P.H (Fin n)} (h : Y.Matched ρ τ)
    {s : Finset (Place F)} {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (he : Y.OutsideMap x s e) (p : Place F) :
    ConjugateOver (Algebra.TensorProduct.includeRight :
        placeCompletion F p →ₐ[F] K ⊗[F] (placeCompletion F p)).toRingHom
      (fun g : outside (Y.stabilizer x) s =>
        (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
          (AdelicGroupPoints.atPlace F Y.B p g.val)).val)
      (fun g =>
        (τ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
          (AdelicGroupPoints.atPlace F P.H p (e g).val)).val) := by
  obtain ⟨_, _, A, hA⟩ := h
  obtain ⟨y, hy⟩ := he
  let z := wideMap P.i y * x
  let j : placeCompletion F p →ₐ[F] K ⊗[F] (placeCompletion F p) :=
    Algebra.TensorProduct.includeRight
  exact conjugate_over (I := outside (Y.stabilizer x) s) Y.reductive Y.e ρ τ A hA j
    (Lie.affineMap P.H ((specialize p).restrictScalars F) z)
    (fun g => AdelicGroupPoints.atPlace F Y.B p g.val)
    (fun g => AdelicGroupPoints.atPlace F P.H p (e g).val)
    (fun g => specialize_conjugate Y.e p z g.val (e g).val (hy g))

end Enlargement.Inner

end Langlands.Stabilization.TwistedElliptic
