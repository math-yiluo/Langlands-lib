import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosedProof
import Langlands.Stabilization.TwistedElliptic.InnerAction

/-! # Restriction of a geometric adelic isomorphism to adelic subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TensorProduct
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

namespace GeometricTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Coordinates

variable {F K T A X : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing T] [Algebra F T] [CommRing A] [Algebra F A]
  [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace X]

/-- Extract a continuous coefficient from a family of tensors taking its values
in the image of the right factor. -/
theorem continuous_of_tmul (ev : X → T →ₐ[F] A) (hev : ∀ m, Continuous fun g => ev g m)
    (t : K ⊗[F] T) (f : X → A)
    (h : ∀ g, Algebra.TensorProduct.map (AlgHom.id K K) (ev g) t = (1 : K) ⊗ₜ[F] f g) :
    Continuous f := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  have hn : b.repr (1 : K) ≠ 0 := (map_ne_zero_iff _ b.repr.injective).mpr one_ne_zero
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
  let a := b.repr (1 : K) i
  have ha : a ≠ 0 := hi
  let v := TensorProduct.equivFinsuppOfBasisLeft b t i
  have key (g : X) : ev g v = a • f g := by
    have he (w : K ⊗[F] T) : TensorProduct.equivFinsuppOfBasisLeft b
        (Algebra.TensorProduct.map (AlgHom.id K K) (ev g) w) i =
        ev g (TensorProduct.equivFinsuppOfBasisLeft b w i) := by
      induction w using TensorProduct.inductionOn with
      | tmul k m => simp [map_smul]
      | add w w' hw hw' => simp only [map_add, Finsupp.add_apply, hw, hw']
    rw [← show ev g (TensorProduct.equivFinsuppOfBasisLeft b t i) = ev g v from rfl, ← he, h]
    simp [a]
  have hf : f = fun g => algebraMap F A a⁻¹ * ev g v := by
    funext g
    rw [key, ← Algebra.smul_def, inv_smul_smul₀ ha]
  rw [hf]
  exact continuous_const.mul (hev _)

end Coordinates

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

theorem extend_inj (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    Function.Injective (extend G) := by
  intro x y h
  apply G.affinePointEvaluation_injective (CommAlgCat.of F 𝔸[F])
  funext a
  apply Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective
  have he := congrArg (fun z => G.affinePointEvaluation (CommAlgCat.of F (GeomAdeles F)) z a) h
  let j : 𝔸[F] →ₐ[F] GeomAdeles F := Algebra.TensorProduct.includeRight
  change G.affinePointEvaluation _ (G.affinePointMap (CommAlgCat.ofHom j) x) a =
    G.affinePointEvaluation _ (G.affinePointMap (CommAlgCat.ofHom j) y) a at he
  rw [affinePointEvaluation_map, affinePointEvaluation_map] at he
  exact he

/-- Transport over an algebra of geometric coefficients, with the isomorphism
and its inverse acting on the same algebra. -/
def transport (e : overClosure B ≅ overClosure H) (S : Type u)
    [CommRing S] [Algebra K S] [Algebra F S] [IsScalarTower F K S] :
    Lie.AffinePoints B S ≃* Lie.AffinePoints H S :=
  let p := Lie.affineBaseChangeEquiv F K B S
  let q := Lie.affineBaseChangeEquiv F K H S
  let r : Lie.AffinePoints (overClosure B) S ≃* Lie.AffinePoints (overClosure H) S :=
    { (overClosure B).affinePointsTarget e.hom (CommAlgCat.of K S) with
      invFun := (overClosure H).affinePointsTarget e.inv (CommAlgCat.of K S)
      left_inv := by
        intro x
        change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
        rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id]
        exact Category.comp_id _
      right_inv := by
        intro x
        change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
        rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id]
        exact Category.comp_id _ }
  p.symm.trans (r.trans q)

omit [NumberField F] in
theorem transport_symm (e : overClosure B ≅ overClosure H) (S : Type u)
    [CommRing S] [Algebra K S] [Algebra F S] [IsScalarTower F K S] :
    (transport e S).symm = transport e.symm S := by ext x; rfl

omit [NumberField F] in
theorem transport_natural (e : overClosure B ≅ overClosure H) {S S' : Type u}
    [CommRing S] [Algebra K S] [Algebra F S] [IsScalarTower F K S]
    [CommRing S'] [Algebra K S'] [Algebra F S'] [IsScalarTower F K S']
    (φ : S →ₐ[K] S') (x : Lie.AffinePoints B S) :
    transport e S' (Lie.affineMap B (φ.restrictScalars F) x) =
      Lie.affineMap H (φ.restrictScalars F) (transport e S x) := by
  obtain ⟨y, rfl⟩ := (Lie.affineBaseChangeEquiv F K B S).surjective x
  simp only [transport, MulEquiv.trans_apply]
  rw [← Lie.affineBaseChangeEquiv_naturality, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, ← Lie.affineBaseChangeEquiv_naturality]
  congr 1

/-- Transport followed by an arbitrary geometric adelic conjugation. -/
def conjugate (e : overClosure B ≅ overClosure H) (x : WidePoints H) :
    WidePoints B ≃* WidePoints H :=
  (transport e (GeomAdeles F)).trans (MulAut.conj x)

theorem conjugate_symm (e : overClosure B ≅ overClosure H) (x : WidePoints H) :
    (conjugate e x).symm = conjugate e.symm (transport e.symm (GeomAdeles F) x⁻¹) := by
  apply MulEquiv.ext
  intro y
  change (transport e (GeomAdeles F)).symm (x⁻¹ * y * x) = _
  rw [transport_symm, map_mul, map_mul]
  simp only [conjugate, MulEquiv.trans_apply, map_inv]
  rfl

/-- The conjugated transport is continuous on an adelic subgroup as soon as
its values there are adelic. -/
theorem continuous_restriction [IsAffine B.X.left] (e : overClosure B ≅ overClosure H)
    (x : WidePoints H) (S : Subgroup (AdelicGroupPoints F B))
    (f : S → AdelicGroupPoints F H)
    (hf : ∀ g, extend H (f g) = conjugate e x (extend B g.val)) : Continuous f := by
  let X := AdelicGroupPoints F B
  let T := C(X, 𝔸[F])
  let c : 𝔸[F] →ₐ[F] T :=
    { toFun := fun a => ContinuousMap.const X a
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let ev : S → T →ₐ[F] 𝔸[F] := fun g => ContinuousMap.evalAlgHom F _ g.val
  let σ : S → (K ⊗[F] T →ₐ[K] GeomAdeles F) := fun g =>
    Algebra.TensorProduct.map (AlgHom.id K K) (ev g)
  let x' := Lie.affineMap H (Algebra.TensorProduct.map (AlgHom.id F K) c) x
  let Z : Lie.AffinePoints H (K ⊗[F] T) := x' *
    transport e (K ⊗[F] T) (Lie.affineMap B Algebra.TensorProduct.includeRight
      (universalPoint B)) * x'⁻¹
  have hZ (g : S) : Lie.affineMap H ((σ g).restrictScalars F) Z = extend H (f g) := by
    have hx : Lie.affineMap H ((σ g).restrictScalars F) x' = x := by
      have h : ((σ g).restrictScalars F).comp (Algebra.TensorProduct.map (AlgHom.id F K) c) =
          AlgHom.id F _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        rfl
      simp only [x', ← Lie.affineMap_comp, h]
      exact Lie.affineMap_id H x
    have h : ((σ g).restrictScalars F).comp Algebra.TensorProduct.includeRight =
        Algebra.TensorProduct.includeRight.comp (ContinuousMap.evalAlgHom F _ g.val) := by
      ext t
      rfl
    unfold Z
    rw [hf, map_mul, map_mul, map_inv, hx, ← transport_natural, ← Lie.affineMap_comp, h,
      Lie.affineMap_comp, universalPoint_specialize]
    rfl
  apply (H.continuous_affinePoints_iff (CommAlgCat.of F 𝔸[F]) f).mpr
  intro a
  refine continuous_of_tmul ev (fun m => m.continuous.comp continuous_subtype_val)
    (H.affinePointEvaluation (CommAlgCat.of F (K ⊗[F] T)) Z a) _ (fun g => ?_)
  have h := congrArg (fun w => H.affinePointEvaluation (CommAlgCat.of F (GeomAdeles F)) w a)
    (hZ g)
  let j : 𝔸[F] →ₐ[F] GeomAdeles F := Algebra.TensorProduct.includeRight
  change H.affinePointEvaluation _
      (H.affinePointMap (CommAlgCat.ofHom ((σ g).restrictScalars F)) Z) a =
    H.affinePointEvaluation _ (H.affinePointMap (CommAlgCat.ofHom j) (f g)) a at h
  rw [affinePointEvaluation_map, affinePointEvaluation_map] at h
  exact h

/-- Equality of extended subgroups gives a homeomorphism of the original
subgroups, with its action prescribed by conjugated transport. -/
theorem exists_homeomorph [IsAffine B.X.left] [IsAffine H.X.left]
    (e : overClosure B ≅ overClosure H) (x : WidePoints H)
    (S : Subgroup (AdelicGroupPoints F B)) (T : Subgroup (AdelicGroupPoints F H))
    (h : conjugate e x '' (extend B '' (S : Set _)) = extend H '' (T : Set _)) :
    ∃ f : S ≃ₜ T, ∀ g : S, extend H (f g).val = conjugate e x (extend B g.val) := by
  have hf (g : S) : ∃ t : T, extend H t.val = conjugate e x (extend B g.val) := by
    have hm : conjugate e x (extend B g.val) ∈ extend H '' (T : Set _) := by
      rw [← h]
      exact ⟨_, ⟨_, g.property, rfl⟩, rfl⟩
    obtain ⟨t, ht, he⟩ := hm
    exact ⟨⟨t, ht⟩, he⟩
  choose f hf using hf
  have hi (t : T) : ∃ g : S, extend B g.val = (conjugate e x).symm (extend H t.val) := by
    have hm : extend H t.val ∈ conjugate e x '' (extend B '' (S : Set _)) := by
      rw [h]
      exact ⟨_, t.property, rfl⟩
    obtain ⟨_, ⟨g, hg, rfl⟩, he⟩ := hm
    exact ⟨⟨g, hg⟩, (MulEquiv.eq_symm_apply _).mpr he⟩
  choose j hj using hi
  have hleft (g : S) : j (f g) = g := by
    apply Subtype.ext
    apply extend_inj B
    rw [hj, hf, MulEquiv.symm_apply_apply]
  have hright (t : T) : f (j t) = t := by
    apply Subtype.ext
    apply extend_inj H
    rw [hf, hj, MulEquiv.apply_symm_apply]
  refine ⟨⟨⟨f, j, hleft, hright⟩, ?_, ?_⟩, hf⟩
  · exact (continuous_restriction e x S (fun g => (f g).val) hf).subtype_mk _
  · simp only [conjugate_symm] at hj
    exact (continuous_restriction e.symm _ T (fun t => (j t).val) hj).subtype_mk _

end GeometricTransport

open TraceDensity GeometricTransport

namespace Enlargement.Inner

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

/-- A set-theoretic criterion for the stronger uniform outside comparison. -/
theorem exists_outsideMap_iff (Y : P.Inner D) (x : WidePoints P.H) (s : Finset (Place F)) :
    (∃ e, Y.GlobalOutsideMap x s e) ↔
      ∃ y : WidePoints P.I, conjugate Y.e (wideMap P.i y * x) ''
        (extend Y.B '' (outside (Y.stabilizer x) s : Set _)) =
          extend P.H '' (outside (adelicImage P.i) s : Set _) := by
  constructor
  · rintro ⟨e, y, he⟩
    refine ⟨y, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, (e ⟨g, hg⟩).property, he ⟨g, hg⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨g, hg⟩ := e.surjective ⟨t, ht⟩
      refine ⟨_, ⟨_, g.property, rfl⟩, ?_⟩
      exact (he g).symm.trans (congrArg (fun z => extend P.H z.val) hg)
  · rintro ⟨y, hy⟩
    have := Y.reductive.isAffineHom
    have := P.reductive.isAffineHom
    have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
    have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
    obtain ⟨e, he⟩ := exists_homeomorph Y.e (wideMap P.i y * x) _ _ hy
    exact ⟨e, y, he⟩

end Enlargement.Inner

end Langlands.Stabilization.TwistedElliptic
