import Langlands.TraceFormula.GeometricKernel.SemisimplePartStatement
import Langlands.TraceFormula.GeometricKernel.UnipotentLift
import Langlands.TraceFormula.GeometricKernel.UnipotentRoot
import Langlands.TraceFormula.GeometricKernel.BorelPairLift
import Langlands.GroupScheme.Reductive.AdjointOuterFiniteOrder
import Langlands.GroupScheme.Reductive.TwistedStableBorelPair
import Langlands.GroupScheme.Adjoint.Isomorphism

/-! # The rational quasi-semisimple part: existence -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy.SimultaneousTransfer

section Iterate

variable {C : Type*} [Category C] {X : C}

/-- An automorphism commutes with its own iterates. -/
theorem iterate_trans_comm (α : X ≅ X) (m : ℕ) :
    (fun e : X ≅ X => e ≪≫ α)^[m] (Iso.refl X) ≪≫ α =
      α ≪≫ (fun e : X ≅ X => e ≪≫ α)^[m] (Iso.refl X) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ← Iso.trans_assoc α, ← ih]

end Iterate

section Points

variable {F : Type w} [Field F] {G A : GroupScheme (Spec (CommRingCat.of F))}

/-- On rational points, a composite acts as the composite of the actions. -/
theorem rationalPoints_map_comp {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ A)
    (g : A ⟶ H) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  change x ≫ (f ≫ g).hom.hom = (x ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- An automorphism fixing a rational point fixes it under every iterate. -/
theorem map_iterate_eq_self (α : A ≅ A) {y : rationalPoints A}
    (hy : rationalPoints.map α.hom y = y) (m : ℕ) :
    rationalPoints.map ((fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _)).hom y = y := by
  induction m with
  | zero =>
    change y ≫ (𝟙 A : A ⟶ A).hom.hom = y
    rw [Grp.id_hom_hom, Category.comp_id]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Iso.trans_hom, rationalPoints_map_comp, ih, hy]

/-- A rational point whose inner automorphism is the identity is central. -/
theorem mem_center_of_innerIso_hom_eq_id {w : rationalPoints A}
    (h : (A.innerIso w).hom = 𝟙 A) : w ∈ (center A).carrier (Over.mk (𝟙 _)) := by
  have hinn : (A.innerIso w).hom.hom.hom = 𝟙 A.X := by
    rw [h, Grp.id_hom_hom]
  intro W q z
  change (q ≫ w) * z = z * (q ≫ w)
  have hz := comp_innerIso_hom A w W z
  rw [hinn, Category.comp_id] at hz
  rw [PinnedAutomorphismGroup.comp_eq_constantPoint q w]
  calc A.constantPoint w W * z
      = (A.constantPoint w W * z * (A.constantPoint w W)⁻¹) * A.constantPoint w W := by
        group
    _ = z * A.constantPoint w W := by rw [← hz]

/-- In an adjoint group, rational points with the same inner automorphism are equal. -/
theorem eq_of_innerIso_hom_eq_of_isAdjoint (hA : IsAdjoint A) {w w' : rationalPoints A}
    (h : (A.innerIso w).hom = (A.innerIso w').hom) : w = w' := by
  have h1 : (A.innerIso (w'⁻¹ * w)).hom = 𝟙 A := by
    rw [innerIso_mul_hom, h, innerIso_inv_hom, Iso.hom_inv_id]
  have hmem := mem_center_of_innerIso_hom_eq_id h1
  rw [hA.center_eq_bot] at hmem
  have h2 : w'⁻¹ * w = 1 := hmem
  exact (inv_mul_eq_one.mp h2).symm

/-- In an adjoint group, a rational point whose inner automorphism is an iterate of an
automorphism `α` is fixed by `α`. -/
theorem map_eq_self_of_iterate_eq_innerIso (hA : IsAdjoint A) (α : A ≅ A) (m : ℕ)
    (x : rationalPoints A)
    (hx : (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) = A.innerIso x) :
    rationalPoints.map α.hom x = x := by
  apply eq_of_innerIso_hom_eq_of_isAdjoint hA
  have h1 : (A.innerIso x).hom ≫ α.hom = α.hom ≫ (A.innerIso x).hom := by
    have h := congrArg Iso.hom (iterate_trans_comm α m)
    rw [hx] at h
    exact h
  rw [innerIso_hom_comp] at h1
  exact (cancel_epi α.hom).mp h1

/-- Iterating an automorphism followed by the inner automorphism of a fixed point. -/
theorem iterate_trans_innerIso (α : A ≅ A) (w : rationalPoints A)
    (hw : rationalPoints.map α.hom w = w) (m : ℕ) :
    (fun e : A ≅ A => e ≪≫ (α ≪≫ A.innerIso w))^[m] (Iso.refl _) =
      (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) ≪≫ A.innerIso (w ^ m) := by
  induction m with
  | zero =>
    apply Iso.ext
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Iso.trans_hom, pow_zero,
      innerIso_one_hom, Category.comp_id]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hc : (A.innerIso (w ^ m)).hom ≫ α.hom = α.hom ≫ (A.innerIso (w ^ m)).hom := by
      have h := innerIso_hom_comp α.hom (w ^ m)
      have h2 : (w ^ m) ≫ α.hom.hom.hom = w ^ m := by
        change rationalPoints.map α.hom (w ^ m) = w ^ m
        rw [map_pow, hw]
      rw [h2] at h
      exact h
    apply Iso.ext
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hc, ← innerIso_mul_hom, ← pow_succ']

/-- If `α ^ m` is the inner automorphism of `x` and `α` fixes `v`, then the `m`-th iterate of
`α` followed by conjugation by `v⁻¹` is the inner automorphism of `(v ^ m)⁻¹ * x`. -/
theorem iterate_trans_innerIso_inv (α : A ≅ A) (m : ℕ) (x v : rationalPoints A)
    (hx : (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) = A.innerIso x)
    (hv : rationalPoints.map α.hom v = v) :
    (fun e : A ≅ A => e ≪≫ (α ≪≫ A.innerIso v⁻¹))^[m] (Iso.refl _) =
      A.innerIso ((v ^ m)⁻¹ * x) := by
  have hv' : rationalPoints.map α.hom v⁻¹ = v⁻¹ := by rw [map_inv, hv]
  rw [iterate_trans_innerIso α v⁻¹ hv' m, hx]
  apply Iso.ext
  rw [Iso.trans_hom, ← innerIso_mul_hom, inv_pow]

/-- Powers of unipotent rational points are unipotent. -/
theorem IsUnipotentSection.pow' {u : rationalPoints G} (hu : IsUnipotentSection u)
    (k : ℕ) : IsUnipotentSection (u ^ k) := by
  intro r ρ
  rw [map_pow, Units.val_pow_eq_pow_val]
  exact isNilpotent_pow_sub_one (hu r ρ) k

end Points

section Rational

variable {F : Type w} [Field F] [CharZero F] {G A : GroupScheme (Spec (CommRingCat.of F))}

omit [CharZero F] in
/-- Scalar extension to an algebraic closure is injective on rational points. -/
theorem rationalExtend_injective_of_isConnectedReductive (hG : IsConnectedReductive G) :
    Function.Injective (rationalExtend F (AlgebraicClosure F) G) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro x y h
  apply (rationalCoeffEquiv F G).injective
  apply GaloisPoint.extend_injective F (AlgebraicClosure F) G
  simpa only [baseChangeCoeffEquiv_rationalExtend] using
    congrArg (baseChangeCoeffEquiv F (AlgebraicClosure F) G) h

/-- Uniqueness of the rational Jordan decomposition, with the semisimple part tested over an
algebraic closure. -/
theorem jordan_unique_rational (hG : IsConnectedReductive G) {s u s' u' : rationalPoints G}
    (hs : IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) G s))
    (hu : IsUnipotentSection u) (hsu : s * u = u * s)
    (hs' : IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) G s'))
    (hu' : IsUnipotentSection u') (hsu' : s' * u' = u' * s') (h : s * u = s' * u') :
    s = s' ∧ u = u' := by
  have hGK := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG
  have : IsAffineHom (baseChanged F (AlgebraicClosure F) G).X.hom := hGK.isAffineHom
  have : Smooth (baseChanged F (AlgebraicClosure F) G).X.hom := hGK.smooth
  have hinj := rationalExtend_injective_of_isConnectedReductive hG
  obtain ⟨h1, h2⟩ := semisimple_unipotent_unique hs (isUnipotentSection_rationalExtend hG hu)
    (by rw [← map_mul, ← map_mul, hsu]) hs' (isUnipotentSection_rationalExtend hG hu')
    (by rw [← map_mul, ← map_mul, hsu']) (by rw [← map_mul, ← map_mul, h])
  exact ⟨hinj h1, hinj h2⟩

/-- An automorphism fixing a rational point fixes both parts of its Jordan decomposition. -/
theorem jordan_parts_map_eq (hG : IsConnectedReductive G) (α : G ≅ G)
    {x s u : rationalPoints G} (hx : rationalPoints.map α.hom x = x) (hsux : s * u = x)
    (hsu : s * u = u * s)
    (hs : IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) G s))
    (hu : IsUnipotentSection u) :
    rationalPoints.map α.hom s = s ∧ rationalPoints.map α.hom u = u := by
  refine jordan_unique_rational hG ?_ (hu.map_of_hom α.hom) ?_ hs hu hsu ?_
  · rw [GaloisPointComparison.rationalExtend_map]
    exact hs.map _
  · rw [← map_mul, ← map_mul, hsu]
  · rw [← map_mul, hsux, hx]

/-- **The unipotent twist in an adjoint group.** Let `α` be an automorphism of a connected
reductive adjoint group over a field of characteristic zero. There are `m > 0` and a rational
point `x` with `α ^ m = Int x`, and a unique unipotent rational point `v` commuting with `x`
for which `(v ^ m)⁻¹ * x` is geometrically semisimple. This `v` is fixed by `α`. -/
theorem exists_adjoint_unipotent (hA : IsConnectedReductive A) (hAd : IsAdjoint A)
    (α : A ≅ A) :
    ∃ (m : ℕ) (x v : rationalPoints A), 0 < m ∧
      (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) = A.innerIso x ∧
      IsUnipotentSection v ∧ rationalPoints.map α.hom v = v ∧ v * x = x * v ∧
      IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) A ((v ^ m)⁻¹ * x)) ∧
      ∀ v' : rationalPoints A, IsUnipotentSection v' → v' * x = x * v' →
        IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) A ((v' ^ m)⁻¹ * x)) →
          v' = v := by
  have : IsAffineHom A.X.hom := hA.isAffineHom
  have : Smooth A.X.hom := hA.smooth
  obtain ⟨m, hm, x, hx⟩ := hAd.exists_iterate_eq_innerIso hA α
  have hαx := map_eq_self_of_iterate_eq_innerIso hAd α m x hx
  obtain ⟨xs, v₀, hx₀, hc₀, hxs, hv₀⟩ := exists_rational_jordan hA x
  obtain ⟨hαxs, hαv₀⟩ := jordan_parts_map_eq hA α hαx hx₀ hc₀ hxs hv₀
  obtain ⟨v, ⟨hv, hvm⟩, hvuniq⟩ := existsUnique_unipotent_root hv₀ hm
  -- `α` fixes the root `v`.
  have hαv : rationalPoints.map α.hom v = v :=
    hvuniq _ ⟨hv.map_of_hom α.hom, by rw [← map_pow, hvm, hαv₀]⟩
  -- `v` commutes with the semisimple part, hence with `x`.
  have hvxs : xs * v * xs⁻¹ = v := by
    refine hvuniq _ ⟨?_, ?_⟩
    · have h := hv.map_of_hom (A.innerIso xs).hom
      rwa [rationalPoints_map_innerIso_hom] at h
    · rw [conj_pow, hvm, hc₀, mul_inv_cancel_right]
  have hvx : v * x = x * v := by
    have h1 : Commute v xs := by
      have h := congrArg (· * xs) hvxs
      simp only [inv_mul_cancel_right] at h
      exact h.symm
    have h2 : Commute v v₀ := hvm ▸ Commute.self_pow v m
    rw [← hx₀]
    exact (h1.mul_right h2).eq
  refine ⟨m, x, v, hm, hx, hv, hαv, hvx, ?_, ?_⟩
  · rw [hvm, ← hx₀, hc₀, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hxs
  · intro v' hv' hcx hss
    have hcm : v' ^ m * x = x * v' ^ m :=
      (Commute.pow_left (show Commute v' x from hcx) m).eq
    have hw1 : (v' ^ m)⁻¹ * x * v' ^ m = x := by
      rw [mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]
    have hw2 : v' ^ m * ((v' ^ m)⁻¹ * x) = x := by
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have h1 := jordan_unique_rational hA hss (hv'.pow' m) (by rw [hw1, hw2]) hxs hv₀ hc₀
      (by rw [hw1, hx₀])
    exact hvuniq v' ⟨hv', h1.2⟩

omit [CharZero F] in
/-- The base change to an algebraic closure of an iterate identity `τ ^ m = Int t`. -/
theorem baseChange_iterate_eq_innerIso (τ : A ≅ A) (m : ℕ) (t : rationalPoints A)
    (hτ : (fun e : A ≅ A => e ≪≫ τ)^[m] (Iso.refl _) = A.innerIso t) :
    (fun e => e ≪≫ (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso τ)^[m]
        (Iso.refl _) =
      ((GroupScheme.baseChange (toAlgebraicClosure F)).obj A).innerIso
        (rationalExtend F (AlgebraicClosure F) A t) := by
  rw [← mapIso_iterate_trans, hτ]
  apply Iso.ext
  rw [Functor.mapIso_hom, baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint]

/-- **A stable Borel pair downstairs.** With the data of `exists_adjoint_unipotent`, the
automorphism `α` followed by conjugation by `v⁻¹` preserves a Borel pair after base change to
an algebraic closure. -/
theorem exists_stableBorelPair_adjoint (hA : IsConnectedReductive A) (α : A ≅ A) (m : ℕ)
    (hm : 0 < m) (x v : rationalPoints A)
    (hx : (fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) = A.innerIso x)
    (hαv : rationalPoints.map α.hom v = v) (hαx : rationalPoints.map α.hom x = x)
    (hvx : v * x = x * v)
    (hss : IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) A ((v ^ m)⁻¹ * x))) :
    ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
      (T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
      (i : B ⟶ (GroupScheme.baseChange (toAlgebraicClosure F)).obj A)
      (j : T.toGrp ⟶ (GroupScheme.baseChange (toAlgebraicClosure F)).obj A),
      IsBorelPair i j ∧ ∃ (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
        i ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso
          (α ≪≫ A.innerIso v⁻¹)).hom = e.hom ≫ i ∧
        j ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso
          (α ≪≫ A.innerIso v⁻¹)).hom = d.hom ≫ j := by
  have hvt : v * ((v ^ m)⁻¹ * x) = (v ^ m)⁻¹ * x * v := by
    have h1 : Commute v ((v ^ m)⁻¹) := (Commute.self_pow v m).inv_right
    rw [← mul_assoc, h1.eq, mul_assoc, hvx, mul_assoc]
  have hτt : rationalPoints.map (α ≪≫ A.innerIso v⁻¹).hom ((v ^ m)⁻¹ * x) =
      (v ^ m)⁻¹ * x := by
    have hαt : rationalPoints.map α.hom ((v ^ m)⁻¹ * x) = (v ^ m)⁻¹ * x := by
      rw [map_mul, map_inv, map_pow, hαv, hαx]
    rw [Iso.trans_hom, rationalPoints_map_comp, rationalPoints_map_innerIso_hom, hαt, inv_inv,
      mul_assoc, ← hvt, ← mul_assoc, inv_mul_cancel, one_mul]
  have hAK := connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) A hA
  refine twistedStableBorelPair.{w} (AlgebraicClosure F) _ hAK
    ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso (α ≪≫ A.innerIso v⁻¹)) m hm
    (rationalExtend F (AlgebraicClosure F) A ((v ^ m)⁻¹ * x))
    (baseChange_iterate_eq_innerIso _ m _ (iterate_trans_innerIso_inv α m x v hx hαv)) hss ?_
  change rationalPoints.map ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map
    (α ≪≫ A.innerIso v⁻¹).hom) (rationalExtend F (AlgebraicClosure F) A ((v ^ m)⁻¹ * x)) = _
  rw [← GaloisPointComparison.rationalExtend_map, hτt]

omit [CharZero F] in
/-- A rational point whose twisted conjugation lies over an automorphism of a central quotient
preserving a Borel pair after base change is twisted semisimple. -/
theorem twistedSemisimple_of_comp_eq (hG : IsConnectedReductive G)
    (hA : IsConnectedReductive A) (π : G ⟶ A) [Flat π.hom.hom.left]
    [Surjective π.hom.hom.left] [LocallyOfFinitePresentation π.hom.hom.left]
    (hπ : IsCentral (kernelι π)) (θ : G ≅ G) (s : rationalPoints G) (τ : A ≅ A)
    (hcomm : (adjointAt θ s).hom ≫ π = π ≫ τ.hom)
    (hτ : ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
      (T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
      (i : B ⟶ (GroupScheme.baseChange (toAlgebraicClosure F)).obj A)
      (j : T.toGrp ⟶ (GroupScheme.baseChange (toAlgebraicClosure F)).obj A),
      IsBorelPair i j ∧ ∃ (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
        i ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso τ).hom = e.hom ≫ i ∧
        j ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso τ).hom = d.hom ≫ j) :
    TwistedSemisimple θ s := by
  let b := toAlgebraicClosure F
  let K := GroupScheme.baseChange b
  have hq : IsCentral (kernelι (K.map π)) := by
    have hc := (hπ.baseChange b).comp (kernelBaseChangeIso b π).inv
    simpa only [kernelBaseChangeIso_inv_ι] using hc
  let : Flat (K.map π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Flat) b π.hom.hom inferInstance
  let : Surjective (K.map π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) b π.hom.hom inferInstance
  let : LocallyOfFinitePresentation (K.map π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFinitePresentation) b π.hom.hom
      inferInstance
  obtain ⟨B, T, i, j, hij, e, d, he, hd⟩ := hτ
  exact exists_stableBorelPair_lift
    (connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG)
    (connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) A hA) (K.map π) hq
    (K.mapIso (adjointAt θ s)) (K.mapIso τ)
    (by simp only [Functor.mapIso_hom, ← K.map_comp, hcomm]) i j hij e d he hd

omit [CharZero F] in
/-- Twisted conjugation by `u⁻¹ * d` lies over the induced automorphism of the adjoint quotient
followed by conjugation by the image of `u⁻¹`. -/
theorem adjointAt_inv_mul_comp {π : G ⟶ A} (hπ : IsAdjointQuotient π) (θ : G ≅ G)
    (d u : rationalPoints G) :
    (adjointAt θ (u⁻¹ * d)).hom ≫ π =
      π ≫ (hπ.mapIso hπ (adjointAt θ d) ≪≫ A.innerIso (rationalPoints.map π u)⁻¹).hom := by
  calc (adjointAt θ (u⁻¹ * d)).hom ≫ π
      = (adjointAt θ d).hom ≫ ((G.innerIso u⁻¹).hom ≫ π) := by
        rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom]
        simp only [Category.assoc]
    _ = (adjointAt θ d).hom ≫ π ≫ (A.innerIso (rationalPoints.map π u)⁻¹).hom := by
        rw [innerIso_hom_comp π u⁻¹, ← map_inv]
        try rfl
    _ = π ≫ (hπ.mapIso hπ (adjointAt θ d) ≪≫ A.innerIso (rationalPoints.map π u)⁻¹).hom := by
        rw [Iso.trans_hom, ← Category.assoc π, hπ.comp_mapIso_hom hπ, Category.assoc]

end Rational

end Langlands.TraceFormula.GeometricKernel
