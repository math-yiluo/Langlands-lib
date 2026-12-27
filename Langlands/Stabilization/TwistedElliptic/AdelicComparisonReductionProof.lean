import Langlands.Stabilization.TwistedElliptic.AdelicQuotientPoint

/-! # Comparison of adelic points with the Galois-fixed geometric cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

namespace AdelicPair

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  {i : I ⟶ G} {Q : Over (Spec (CommRingCat.of F))}

/-- A coset has at most one value in the quotient scheme. -/
theorem HasValue.unique {r : G.X ⟶ Q} {c : AdelicCoset i} {d d' : adelicSpec F ⟶ Q}
    (hd : HasValue r c d) (hd' : HasValue r c d') : d = d' := by
  obtain ⟨U, u, hf, hs, hl, x, hx⟩ := c.localSection
  exact AdelicCoset.cancel_left_epi u (((hd U u x).mp hx).symm.trans ((hd' U u x).mp hx))

/-- A quotient point determines all sets of representatives. -/
theorem HasValue.coset_eq {r : G.X ⟶ Q} {c c' : AdelicCoset i} {d : adelicSpec F ⟶ Q}
    (hd : HasValue r c d) (hd' : HasValue r c' d) : c = c' := by
  apply AdelicCoset.ext
  funext U u
  exact Set.ext fun x => (hd U u x).trans (hd' U u x).symm

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}
  {P : AdelicPair R} {q : P.H.X ⟶ Q} (hq : Presentation P.a q)
include hq

/-- Equality of the geometric cosets is equality in the quotient scheme. -/
theorem mk_eq_iff (x y : WidePoints P.H) :
    Quotient.mk (QuotientGroup.rightRel (wideMap P.a).range) x = Quotient.mk _ y ↔
    x ≫ q = y ≫ q := by
  rw [Quotient.eq, QuotientGroup.rightRel_apply, eq_comm (a := x ≫ q), hq.fiber]
  rfl

/-- The invariant condition on a representative means that its quotient value
is fixed by Galois. -/
theorem invariant_iff_fixed (x : WidePoints P.H) :
    P.Invariant x ↔ ∀ σ : Gal F, sigmaSpec σ ≫ x ≫ q = x ≫ q := by
  unfold Invariant
  apply forall_congr'
  intro σ
  rw [← Category.assoc, eq_comm, hq.fiber]
  rfl

/-- The class over an adelic quotient point is fixed, for every representative. -/
theorem fixed_of_value (x : WidePoints P.H) (d : adelicSpec F ⟶ Q)
    (hd : scalarExtension F ≫ d = x ≫ q) :
    ∀ y : WidePoints P.H, Quotient.mk (QuotientGroup.rightRel (wideMap P.a).range) y =
      Quotient.mk _ x → P.Invariant y := by
  intro y hy
  rw [invariant_iff_fixed hq, (mk_eq_iff hq y x).mp hy, ← hd]
  intro σ
  rw [← Category.assoc, sigmaSpec_scalar]

/-- Descent on the scheme quotient supplies the inverse on fixed geometric cosets. -/
theorem comparison_of_presentation (ht : GeomAdelicTorsorStatement.{u}) : P.Comparison := by
  classical
  have hr := P.restrict_presentation hq
  choose d hd using hr.exists_value
  choose x hx using fun c : AdelicCoset i => hq.exists_representative ht P.connected P.closedA
    (scalarExtension F ≫ d c)
  let f : AdelicCoset i → P.Fixed := fun c =>
    ⟨Quotient.mk _ (x c), fixed_of_value hq _ _ (hx c).symm⟩
  have he (c : AdelicCoset i) (y : WidePoints P.H) :
      (f c).val = Quotient.mk _ y ↔ scalarExtension F ≫ d c = y ≫ q := by
    change Quotient.mk _ (x c) = Quotient.mk _ y ↔ _
    rw [mk_eq_iff hq, hx]
  have hi : Function.Injective f := by
    intro c c' e
    have ec := (he c (x c')).mp (by rw [e])
    have : EffectiveEpi (scalarExtension F).left := scalarExtension_effectiveEpi F
    have hdd := AdelicCoset.cancel_left_epi (scalarExtension F) (ec.trans (hx c'))
    exact (hd c).coset_eq (hdd.symm ▸ hd c')
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨y, hy⟩ := Quotient.exists_rep z.val
    obtain ⟨d', hd'⟩ := exists_adelicPoint_of_fixed (y ≫ q)
      ((invariant_iff_fixed hq y).mp (z.property y hy))
    obtain ⟨c, hc⟩ := hr.exists_coset d'
    refine ⟨c, Subtype.ext (Eq.trans ?_ hy)⟩
    exact (he c y).mpr (by rw [(hd c).unique hc, hd'])
  refine ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun c y => ?_⟩
  exact (he c y).trans (P.presents_iff_value hq (hd c) y).symm

end AdelicPair

/-- The torsor hypothesis is only applied to the connected enlarged stabilizer. -/
theorem adelicComparisonReduction : AdelicComparisonReductionStatement.{u} := by
  intro ht F _ _ I G _ _ i R P
  obtain ⟨Q, q, hq⟩ := P.exists_presentation
  exact AdelicPair.comparison_of_presentation hq ht

end Langlands.Stabilization.TwistedElliptic
