import Langlands.Stabilization.TwistedElliptic.ShaTorsor

/-! # Relative localization kernels for homomorphisms of groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.ShaOne

open GroupScheme Endoscopy Adelic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The distinguished class in the localization kernel. -/
def neutral (G : GroupScheme (Spec (CommRingCat.of F))) : ShaOne G :=
  ⟨GaloisH1.neutral G, ⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩,
    1, rfl, fun σ => by simp⟩

/-- The induced map on locally constant classes killed by the diagonal. -/
def map (f : G ⟶ H) (c : ShaOne G) : ShaOne H := by
  refine ⟨GaloisH1.map f c.val, ?_⟩
  obtain ⟨z,x,hz,hx⟩ := c.property
  let m := G.affinePointsTarget f (CommAlgCat.of F (GeomAdeles F))
  refine ⟨GaloisH1.push f z, m x, congrArg (GaloisH1.map f) hz, fun σ => ?_⟩
  have hd : diagonal H (GaloisH1.onPoints f (z.val.val σ)) =
      m (diagonal G (z.val.val σ)) :=
    (Category.assoc _ (z.val.val σ) f.hom.hom).symm
  have ha : m (action G σ x) = action H σ (m x) :=
    Category.assoc _ x f.hom.hom
  exact hd.trans (by rw [hx, map_mul, map_inv, ha])

/-- Locally trivial classes lying over the trivial class in the target. -/
abbrev Relative (f : G ⟶ H) :=
  {c : ShaOne G // GaloisH1.map f c.val = GaloisH1.neutral H}

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

theorem toHasse_neutral :
    toHasse (neutral G) = NumberFieldHasseKernel.trivial := by
  apply (numberFieldHasseKernelGalois F G).1
  rw [galoisClass_toHasse]
  change Quotient.mk (TwistedConjugacy.cohomologySetoid (Gal F) (Geom G))
      (⟨fun _ => 1, fun _ _ => by simp⟩ : TwistedConjugacy.Cocycle (Gal F) (Geom G)) =
    Quotient.mk _ (TwistedConjugacy.schemeValues (Cocycle.coboundary 1))
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  simp [TwistedConjugacy.schemeValues, GaloisCocycle.value, Cocycle.coboundary,
    MonObj.comp_one]

variable [IsAffineHom H.X.hom] [Smooth H.X.hom]

theorem toHasse_map (f : G ⟶ H) (c : ShaOne G) :
    toHasse (map f c) = NumberFieldHasseKernel.map f (toHasse c) := by
  apply (numberFieldHasseKernelGalois F H).1
  rw [galoisClass_toHasse]
  have hc := galoisClass_toHasse c
  change GaloisH1.forget (GaloisH1.map f c.val) = _
  generalize toHasse c = a at hc ⊢
  obtain ⟨⟨ξ,hξ⟩⟩ := a
  generalize c.val = k at hc ⊢
  induction k using Quotient.inductionOn with
  | _ z =>
    change Quotient.mk (TwistedConjugacy.cohomologySetoid (Gal F) (Geom G))
      (TwistedConjugacy.schemeValues ξ) = Quotient.mk _ z.val at hc
    obtain ⟨g,hg⟩ := Quotient.exact hc
    symm
    apply Quotient.sound
    refine ⟨GaloisH1.onPoints f g, fun σ => ?_⟩
    change GaloisH1.onPoints f (z.val.val σ) = (GaloisH1.onPoints f g)⁻¹ *
      GaloisH1.onPoints f ((TwistedConjugacy.schemeValues ξ).val σ) * σ • GaloisH1.onPoints f g
    rw [hg σ, map_mul, map_mul, map_inv, GaloisH1.onPoints_smul]

theorem map_eq_trivial_iff (f : G ⟶ H) (c : ShaOne G) :
    NumberFieldHasseKernel.map f (toHasse c) = NumberFieldHasseKernel.trivial ↔
      GaloisH1.map f c.val = GaloisH1.neutral H := by
  rw [← toHasse_map, ← toHasse_neutral, toHasse.injective.eq_iff]
  exact Subtype.ext_iff

variable [ConnectedSpace G.X.left]

/-- Comparison with the relative Hasse kernel used for rational multiplicities.
Only the source group is required to be connected. -/
def relativeHasseEquiv (f : G ⟶ H) :
    Relative f ≃ NumberFieldHasseKernel.Relative (F := F) f :=
  Equiv.subtypeEquiv hasseEquiv (fun c => (map_eq_trivial_iff f c).symm)

theorem card_relative (f : G ⟶ H) :
    Nat.card (Relative f) = Nat.card (NumberFieldHasseKernel.Relative (F := F) f) :=
  Nat.card_congr (relativeHasseEquiv f)

end Langlands.Stabilization.TwistedElliptic.ShaOne
