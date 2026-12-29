import Langlands.Stabilization.TwistedElliptic.CocenterOrder
import Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses

/-! Rational classes inside an adelic conjugacy class and characters of the dual centre. -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {G I D : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : D ⟶ G} {i : I ⟶ G}
  {x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}

local notation "K" => AlgebraicClosure F

/-- The class of the section specifying the fibre. -/
def adelicBaseClass (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) :
    AdelicallyConjugateClasses (F := F) x :=
  Quotient.mk _ ⟨x, ⟨1, by simp⟩, IsConj.refl _⟩

variable (hG : IsConnectedReductive G) (hI : IsConnectedReductive I)
  (hi : (G.pointCentralizer x).IsRepresentedBy i)

/-- The fibre is the kernel on adelically trivial Galois classes. -/
def adelicClassesEquivRelativeSha :
    AdelicallyConjugateClasses (F := F) x ≃ ShaOne.Relative i := by
  let := hG.smooth
  let := hG.isAffineHom
  let := hI.smooth
  let := hI.isAffineHom
  let := hI.connectedSpace
  let : GeometricallyConnected I.X.hom := I.geometricallyConnected_of_connected
  exact (adelicallyConjugateClassesEquivRelativeHasseKernel hi).trans
    (ShaOne.relativeHasseEquiv i).symm

include hG hi in
theorem adelicClasses_bound (horder : HasShaOrder hI) :
    Finite (AdelicallyConjugateClasses (F := F) x) ∧
    Nat.card (AdelicallyConjugateClasses (F := F) x) ≤ Nat.card (DualCentreSha hI) ∧
    (Nat.card (AdelicallyConjugateClasses (F := F) x) = Nat.card (DualCentreSha hI) ↔
      ∀ c : ShaOne I, ShaOne.map i c = ShaOne.neutral G) := by
  let e := adelicClassesEquivRelativeSha hG hI hi
  let v : ShaOne.Relative i → ShaOne I := Subtype.val
  have hv : Function.Injective v := Subtype.val_injective
  let := finite_dualCentreSha hI
  unfold HasShaOrder at horder
  have hf : Finite (ShaOne I) := by
    apply Nat.finite_of_card_ne_zero
    rw [horder]
    exact Nat.card_pos.ne'
  refine ⟨Finite.of_injective (v ∘ e) (hv.comp e.injective), ?_⟩
  rw [Nat.card_congr e, ← horder]
  refine ⟨Nat.card_le_card_of_injective v hv, ?_, ?_⟩
  · intro h c
    obtain ⟨a, rfl⟩ := (hv.bijective_of_nat_card_le h.ge).surjective c
    exact Subtype.ext a.property
  · intro h
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun c => congrArg Subtype.val (h c))

variable (hp : Subsingleton (NumberFieldHasseKernel F G))

/-- Under the Hasse principle on the ambient group, the whole centralizer
Hasse kernel contributes. -/
def adelicClassesEquivHasse :
    AdelicallyConjugateClasses (F := F) x ≃ NumberFieldHasseKernel F I := by
  let := hG.isAffineHom
  let := hI.smooth
  let := hI.isAffineHom
  let := hI.connectedSpace
  let : GeometricallyConnected I.X.hom := I.geometricallyConnected_of_connected
  exact (adelicallyConjugateClassesEquivRelativeHasseKernel hi).trans
    (Equiv.subtypeUnivEquiv (fun _ => hp.elim _ _))

omit [NumberField F] in
private theorem selfConjugator_trivial {U : Over (Spec (CommRingCat.of F))}
    (g : U ⟶ G.X) (hg : toUnit U ≫ x = g⁻¹ * (toUnit U ≫ x) * g) :
    (centralizerCocycleOfConjugator hi g hg).IsTrivial := by
  have hc : g ∈ (G.pointCentralizer x).carrier U := by
    rw [G.mem_pointCentralizer]
    exact (congrArg (g * ·) hg).trans (by group)
  rw [← hi.2] at hc
  obtain ⟨f, hf⟩ := SubgroupFunctor.mem_range.mp hc
  let := hi.1
  refine ⟨f, fun a b => ?_⟩
  apply (cancel_mono i.hom.hom).mp
  simp only [centralizerCocycleOfConjugator_apply, MonObj.mul_comp, GrpObj.inv_comp,
    Category.assoc, hf]

theorem adelicClassesEquivHasse_base :
    adelicClassesEquivHasse hG hI hi hp (adelicBaseClass x) = NumberFieldHasseKernel.trivial := by
  apply (NumberFieldHasseKernel.mk_eq_trivial_iff _ _).mpr
  exact selfConjugator_trivial hi _ _

variable {hI}

/-- A pointed labelling by characters. Its dependence on the choice of a
pointed equivalence for the centralizer is explicit in the construction. -/
def adelicClassesEquivCharacters (horder : HasShaOrder hI) :
    AdelicallyConjugateClasses (F := F) x ≃ AddChar (DualCentreSha hI) ℂ :=
  (adelicClassesEquivHasse hG hI hi hp).trans horder.pointed.choose

theorem adelicClassesEquivCharacters_base (horder : HasShaOrder hI) :
    adelicClassesEquivCharacters hG hi hp horder (adelicBaseClass x) = 1 := by
  rw [adelicClassesEquivCharacters, Equiv.trans_apply, adelicClassesEquivHasse_base]
  exact horder.pointed.choose_spec

include hG hi hp in
theorem adelicClasses_card_iff :
    Nat.card (AdelicallyConjugateClasses (F := F) x) = Nat.card (DualCentreSha hI) ↔
      HasShaOrder hI := by
  rw [Nat.card_congr (adelicClassesEquivHasse hG hI hi hp), shaOrder_iff_hasseOrder]

variable {j : T.toGrp ⟶ G} (hj : (G.pointCentralizer x).IsRepresentedBy j) (hT : IsTorus T.toGrp)

/-- For a torus centralizer use the equivalence from torus duality. -/
def adelicClassesEquivTorusCharacters :
    AdelicallyConjugateClasses (F := F) x ≃
      AddChar (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) ℂ :=
  (adelicClassesEquivHasse hG hT.isConnectedReductive_of_fieldSplitting hj hp).trans
    (torusHasseCharacters hT).choose

theorem adelicClassesEquivTorusCharacters_base :
    adelicClassesEquivTorusCharacters hG hp hj hT (adelicBaseClass x) = 1 := by
  rw [adelicClassesEquivTorusCharacters, Equiv.trans_apply, adelicClassesEquivHasse_base]
  exact (torusHasseCharacters hT).choose_spec

theorem hasse_of_cyclic (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D)
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker)) :
    Subsingleton (NumberFieldHasseKernel F G) := by
  let a := chosenChoice F G hG
  let : Module.Finite ℤ (a.atChoice K) := a.atChoice_finite _
  exact hasse_subsingleton hd hsc ((kerOneFacts (centreAction a) (centreAction_open a)).2 hc)

include hj in
theorem adelicClasses_card_torus_of_cyclic (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D)
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker)) :
    Nat.card (AdelicallyConjugateClasses (F := F) x) =
      Nat.card (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) :=
  (adelicClasses_card_iff hG hj (hasse_of_cyclic hG hd hsc hc)).mpr (shaOrder_torus hT)

end Langlands.Stabilization.TwistedElliptic
