module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-
# Problem Description

(Stacks Project, Tag `072W` / Lemma 21.7.4, "Cohomology on Sites".)

Let `f : (C, O_C) -> (D, O_D)` be a morphism of ringed sites corresponding to a
continuous functor `u : D -> C`.  For a sheaf of `O_C`-modules `F` and an integer
`i >= 0`, the `i`-th higher direct image `R^i f_* F` is canonically isomorphic, *as a
sheaf of `O_D`-modules*, to the sheaf associated to the presheaf

    V |-> H^i(u(V), F)      (V an object of D),

where `H^i(U, F)` denotes the `i`-th cohomology of `F` over the object `U` of `C`
(the `i`-th right derived functor of the sections functor `F |-> Gamma(U, F) = F(U)`).
-/

/-
## Background and conventions (from Tag `072W`)

* `C`, `D` are sites, i.e. categories equipped with a Grothendieck topology
  (`CategoryTheory.GrothendieckTopology`).
* A continuous functor `u : D -> C` is modelled by `u.IsContinuous J_D J_C`.
  For module sheaves, `SheafOfModules.pushforward phi` produces the pushforward functor
  `SheafOfModules O_C ==> SheafOfModules O_D`; this is the functor `f_* = u^s`
  (Definition 1).  The key special property of a continuous `u` (Definition 1) is the
  pointwise formula `(f_* G)(V) = G(u(V))`, encoded by the equality of functors
    `f_* <gg> forget = forget <gg> (presheaf pushforward)`
  (`pushforward_forget_eq` below), which says that the underlying presheaf of the
  pushforward sheaf is the presheaf-level pushforward `V |-> G(u(V))`.  This is exactly
  the remark of Definition 1 that, since `u` is continuous, the presheaf
  `V |-> G(u(V))` is already a sheaf, i.e. `u^s G = u^p G` (Sites, Tag `00WW`).
* A *morphism of sites* `f : C -> D` (Tag `00X1`) is a continuous functor `u : D -> C`
  whose induced inverse-image functor `f^{-1} = u_s` (the `sheafPullback`, left adjoint
  to `f_*`) is *exact*, i.e. preserves finite limits.  We encode this exactness via
  `PreservesFiniteLimits (u.sheafPullback ..)` together with the right-adjointness of the
  continuous pushforward (so that `f_* = u^s` has a left adjoint `f^{-1} = u_s`).
  (The proof of Tag `072W` itself uses only the continuity of `u`.)
* The morphism of ringed sites supplies a morphism of ring sheaves
  `phi : O_D ==> f_* O_C` on `D`; its underlying morphism of presheaves of rings is
  `phi.hom : O_D.obj ==> u.op <gg> O_C.obj`.
* `R^i f_* = (f_*).rightDerived i` is the `i`-th right derived functor of `f_*`; this
  requires the source category `Mod(O_C)` to be abelian with enough injectives
  (`EnoughInjectives (SheafOfModules O_C)`).

### Cohomology over an object (Tag `071G`, Definition 2)
For an object `U` of `C`, the sections functor `Gamma(U, -) : Mod(O_C) ==> Mod(O_C(U))`
is `SheafOfModules.evaluation O_C (op U)`.  Its `i`-th right derived functor, evaluated at
a sheaf `F`, is the `i`-th cohomology group `H^i(U, F)` (with its natural
`O_C(U)`-module structure).  This is `cohomologyOverObject` below.

### Cohomology presheaf as a presheaf of `O_D`-modules (Definition 4)
The composite functor `SheafOfModules.forget O_C <gg> PresheafOfModules.pushforward phi.hom`
(`cohFunctor`) sends a sheaf of `O_C`-modules `G` to the presheaf of `O_D`-modules
`V |-> G(u(V))`, the `O_D(V)`-module structure on `G(u(V))` being restriction of scalars
along `phi`.  Its `i`-th right derived functor, evaluated at `F`, is the cohomology
presheaf `V |-> H^i(u(V), F)` of Definition 4, as a presheaf of `O_D`-modules
(`cohPresheafModule`).  Its value at `V`, as an `O_D(V)`-module, is the restriction of
scalars (along the ring map induced by `phi`) of `H^i(u(V), F)`; this objectwise module
identification is recorded in `cohPresheafModule_evaluation_iso`, and the restriction maps
along a morphism `V' -> V` are the maps `H^i(u(V), F) -> H^i(u(V'), F)` induced by `u`,
i.e. the functoriality of `cohFunctor.rightDerived i`.

### "The sheaf associated to the presheaf"
This is the sheafification functor `a` on presheaves of `O_D`-modules, realised here by
`PresheafOfModules.sheafification (id O_D.obj)` (`moduleSheafification`).

### On the formal shape of "canonical isomorphism"
The conclusion of Tag `072W` is a *canonical isomorphism of sheaves of `O_D`-modules*
`R^i f_* F  ==  a(V |-> H^i(u(V), F))`.  An isomorphism `A == B` lives in `Type`; we state
the theorem `higherDirectImage_iso_sheafify_cohomologyPresheaf` as the *existence* of such
an isomorphism between the two precisely-described sheaves of `O_D`-modules -- namely
`R^i f_* F` (`(SheafOfModules.pushforward phi).rightDerived i`, Definition 3) and
`a (cohPresheafModule i F)` (the sheafification of the cohomology presheaf, Definition 4).
The content of Tag `072W` (the existence and canonicity of the comparison) is the proof
obligation, left open below.  Both objects appearing in the statement are constructed by
genuine, complete terms with no unproven content.
-/

open CategoryTheory Limits

universe v₁ u₁ v₂ u₂ uRing uMod

-- the site `D`
variable {Dsite : Type u₁} [Category.{v₁} Dsite]
-- the site `C`
variable {Csite : Type u₂} [Category.{v₂} Csite]
variable {J𝒟 : GrothendieckTopology Dsite} {J𝒞 : GrothendieckTopology Csite}
-- the continuous functor `u : D -> C`
variable (u : Dsite ⥤ Csite) [u.IsContinuous J𝒟 J𝒞]
-- the structure sheaves of rings
variable (O𝒞 : Sheaf J𝒞 RingCat.{uRing}) (O𝒟 : Sheaf J𝒟 RingCat.{uRing})
-- the morphism of ring sheaves `O_D ==> f_* O_C` underlying the morphism of ringed sites
variable (φ : O𝒟 ⟶ (u.sheafPushforwardContinuous RingCat.{uRing} J𝒟 J𝒞).obj O𝒞)
-- sheafification hypotheses making `Mod(O_C)` and `Mod(O_D)` abelian and presheaf
-- sheafification available; the universe of the sections of the modules is independent of the
-- universes of the sites
variable [HasSheafify J𝒞 AddCommGrpCat.{uMod}] [J𝒞.WEqualsLocallyBijective AddCommGrpCat.{uMod}]
variable [HasSheafify J𝒟 AddCommGrpCat.{uMod}] [J𝒟.WEqualsLocallyBijective AddCommGrpCat.{uMod}]
-- enough injectives in `Mod(O_C)` (so cohomology and `R^i f_*` are defined)
variable [EnoughInjectives (SheafOfModules.{uMod} O𝒞)]
-- additivity of `f_* = pushforward` (so its right derived functors exist)
variable [(SheafOfModules.pushforward.{uMod} φ).Additive]

-- Main Definition(s)

/-- The functor `Mod(O_C) ==> PMod(O_D)` underlying the cohomology presheaf (Definition 4):
it forgets the sheaf condition on a sheaf of `O_C`-modules and pushes the resulting
presheaf of modules forward along `phi`.  On objects it sends `G` to the presheaf
`V |-> G(u(V))` of `O_D`-modules, the `O_D(V)`-module structure being restriction of
scalars along `phi : O_D(V) -> O_C(u(V))`.  By `pushforward_forget_eq` this functor equals
`f_* <gg> forget`. -/
noncomputable def cohFunctor : SheafOfModules.{uMod} O𝒞 ⥤ PresheafOfModules.{uMod} O𝒟.obj :=
  SheafOfModules.forget O𝒞 ⋙ PresheafOfModules.pushforward φ.hom

-- additivity of `cohFunctor` (so its right derived functors exist)
variable [(cohFunctor u O𝒞 O𝒟 φ).Additive]

/-- Sheafification of presheaves of `O_D`-modules (the functor `a` of Definition 4),
landing in sheaves of `O_D`-modules. -/
noncomputable def moduleSheafification : PresheafOfModules O𝒟.obj ⥤ SheafOfModules O𝒟 :=
  PresheafOfModules.sheafification (𝟙 O𝒟.obj)

-- Supporting sub-lemmas (decomposition of Tag `072W`)

/-- **Sheafification is additive (proof-complete).**
Built from `PreservesZeroMorphisms` (via preserving the terminal object, clean) and
`PreservesBinaryBiproducts` (via preserving binary coproducts, which sheafification does as a
left adjoint — clean, from `leftAdjoint_preservesColimits`). Needed to discharge the
`((π ⋙ forget) ⋙ a).Additive` instance argument of
`rightDerived_comp_iso_of_preservesHomology` in the main theorem without grabbing the
unproved ambient `(a).Additive`. -/
theorem sheafification_additive :
    (PresheafOfModules.sheafification (𝟙 O𝒟.obj)).Additive := by
  have hzero : (PresheafOfModules.sheafification (𝟙 O𝒟.obj)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have hbp : PreservesBinaryBiproducts (PresheafOfModules.sheafification (𝟙 O𝒟.obj)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- **Functor isomorphism `f_* ≅ (f_* ⋙ forget) ⋙ a`.**
The pushforward `π = SheafOfModules.pushforward φ` is naturally isomorphic to
`(π ⋙ SheafOfModules.forget O𝒟) ⋙ a`, where `a = sheafification (𝟙 O𝒟.obj)`.  This is the
functor-level form of Sub-lemma 2 (`a (forget G) ≅ G`): whiskering `π` by the counit
isomorphism `(forget ⋙ restrictScalars 𝟙) ⋙ a ≅ 𝟭` of `sheafificationAdjunction`
(`restrictScalars (𝟙)` is definitionally the identity on the underlying presheaf, and
associativity is definitional).  Transporting `rightDerived i` along this iso is what lets the
main theorem use the *sound* exactness of `a` (sheafification) in place of the false exactness
of `forget`. -/
noncomputable def pushforward_iso_pushforwardForget_comp_sheafification :
    SheafOfModules.pushforward φ ≅
      (SheafOfModules.pushforward φ ⋙ SheafOfModules.forget O𝒟) ⋙
        PresheafOfModules.sheafification (𝟙 O𝒟.obj) := by
  haveI cI : (SheafOfModules.forget O𝒟 ⋙ PresheafOfModules.restrictScalars (𝟙 O𝒟.obj)) ⋙
      PresheafOfModules.sheafification (𝟙 O𝒟.obj) ≅ 𝟭 (SheafOfModules O𝒟) :=
    asIso (PresheafOfModules.sheafificationAdjunction (𝟙 O𝒟.obj)).counit
  refine (SheafOfModules.pushforward φ).rightUnitor.symm ≪≫
    (SheafOfModules.pushforward φ).isoWhiskerLeft cI.symm ≪≫ ?_
  exact Iso.refl _

-- Main Statement(s)
