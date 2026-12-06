# `extract-commands.tsv`

This page holds the table `extract-commands.tsv` as it is, in the code block below. To use it, save the content of the block under that name.

```text
file	line	change	reason	command (first line)
StacksCore/Algebra/Module/FinitePresentation.lean	30	dropped	prefix of a left-out declaration	include hfg hg in
StacksCore/Algebra/Module/FinitePresentation.lean	39	dropped	prefix of a left-out declaration	include hfg hf hg in
StacksCore/CategoryTheory/Filtration/Basic.lean	789	dropped	prefix of a left-out declaration	variable (C) in
StacksCore/CategoryTheory/Filtration/Basic.lean	796	dropped	prefix of a left-out declaration	variable (C) in
StacksCore/CategoryTheory/Filtration/Basic.lean	809	dropped	prefix of a left-out declaration	variable (C) in
StacksCore/RingTheory/Localization/Ideal.lean	69	rewritten	variable command, 1 binder(s) removed: names left-out Submonoid.addIdeal	variable (B_T : Type*) [CommRing B_T] [Algebra B B_T] [hT : IsLocalization (T.addIdeal J) B_T]
StacksCore/RingTheory/Localization/Ideal.lean	72	dropped	names only removed variables: hT	include hT in
StacksCore/RingTheory/Nakayama.lean	82	dropped	prefix of a left-out declaration	open scoped Pointwise in
StacksCore/RingTheory/Nakayama.lean	123	dropped	prefix of a left-out declaration	open scoped Pointwise in
StacksCore/RingTheory/Nakayama.lean	206	dropped	prefix of a left-out declaration	open Submodule in
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/CartesianRestriction.lean	239	dropped	prefix of a left-out declaration	open scoped ChangeOfRings in
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/CartesianRestriction.lean	253	dropped	prefix of a left-out declaration	open scoped ChangeOfRings in
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/CartesianRestriction.lean	267	dropped	prefix of a left-out declaration	open scoped ChangeOfRings in
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackColimit.lean	280	dropped	prefix of a left-out declaration	omit hUL in
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackColimit.lean	630	dropped	prefix of a left-out declaration	omit hUL in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AlgebraBundleStalk.lean	366	rewritten	variable command, 1 binder(s) removed: names left-out SheafOfModules.TensorExteriorSymmetricAlgebras	variable {G : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf Osharp)}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	363	dropped	prefix of a left-out declaration	omit [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{t}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	470	dropped	prefix of a left-out declaration	omit [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{t}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	485	dropped	prefix of a left-out declaration	omit [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{t}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	510	dropped	prefix of a left-out declaration	omit [HasFiniteWidePullbacks C] [HasBinaryProducts C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	549	dropped	prefix of a left-out declaration	omit [HasFiniteWidePullbacks C] [HasPullbacks C] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	572	dropped	prefix of a left-out declaration	omit [HasFiniteWidePullbacks C] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	601	dropped	prefix of a left-out declaration	omit [HasFiniteWidePullbacks C] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	674	dropped	names left-out IsCoherent.isFiniteType	attribute [instance] IsCoherent.isFiniteType
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	705	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	719	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	733	dropped	prefix of a left-out declaration	omit [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	760	dropped	prefix of a left-out declaration	omit [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	779	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	794	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C] [HasSheafify J AddCommGrpCat.{t}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	822	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	835	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	848	dropped	prefix of a left-out declaration	omit [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	947	dropped	prefix of a left-out declaration	omit [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	1019	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasSheafify J AddCommGrpCat.{t}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	1035	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	1062	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	1072	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] [HasPullbacks C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	1089	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	1118	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentSite.lean	1128	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CokernelFinitePresentation.lean	715	dropped	prefix of a left-out declaration	attribute [-instance] AlgebraicGeometry.SheafOfModules.instAbelianSheafOfModules in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DegreeZeroLocalizationArbitraryDegree.lean	207	dropped	prefix of a left-out declaration	omit [AddSubgroupClass τ M] [Decomposition B] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean	320	dropped	prefix of a left-out declaration	include N G ι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean	339	dropped	prefix of a left-out declaration	include N G ι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean	349	dropped	prefix of a left-out declaration	include N G ι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean	368	dropped	prefix of a left-out declaration	omit [v.IsLocallyFull K] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean	400	dropped	prefix of a left-out declaration	include N G ι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean	408	dropped	prefix of a left-out declaration	include N G ι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean	414	dropped	prefix of a left-out declaration	include N G ι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectImageFullyFaithful.lean	260	dropped	prefix of a left-out declaration	omit [f.Full] [f.Faithful] [f.IsCocontinuous J K] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean	91	dropped	prefix of a left-out declaration	include hsep in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean	103	dropped	prefix of a left-out declaration	include hsep in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean	128	dropped	prefix of a left-out declaration	omit [HasSheafify J RingCat.{w}] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean	129	dropped	prefix of a left-out declaration	include hsep in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean	137	dropped	prefix of a left-out declaration	include hsep in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean	155	dropped	prefix of a left-out declaration	omit [HasSheafify J RingCat.{w}] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtensionByZeroUnitULift.lean	209	dropped	names left-out siteHasSheafify siteWEqualsLocallyBijective	attribute [local instance] siteHasSheafify siteWEqualsLocallyBijective
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorAlgebraPullback.lean	432	dropped	variable command, every binder removed: names left-out SheafOfModules.GradedAlgebra.IsExteriorAlgebra SheafOfModules.GradedAlgebra.SquareZero	variable (hA : IsExteriorAlgebra A ι) (hκ : SquareZero κ)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCoverTensorExactness.lean	375	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeYonedaUnivLE.lean	141	dropped	prefix of a left-out declaration	omit [∀ X, Small.{v} (F.obj X)] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeYonedaUnivLE.lean	155	dropped	prefix of a left-out declaration	variable {F} in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeYonedaUnivLE.lean	161	dropped	prefix of a left-out declaration	variable {F} in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeYonedaUnivLE.lean	174	dropped	prefix of a left-out declaration	omit [∀ X, Small.{v} (R.obj X)] [LocallySmall.{v} C] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean	254	dropped	variable command, every binder removed: names left-out SheafOfModules.DifferentialGradedAlgebra	variable (A : DifferentialGradedAlgebra.{t, a} R)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean	330	dropped	variable command, every binder removed: names left-out SheafOfModules.DifferentialGradedAlgebra	variable {A : DifferentialGradedAlgebra.{t, a} R}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean	470	dropped	variable command, every binder removed: names left-out SheafOfModules.DifferentialGradedAlgebra SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra	variable {A : DifferentialGradedAlgebra.{t, a} R} (N : GradedModule.{t, a, m} A.toGradedAlgebra)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean	769	dropped	variable command, every binder removed: names left-out SheafOfModules.DifferentialGradedModule	variable {M : DifferentialGradedModule.{t, a, m} A}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean	937	dropped	variable command, every binder removed: names left-out SheafOfModules.DifferentialGradedAlgebra	variable {A : DifferentialGradedAlgebra.{t, a} R}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean	983	dropped	variable command, every binder removed: names left-out SheafOfModules.DifferentialGradedAlgebra	variable {A : DifferentialGradedAlgebra.{t, a} R}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedModuleAbelian.lean	264	rewritten	variable command, 4 binder(s) removed: names left-out SheafOfModules.PreGradedModule SheafOfModules.PreGradedModule.piece	variable {A : GradedAlgebra.{t, a} R} (P : PreGradedModule.{t, a, m} A)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedModuleAbelian.lean	367	rewritten	variable command, 1 binder(s) removed: names left-out SheafOfModules.PreGradedModule	variable {A : GradedAlgebra.{t, a} R} (P : PreGradedModule.{t, a, m} A)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedModuleAbelian.lean	371	rewritten	variable command, 3 binder(s) removed: names left-out SheafOfModules.PreGradedModule.piece	variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}] (S : ℤ → SheafOfModules.{m} R)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedModuleAbelian.lean	770	rewritten	variable command, 1 binder(s) removed: listed in tools/cut-binders.tsv or mentions removed variables	variable {A : GradedAlgebra.{t, a} R} {M N : GradedModule.{t, a, m} A} (f : M ⟶ N)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedModuleAbelian.lean	817	rewritten	variable command, 1 binder(s) removed: listed in tools/cut-binders.tsv or mentions removed variables	variable {A : GradedAlgebra.{t, a} R} {M N : GradedModule.{t, a, m} A} (f : M ⟶ N)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleTrivialization.lean	251	dropped	prefix of a left-out declaration	include ψ in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleTrivialization.lean	293	dropped	prefix of a left-out declaration	include ψ in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Monoidal.lean	357	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalInduced.lean	97	rewritten	attribute command, left-out names taken out: symmetricCategory	attribute [local instance] monoidalCategory braidedCategory symmetricCategory
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalInduced.lean	112	dropped	names left-out sheafifyMonoidal	attribute [local instance] sheafifyMonoidal
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrict.lean	265	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections/TensorRestriction.lean	77	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections/TensorRestriction.lean	84	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections/TensorRestriction.lean	105	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackAlgebraIso.lean	328	dropped	variable command, every binder removed: names left-out Stacks.PullbackAlgebra.Algebras	variable (S : Algebras Y F) (T : Algebras X ((pullbackFunctor f).obj F))
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackFlatInverseImage.lean	309	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Sheaves.RingedToposModules.RingedToposHom	variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackFlatInverseImage.lean	371	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Sheaves.RingedToposModules.RingedToposHom	variable {X : RingedTopos.{v, u, max u v}} {Y : RingedTopos.{v', u', max u' v'}}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackGradedAlgebra.lean	516	rewritten	open of namespaces not in the extract: Stacks.SheafOfModules.SliceRestriction	open Stacks.PullbackMonoidalSheaf Stacks.SheafOfModules.SliceRestriction
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackMonoidal.lean	385	rewritten	open of namespaces not in the extract: _root_.Stacks.PresheafOfModules	open AlgebraicGeometry _root_.Stacks.PresheafOfModules RingedSpaceModuleAdjunction
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorIso.lean	602	dropped	prefix of a left-out declaration	variable (X) in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExact.lean	157	dropped	prefix of a left-out declaration	open GrothendieckTopology.Plus in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExact.lean	167	dropped	prefix of a left-out declaration	open GrothendieckTopology.Plus in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardRightExact.lean	386	dropped	prefix of a left-out declaration	omit [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardRightExact.lean	646	dropped	names left-out elementPostcomp_isContinuous elementPostcomp_isCocontinuous	attribute [instance] elementPostcomp_isContinuous elementPostcomp_isCocontinuous
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardRightExact.lean	660	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Sheaves.LocallyRingedTopos.RingedTopos.Topos	variable {X : RingedTopos.{u}} {F G : X.Topos}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardRightExact.lean	754	dropped	names left-out elementPostcomp_isContinuous elementPostcomp_isCocontinuous	attribute [instance] elementPostcomp_isContinuous elementPostcomp_isCocontinuous
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean	228	dropped	prefix of a left-out declaration	omit [G.IsCocontinuous J K] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean	480	rewritten	variable command, 3 binder(s) removed: names left-out Stacks.SheafOfModules.PushforwardSheafification.sheafPushforwardFunctor Stacks.SheafOfModules.pushforwardCommRingSheaf	variable (A : _root_.SheafOfModules.GradedAlgebra.{w, w} (toRingCat Jt Osharp))
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean	511	rewritten	variable command, 4 binder(s) removed: names left-out SheafOfModules.GradedAlgebra.IsExteriorAlgebra Stacks.SheafOfModules.PushforwardSheafification.sheafPushforwardFunctor Stacks.SheafOfModules.pushforwardCommRingSheaf	variable (A : _root_.SheafOfModules.GradedAlgebra.{w, w} (toRingCat Jt Osharp))
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean	705	dropped	variable command, every binder removed: names left-out SheafOfModules.TensorExteriorSymmetricAlgebras	variable (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean	756	rewritten	variable command, 1 binder(s) removed: names left-out SheafOfModules.TensorExteriorSymmetricAlgebras	variable {X : RingedSpace.{u, u}} (F : _root_.SheafOfModules.{u} (structureSheafRing X))
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentGradedCoprod.lean	205	rewritten	variable command, 1 binder(s) removed: names left-out SheafOfModules.TensorExteriorSymmetricAlgebras	variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedPoint.lean	127	rewritten	variable command, 1 binder(s) removed: names left-out PointOfTopos	variable (X : RingedTopos.{v, u, w})
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedPoint.lean	160	dropped	names left-out RingedPointSituation.pointHasSheafComposeForget₂ RingedPointSituation.pointHasSheafComposeForgetRing	attribute [instance] RingedPointSituation.pointHasSheafComposeForget₂
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedPoint.lean	382	rewritten	variable command, 2 binder(s) removed: names left-out PointOfTopos Stacks.Sheaves.RingedPoint.RingedPointSituation	variable {X : RingedTopos.{v, u, w}}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedPoint.lean	458	dropped	variable command, every binder removed: names left-out Stacks.Sheaves.RingedPoint.RingedPointSituation.point	variable [HasWeakSheafify s.point.J AddCommGrpCat.{w}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedPoint.lean	473	dropped	names left-out Stacks.Sheaves.RingedPoint.RingedPointSituation.point	omit [HasWeakSheafify s.point.J AddCommGrpCat.{w}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedSpaceDifferentials.lean	380	dropped	prefix of a left-out declaration	include hcomm in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedSpaceDifferentials.lean	643	dropped	prefix of a left-out declaration	include hM in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedSpaceDifferentials.lean	715	dropped	prefix of a left-out declaration	include hM in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedSpaceDifferentials.lean	870	rewritten	variable command, 2 binder(s) removed: names left-out Stacks.Sheaves.RingedSpaceDifferentials.differentialMap Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials	variable (f : X ⟶ Y) (g : Y ⟶ S)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	312	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	843	dropped	prefix of a left-out declaration	include hcomm in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	844	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	852	dropped	prefix of a left-out declaration	include hcomm in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	853	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	906	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Sheaves.RingedToposModules.RingedToposHom	variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	931	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	942	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModules.lean	956	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseAlgebraUniversal.lean	459	dropped	variable command, every binder removed: names left-out PresheafOfModules.tensorAlgebraGradedAlgebra	variable (g : Stacks.GradedAlgebra.UnitalHom (tensorAlgebraGradedAlgebra F) D)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseAlgebraUniversal.lean	566	dropped	prefix of a left-out declaration	include hsq in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseAlgebraUniversal.lean	716	dropped	variable command, every binder removed: names left-out PresheafOfModules.exteriorAlgebraGradedAlgebra	variable (g : Stacks.GradedAlgebra.UnitalHom (exteriorAlgebraGradedAlgebra F) D)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseAlgebraUniversal.lean	770	dropped	prefix of a left-out declaration	include hsq in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafFlatCover.lean	833	rewritten	attribute command, left-out names taken out: CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat	attribute [local instance] CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomLeftExact.lean	341	dropped	prefix of a left-out declaration	set_option maxHeartbeats 1000000 in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomLeftExact.lean	401	dropped	prefix of a left-out declaration	set_option maxHeartbeats 1000000 in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	421	dropped	prefix of a left-out declaration	include hΦsmul in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	427	dropped	prefix of a left-out declaration	include hΦι hΦsmul hlamι hlamAlg hlamExt in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	445	dropped	prefix of a left-out declaration	include hΦι hΦsmul in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	475	dropped	prefix of a left-out declaration	include hΦι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	484	dropped	prefix of a left-out declaration	include hqe hΦι hΦnat in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	503	dropped	prefix of a left-out declaration	include hmul hΦι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	514	dropped	prefix of a left-out declaration	include hone hΦι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	522	dropped	prefix of a left-out declaration	include hgen hΦι in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	540	dropped	prefix of a left-out declaration	include hmul in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	562	dropped	prefix of a left-out declaration	include hone in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	569	dropped	prefix of a left-out declaration	include hgen in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	577	dropped	prefix of a left-out declaration	include hmul hone hgen in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	649	dropped	prefix of a left-out declaration	include hmul hone hgen in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraInhabitant.lean	664	dropped	prefix of a left-out declaration	include hmul hone hgen hqe hΦι hΦsmul hΦnat in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorCoherence.lean	281	dropped	prefix of a left-out declaration	omit [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorCoherence.lean	373	dropped	prefix of a left-out declaration	omit [HasPullbacks C] [HasSheafify J AddCommGrpCat.{w}]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	52	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	100	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	110	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	129	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	139	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	152	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	163	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	181	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean	213	dropped	prefix of a left-out declaration	omit [HasSheafify J AddCommGrpCat.{w}] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean	532	dropped	prefix of a left-out declaration	include α₀ in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean	533	dropped	prefix of a left-out declaration	variable (N) in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean	544	dropped	prefix of a left-out declaration	include α₀ in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean	545	dropped	prefix of a left-out declaration	variable (M) in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean	555	dropped	prefix of a left-out declaration	include α₀ in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean	556	dropped	prefix of a left-out declaration	variable (M) in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorFiniteness.lean	140	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorFiniteness.lean	300	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorHomAdjunction.lean	165	dropped	prefix of a left-out declaration	set_option maxHeartbeats 1600000 in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerPullbackMultiplication.lean	78	dropped	prefix of a left-out declaration	omit [Stacks.SheafOfModules.IsInvertible Y.presheaf (isSheafStructure Y) L] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPresentations.lean	234	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [HasSheafify J AddCommGrpCat] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorProductRightExact.lean	167	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafWorldBridge.lean	188	dropped	prefix of a left-out declaration	omit hO in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafWorldBridge.lean	199	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorStalkRingedSpace.lean	461	dropped	example	example (F : PresheafOfModules.{u} (O X)) (x : X.carrier)
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposCommRingImageAdjunction.lean	135	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposModuleRestriction.lean	145	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/InverseImage.lean	138	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/InverseImage.lean	327	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/InverseImage.lean	364	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/InverseImage.lean	379	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/InverseImage.lean	450	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/InverseImage.lean	479	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFactorizationSheaf.lean	199	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFactorizationSheaf.lean	391	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFactorizationSheaf.lean	402	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	281	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	293	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	354	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	427	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	445	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	641	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	655	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	668	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	692	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	707	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	710	dropped	prefix of a left-out declaration	omit [PreservesFiniteProducts Φ] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	750	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	849	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	855	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	867	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean	907	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget AddCommGrpCat)] [K.HasSheafCompose (forget AddCommGrpCat)] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	252	rewritten	variable command, 1 binder(s) removed: names left-out CategoryTheory.ModuleObj	variable {R M : C} [RingObj R] [ModuleObj R M] {X : C}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	276	dropped	names left-out ModuleObj.Hom.module	scoped[CategoryTheory.ModuleObj] attribute [instance] ModuleObj.Hom.module
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	285	rewritten	open of namespaces not in the extract: Obj	open scoped Obj RingObj ModuleObj
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	334	dropped	names left-out CategoryTheory.Functor.modObjObj CategoryTheory.Functor.ringObjObj	scoped[CategoryTheory.Obj] attribute [instance] CategoryTheory.Functor.modObjObj
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	375	dropped	names left-out CategoryTheory.Functor.moduleObjObj	scoped[CategoryTheory.Obj] attribute [instance] CategoryTheory.Functor.moduleObjObj
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	443	dropped	prefix of a left-out declaration	open scoped ModuleObj in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	736	dropped	names left-out Stacks.sheafCartesian Stacks.sheafMonoidal Stacks.sheafMonoidalStruct Stacks.sheafBraided	scoped[Stacks.SheafLimitsProd] attribute [instance high] Stacks.sheafCartesian
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	739	dropped	open of namespaces not in the extract: Stacks.SheafLimitsProd	open scoped Stacks.SheafLimitsProd
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	747	dropped	names left-out Stacks.inclusionBraided	scoped[Stacks.SheafLimitsProd] attribute [instance high] Stacks.inclusionBraided
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	806	dropped	open of namespaces not in the extract: Stacks.SheafLimitsProd	open scoped Stacks.SheafLimitsProd
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	852	dropped	open of namespaces not in the extract: Stacks.SheafLimitsProd	open scoped Stacks.SheafLimitsProd
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	914	dropped	open of namespaces not in the extract: Stacks.SheafLimitsProd	open scoped Stacks.SheafLimitsProd
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	1047	dropped	open of namespaces not in the extract: Stacks.SheafLimitsProd	open scoped Stacks.SheafLimitsProd
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	1093	dropped	open of namespaces not in the extract: Stacks.SheafLimitsProd	open scoped Stacks.SheafLimitsProd
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	1104	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	1126	dropped	prefix of a left-out declaration	omit [PreservesFiniteProducts Ψ] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	1152	dropped	prefix of a left-out declaration	omit [PreservesFiniteProducts Ψ] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean	1175	dropped	open of namespaces not in the extract: Stacks.SheafLimitsProd	open scoped Stacks.SheafLimitsProd
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TwistSectionRing.lean	1029	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealization.lean	354	rewritten	variable command, 1 binder(s) removed: names left-out SheafOfModules.TensorExteriorSymmetricAlgebras	variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationModule.lean	278	dropped	prefix of a left-out declaration	omit [A.IsCommutative] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationModule.lean	332	dropped	prefix of a left-out declaration	omit [A.IsCommutative] in
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationModule.lean	347	dropped	prefix of a left-out declaration	omit [A.IsCommutative] in
StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean	95	dropped	prefix of a left-out declaration	open TensorProduct LinearMap Function Submodule Finsupp in
StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean	859	dropped	prefix of a left-out declaration	open TensorProduct in
StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean	940	dropped	prefix of a left-out declaration	open TensorProduct Classical in
StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean	1026	dropped	prefix of a left-out declaration	open TensorProduct Classical in
StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean	1117	dropped	prefix of a left-out declaration	open TensorProduct in
StacksFrontier/Algebra/DGA/BimoduleTensorExact.lean	259	dropped	names left-out tensorCompFunctorCommShift	attribute [local instance] tensorCompFunctorCommShift
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleALinear.lean	164	dropped	names left-out absModSummand_isScalarTower	attribute [local instance] absModSummand_isScalarTower
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotal.lean	142	rewritten	attribute command, left-out names taken out: DifferentialGradedModule.absModSummand_isScalarTower	attribute [local instance] DifferentialGradedModule.degreeZeroOppositeModule
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotalNatural.lean	60	rewritten	attribute command, left-out names taken out: DifferentialGradedModule.absModSummand_isScalarTower	attribute [local instance] DifferentialGradedModule.degreeZeroOppositeModule
StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeTensorKFlat.lean	358	dropped	names left-out absTensorRightModule	attribute [local instance] absTensorRightModule
StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeTensorKFlat.lean	364	dropped	names left-out absTensorRightScalarTower	attribute [local instance] absTensorRightScalarTower
StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeTensorKFlat.lean	408	dropped	names left-out absTotalDecomposition	attribute [local instance] absTotalDecomposition
StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeTensorKFlat.lean	451	dropped	names left-out DifferentialGradedModule.absTensorRightModule DifferentialGradedModule.absTensorRightScalarTower DifferentialGradedModule.absTotalDecomposition	attribute [local instance] DifferentialGradedModule.absTensorRightModule
StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeTensorKFlat.lean	458	rewritten	attribute command, left-out names taken out: DifferentialGradedModule.absTensorGrading	attribute [local implicit_reducible] DifferentialGradedModule.toCochainComplex
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryDevissage.lean	818	rewritten	attribute command, left-out names taken out: instPretriangulatedHomotopyCategory	attribute [local instance 10000] instPretriangulatedHomotopyCategory
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryDevissage.lean	986	rewritten	variable command, 1 binder(s) removed: names left-out DifferentialGradedModule.General.PropertyPFiltration	variable {P : DifferentialGradedModule.{u, v, v} A} (F : PropertyPFiltration P)
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryProducts.lean	97	dropped	prefix of a left-out declaration	omit [W.HasRightCalculusOfFractions] in
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomOrthogonal.lean	150	dropped	prefix of a left-out declaration	variable (A) in
StacksFrontier/Algebra/DifferentialGraded/Module/GradedCellFiltration.lean	443	rewritten	variable command, 1 binder(s) removed: names left-out DifferentialGradedModule.GradedCellData	variable {M : DifferentialGradedModule.{u, u, u} A} (D : GradedCellData M)
StacksFrontier/Algebra/DifferentialGraded/Module/ProductHomotopy.lean	166	dropped	prefix of a left-out declaration	include hsep hlift in
StacksFrontier/Algebra/DifferentialGraded/Module/ProductHomotopy.lean	181	dropped	prefix of a left-out declaration	include hsep hlift in
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyI.lean	252	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/Coresolution.lean	293	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.BoundedCohomologicalDimension.CoresConstruction.CoresData	variable (d : A → ℕ∞) (X : A) (D : CoresData d X)
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/ElementaryReplacementComplex.lean	51	dropped	example	example : (⊤ : ℕ∞) - 1 = ⊤ := by decide
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/ElementaryReplacementComplex.lean	53	dropped	example	example : (0 : ℕ∞) - 1 = 0 := by decide
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	373	dropped	prefix of a left-out declaration	open ExactCountableDirectSums in
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	421	dropped	prefix of a left-out declaration	open ExactCountableDirectSums in
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	441	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive]
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	637	dropped	prefix of a left-out declaration	omit [Preadditive D] in
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	647	dropped	prefix of a left-out declaration	omit [Preadditive D] in
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	659	dropped	prefix of a left-out declaration	omit [HasCoproduct (hn.monotone.functor ⋙ F).obj] in
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	664	dropped	prefix of a left-out declaration	omit [Preadditive D] [HasCoproduct F.obj] in
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	712	dropped	prefix of a left-out declaration	omit [Preadditive D] in
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean	824	dropped	prefix of a left-out declaration	open Stacks.DerivedColimit.Subsequence in
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/ExtAndYonedaExtensions.lean	102	dropped	names left-out YonedaExtension.mono_f YonedaExtension.epi_g	attribute [instance] YonedaExtension.mono_f YonedaExtension.epi_g
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/ExtOneAndVanishing.lean	376	dropped	prefix of a left-out declaration	omit [HasExt.{w} 𝒜] in
StacksFrontier/Algebra/Homology/DerivedCategory/FunctorialInjectiveResolution.lean	757	dropped	names left-out hasTotal_srz	attribute [instance] hasTotal_srz
StacksFrontier/Algebra/Homology/DerivedCategory/HigherDerivedFunctors.lean	163	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B] [PreservesFiniteLimits F]
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryComparisons.lean	137	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] in
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryComparisons.lean	147	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] in
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean	333	dropped	names left-out isLocalization_opQuotient	attribute [local instance] isLocalization_opQuotient
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean	618	dropped	names left-out opCounit_app	attribute [local simp] opCounit_app
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean	771	rewritten	attribute command, left-out names taken out: isLocalization_opQuotient	attribute [local instance] isLocalization_opQ isLocalization_opQuotient
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean	846	rewritten	attribute command, left-out names taken out: isLocalization_opQuotient	attribute [local instance] isLocalization_opQ isLocalization_opQuotient
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean	936	dropped	prefix of a left-out declaration	omit [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] in
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean	978	dropped	prefix of a left-out declaration	omit [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedBoundedCohomologicalDimension.lean	337	dropped	prefix of a left-out declaration	omit [RF.CommShift ℤ] [RF.IsTriangulated] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/AcyclicResolutions.lean	453	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/AcyclicResolutions.lean	468	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/AcyclicResolutions.lean	977	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/AcyclicResolutions.lean	985	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/DeltaFunctor.lean	544	dropped	prefix of a left-out declaration	open ShortComplex Pretriangulated in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/DeltaFunctor.lean	698	dropped	prefix of a left-out declaration	omit [HasDerivedCategory B] F in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusResolution.lean	355	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} A] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusResolution.lean	364	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} A] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusResolution.lean	391	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} A] in
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusResolution.lean	407	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	391	dropped	prefix of a left-out declaration	include P in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	440	dropped	prefix of a left-out declaration	include P in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	483	dropped	prefix of a left-out declaration	include P in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	504	dropped	prefix of a left-out declaration	include P in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	654	dropped	prefix of a left-out declaration	include L in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	687	dropped	prefix of a left-out declaration	include L adj in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	700	dropped	prefix of a left-out declaration	include L adj in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	752	dropped	prefix of a left-out declaration	include L adj in
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean	1265	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] in
StacksFrontier/Algebra/Homology/DerivedCategory/SheafSectionsRightDerived.lean	105	rewritten	variable command, 1 binder(s) removed: names left-out SheafOfModules.sectionsComplexToAddCommGrp	variable {D : Type*} [Category* D]
StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/TruncGEResolutions.lean	116	dropped	names left-out replaceTermsIso_hom_f replaceTermsIso_inv_f	attribute [local simp] replaceTermsIso_hom_f replaceTermsIso_inv_f
StacksFrontier/Algebra/Homology/DerivedFunctorLongExact.lean	286	dropped	prefix of a left-out declaration	omit [HasDerivedCategory B] in
StacksFrontier/Algebra/Homology/DerivedFunctorOfAnAcyclicComplex.lean	245	dropped	prefix of a left-out declaration	include hX hH in
StacksFrontier/Algebra/Homology/HomotopyCategory/ExactFunctorHomology.lean	429	dropped	prefix of a left-out declaration	omit [HasDerivedCategory P] [HasDerivedCategory G] in
StacksFrontier/Algebra/Homology/HomotopyCategory/ExactFunctorHomology.lean	446	dropped	prefix of a left-out declaration	omit [HasDerivedCategory P] [HasDerivedCategory G] in
StacksFrontier/Algebra/Homology/MapBifunctorNatIso.lean	86	dropped	prefix of a left-out declaration	include K₁ K₂ in
StacksFrontier/Algebra/Homology/ProjectiveDimension.lean	1338	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/Resolution/Existence.lean	155	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/Resolution/Existence.lean	164	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/Resolution/Existence.lean	275	dropped	prefix of a left-out declaration	open FreeResolutionConstruction in
StacksFrontier/Algebra/Homology/Resolution/ProjectiveResolution/KProjective.lean	440	dropped	prefix of a left-out declaration	open HomologicalComplex HomologicalComplex.HomologySequence CategoryTheory.ComposableArrows in
StacksFrontier/Algebra/Homology/RightDerivedCoEdge.lean	91	dropped	prefix of a left-out declaration	omit [Abelian D] in
StacksFrontier/Algebra/Homology/RightDerivedCoEdge.lean	343	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions B] [P.PreservesInjectiveObjects] in
StacksFrontier/Algebra/Homology/RightDerivedCoEdge.lean	402	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions B] [P.PreservesInjectiveObjects] in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	686	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	705	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	938	dropped	prefix of a left-out declaration	omit [K.HasTotal (ComplexShape.up ℤ)] in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1001	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1017	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1044	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1054	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1066	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1073	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1079	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1102	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1113	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1122	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1146	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean	1164	dropped	prefix of a left-out declaration	include hδ in
StacksFrontier/Algebra/Homology/SpectralSequence/HomologicalFiltration.lean	111	rewritten	variable command, 1 binder(s) removed: names left-out CochainComplex.Tor.HomologicalFiltration	variable {R : Type u} [CommRing R] {X : CochainComplex (ModuleCat.{v} R) ℤ}
StacksFrontier/Algebra/Homology/SpectralSequence/HomologicalFiltration.lean	558	rewritten	variable command, 1 binder(s) removed: names left-out CochainComplex.Tor.HomologicalFiltration	variable {X : CochainComplex (ModuleCat.{v} R) ℤ} (F : HomologicalFiltration X)
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	430	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	670	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	755	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1023	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1242	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1494	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1537	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1571	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1619	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1786	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1860	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1867	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	1875	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	2038	dropped	prefix of a left-out declaration	set_option maxHeartbeats 800000 in
StacksFrontier/Algebra/Homology/SpectralSequence/Kunneth.lean	2040	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Homology/TotalComplexQuasiIso.lean	101	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/Algebra/MittagLeffler/Basic.lean	450	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Algebra/Module/Projective/Determinant/ShortExact/Construction.lean	362	dropped	prefix of a left-out declaration	set_option maxHeartbeats 100000 in
StacksFrontier/Algebra/Module/Reflexive.lean	1756	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	1778	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	1824	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	1871	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	1924	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	1953	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2026	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2061	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2115	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2151	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2210	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2213	dropped	prefix of a left-out declaration	set_option maxHeartbeats 1000000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2310	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2325	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2340	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2379	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2408	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2461	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2575	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2744	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/Algebra/Module/Reflexive.lean	2747	dropped	prefix of a left-out declaration	set_option maxSynthPendingDepth 1 in
StacksFrontier/Algebra/Module/Reflexive.lean	2803	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/AffineSectionsFullyFaithful.lean	222	rewritten	variable command, 2 binder(s) removed: names left-out AlgebraicGeometry.CoveringTopology Stacks.Adequate.BigSite	variable {τ : CoveringTopology} {A : CommRingCat.{u}} (B : BigSite τ (Spec A))
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedRestriction.lean	178	dropped	prefix of a left-out declaration	include hGQ in
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedRestriction.lean	283	rewritten	variable command, 2 binder(s) removed: names left-out Stacks.Adequate.BigSite.ofBigFppfSite Stacks.Adequate.BigSite.restrictModuleOfSheaf Stacks.Adequate.BigSite.structureSheaf	variable
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedRestriction.lean	317	rewritten	variable command, 5 binder(s) removed: names left-out AlgebraicGeometry.CoveringTopology Stacks.Adequate.BigSite Stacks.Adequate.BigSite.structureSheaf Stacks.Adequate.BigSite.topology	variable {τ : CoveringTopology} {S : Scheme.{u}} (B : BigSite τ S)
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedRestriction.lean	327	dropped	variable command, every binder removed: names left-out Stacks.Adequate.BigSite.derivedAdequate Stacks.Adequate.BigSite.structureSheaf	variable (L : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf) ⥤
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean	205	dropped	prefix of a left-out declaration	include hacyc hA in
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean	297	dropped	prefix of a left-out declaration	include hacyc hA in
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean	317	dropped	prefix of a left-out declaration	include hacyc hA in
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean	380	dropped	prefix of a left-out declaration	include hacyc in
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean	394	dropped	prefix of a left-out declaration	include hacyc in
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/Collapse.lean	404	dropped	prefix of a left-out declaration	include hacyc in
StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/ResolutionDesc.lean	282	dropped	prefix of a left-out declaration	omit [QuasiIso ι] in
StacksFrontier/AlgebraicGeometry/AffineStageDescent/Basic.lean	117	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.ModuleLimits in
StacksFrontier/AlgebraicGeometry/AlgebraFibreProductQcoh/Basic.lean	133	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.AlgebraOpenExtension	open Stacks.AlgebraicGeometry.AlgebraOpenExtension
StacksFrontier/AlgebraicGeometry/AlgebraFibreProductQcoh/Basic.lean	237	dropped	example	/-- Faithfulness check for `isQuasicoherent_fibreProduct`, with every hypothesis an explicit
StacksFrontier/AlgebraicGeometry/AlgebraFibreProductQcoh/Basic.lean	284	dropped	example	/-- Faithfulness check for `isQuasicoherent_extensionAlgebra`: the object concluded
StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/BaseChangeIso.lean	384	dropped	names left-out isIso_baseChangeNatTrans_app	attribute [local instance] isIso_baseChangeNatTrans_app
StacksFrontier/AlgebraicGeometry/Algebraization/CoherentTripleLength.lean	96	rewritten	attribute command, left-out names taken out: sectionsModuleΓPresheaf	attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsModuleΓPresheaf
StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/Basic.lean	233	dropped	prefix of a left-out declaration	omit [IsInvertibleModule X L] in
StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/Basic.lean	239	dropped	prefix of a left-out declaration	omit [IsInvertibleModule X L] in
StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/Basic.lean	249	dropped	prefix of a left-out declaration	omit [IsInvertibleModule X L] in
StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/Basic.lean	255	dropped	prefix of a left-out declaration	omit [IsInvertibleModule X L] in
StacksFrontier/AlgebraicGeometry/AmpleH1Vanishing/Basic.lean	299	dropped	prefix of a left-out declaration	open scoped CategoryTheory.Prod in
StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/Basic.lean	202	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.DivisorCluster	open Stacks.AlgebraicGeometry.DivisorCluster
StacksFrontier/AlgebraicGeometry/AmpleLimit/Basic.lean	323	dropped	prefix of a left-out declaration	include c in
StacksFrontier/AlgebraicGeometry/AmpleLimit/Basic.lean	426	dropped	prefix of a left-out declaration	include c in
StacksFrontier/AlgebraicGeometry/AmpleTensorPower/Basic.lean	92	dropped	prefix of a left-out declaration	omit [∀ x : X.carrier, IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X x)]
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	198	dropped	open of namespaces not in the extract: Stacks.Cohomology.DerivedPushforwardAssociativity	open Stacks.Cohomology.DerivedPushforwardAssociativity (derivedPushforwardIdIso
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	282	dropped	names left-out pullbackOnHomotopy_hasRightDerivedFunctor	attribute [local instance] pullbackOnHomotopy_hasRightDerivedFunctor
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	326	dropped	names left-out openImmersionDerivedPullback_isRightDerivedFunctor	attribute [local instance] openImmersionDerivedPullback_isRightDerivedFunctor
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	332	dropped	names left-out pullbackOnHomotopy_hasRightDerivedFunctor openImmersionDerivedPullback_isRightDerivedFunctor	attribute [local instance] pullbackOnHomotopy_hasRightDerivedFunctor
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	625	dropped	names left-out restrictedPushforward_hasRightDerivedFunctor	attribute [local instance] restrictedPushforward_hasRightDerivedFunctor
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	688	dropped	open of namespaces not in the extract: Stacks.CategoryTheory.ComponentwiseInvertibility	open Stacks.CategoryTheory.ComponentwiseInvertibility (isIso_app_middle_of_all_shifts)
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	690	dropped	names left-out derivedPushforwardCommShift derivedPushforward_isTriangulated	attribute [local instance] derivedPushforwardCommShift derivedPushforward_isTriangulated
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean	722	dropped	names left-out derivedBaseChangeSourceCommShift derivedBaseChangeSource_isTriangulated derivedBaseChangeTargetCommShift derivedBaseChangeTarget_isTriangulated	attribute [local instance] derivedBaseChangeSourceCommShift derivedBaseChangeSource_isTriangulated
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalk.lean	186	dropped	prefix of a left-out declaration	open CategoryTheory.MonoidalCategory in
StacksFrontier/AlgebraicGeometry/BlowUpChartCover/Cartier.lean	83	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.BlowUpUniversal	open Stacks.AlgebraicGeometry.BlowUpUniversal
StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalCartier.lean	307	dropped	names left-out chartImage	attribute [local implicit_reducible] chartImage
StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalDifferentials.lean	358	dropped	prefix of a left-out declaration	omit [IsClosedImmersion p] in
StacksFrontier/AlgebraicGeometry/Blowup/IsoOffCentre.lean	73	dropped	names left-out openProjGradedRing	attribute [local instance] openProjGradedRing
StacksFrontier/AlgebraicGeometry/Blowup/ProjBaseChangeGlobal.lean	348	dropped	prefix of a left-out declaration	include he he' hee' he'e hfe in
StacksFrontier/AlgebraicGeometry/Blowup/ProjRegrading.lean	66	dropped	prefix of a left-out declaration	omit [DecidableEq ι] [AddMonoid ι] [CommRing A] [AddSubgroupClass σ A] [AddSubgroupClass τ A] in
StacksFrontier/AlgebraicGeometry/Blowup/ProjRegrading.lean	80	dropped	prefix of a left-out declaration	omit [DecidableEq ι] [AddMonoid ι] in
StacksFrontier/AlgebraicGeometry/Blowup/ProjRegrading.lean	87	dropped	prefix of a left-out declaration	omit [DecidableEq ι] [AddSubgroupClass σ A] [AddSubgroupClass τ A] in
StacksFrontier/AlgebraicGeometry/Blowup/ProjRegrading.lean	128	dropped	prefix of a left-out declaration	omit [DecidableEq ι] [AddMonoid ι] [AddSubgroupClass σ A] [AddSubgroupClass τ A] in
StacksFrontier/AlgebraicGeometry/Blowup/ProjRegrading.lean	134	dropped	prefix of a left-out declaration	omit [DecidableEq ι] [AddMonoid ι] [AddSubgroupClass σ A] [AddSubgroupClass τ A] in
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformOffExceptional.lean	178	dropped	prefix of a left-out declaration	open AlgebraicGeometry.FinitePresentationFromDenseOpen in
StacksFrontier/AlgebraicGeometry/Blowup/TwistOneIdealSheaf.lean	226	rewritten	attribute command, left-out names taken out: chartImage	attribute [local implicit_reducible] blowUpSpec chartImage
StacksFrontier/AlgebraicGeometry/CartierAffineLocal/Basic.lean	292	dropped	open of namespaces not in the extract: _root_.Stacks.AlgebraicGeometry.CartierComplementDense	open _root_.Stacks.AlgebraicGeometry.CartierComplementDense in
StacksFrontier/AlgebraicGeometry/ChartBasis/Basic.lean	111	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/ChartBasis/Basic.lean	299	dropped	example	example (hclause : ProjOneBasisClause.{u, u}) {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/Basic.lean	66	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeOne.lean	67	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeSection.lean	73	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/ClosedSubschemeZeroCycle.lean	367	dropped	prefix of a left-out declaration	omit [IsClosedImmersion i] in
StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/ClosedSubschemeZeroCycle.lean	717	dropped	prefix of a left-out declaration	omit [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
StacksFrontier/AlgebraicGeometry/Chow/ChernClassDerived/Independence.lean	186	rewritten	variable command, 2 binder(s) removed: names left-out Stacks.Chow.IsLocallyBoundedFiniteLocallyFree	variable (C : ChowSituation.{u}) {Y : Scheme.{u}} (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
StacksFrontier/AlgebraicGeometry/Chow/ChernClassDerived/Independence.lean	202	dropped	names only removed variables: hP	include hP in
StacksFrontier/AlgebraicGeometry/Chow/Degrees/ZeroCycleDegree.lean	230	dropped	prefix of a left-out declaration	omit [Subsingleton C.S] in
StacksFrontier/AlgebraicGeometry/Chow/DimensionFunction.lean	53	dropped	open of namespaces not in the extract: Stacks.Divisors	open Stacks.Divisors
StacksFrontier/AlgebraicGeometry/Chow/KeyFormula/Local/OrderComparison.lean	148	rewritten	variable command, 2 binder(s) removed: names left-out AlgebraicGeometry.IsRegularMeromorphicSection AlgebraicGeometry.MeromorphicSection	variable (X) (L : X.Modules)
StacksFrontier/AlgebraicGeometry/Chow/TameSymbol/KrullDimOne.lean	60	rewritten	open of namespaces not in the extract: Module.FiniteLength	open IsLocalRing Module.FiniteLength
StacksFrontier/AlgebraicGeometry/Chow/ZeroCyclesSeparablePointsBertini.lean	57	rewritten	open of namespaces not in the extract: Stacks.Chow.CompleteIntersection	open Stacks.SectionsVanishingOnSubscheme Stacks.Chow.CompleteIntersection
StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafAffine.lean	133	dropped	prefix of a left-out declaration	include hp in
StacksFrontier/AlgebraicGeometry/ClosedImmersionCoherentImage/Basic.lean	151	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.IrreducibleDevissage in
StacksFrontier/AlgebraicGeometry/ClosedImmersionCoherentImage/Basic.lean	166	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.IrreducibleDevissage in
StacksFrontier/AlgebraicGeometry/CodimOneSubscheme/ProjHeightOne.lean	121	rewritten	open of namespaces not in the extract: Stacks.GradedChartAssociatedPrimes	open Stacks.GradedChartAssociatedPrimes Stacks.GradedLaurent
StacksFrontier/AlgebraicGeometry/CoherentDevissage/HigherRankIrreducibleCriterion.lean	1068	dropped	prefix of a left-out declaration	attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape in
StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoveringNumber/Basic.lean	253	dropped	prefix of a left-out declaration	variable (X) in
StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoveringNumber/Basic.lean	267	dropped	prefix of a left-out declaration	variable (X) in
StacksFrontier/AlgebraicGeometry/Cohomology/QuasicoherentAmplitude.lean	141	dropped	prefix of a left-out declaration	include hcomp in
StacksFrontier/AlgebraicGeometry/CohomologyFinitenessCoproduct/RingBase.lean	419	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.TopDegreeFiniteType in
StacksFrontier/AlgebraicGeometry/ColimitClose/Basic.lean	212	dropped	example	/-- The `colimit` label of [Stacks, Tag 01PG] stated with the hypotheses of the Stacks
StacksFrontier/AlgebraicGeometry/ConfinedDevissage/Basic.lean	148	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.DevissageBounded	open Stacks.AlgebraicGeometry.DevissageBounded
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/AffineIdentification.lean	209	dropped	prefix of a left-out declaration	omit he in
StacksFrontier/AlgebraicGeometry/Constructions/DirectSumQuasiCompactSections.lean	154	dropped	prefix of a left-out declaration	omit [DecidableEq ι] in
StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjRatios.lean	277	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections	variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjRatios.lean	322	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.pow	variable (hf : f ∈ 𝒜 d) {W : Y.Opens}
StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjRatios.lean	325	dropped	names only removed variables: hW	include hW
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	63	dropped	open of left-out declarations only	open AlgebraicGeometry.Proj (degreeOpen)
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	149	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections	variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	219	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections	variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	233	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	251	rewritten	variable command, 2 binder(s) removed: names left-out Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.pow	variable (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d)
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	255	dropped	names only removed variables: hVf hVg	include hVf hVg
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	321	dropped	names only removed variables: hVg	omit hVg in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	413	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismsIntoProj	open Stacks.AlgebraicGeometry.MorphismsIntoProj
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean	454	dropped	prefix of a left-out declaration	omit [CommRing A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedRingFunctoriality.lean	134	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule T L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedTransport.lean	55	dropped	open of left-out declarations only	open Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator (pullSection_mulSections)
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedVeronese.lean	66	rewritten	open, left-out names taken out: homogeneousRatios_toFun_eq	open Stacks.AlgebraicGeometry.ProjChartCocycle (ratioOf homogeneousRatios_toFun_eq)
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedVeronese.lean	112	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule T L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedVeronese.lean	127	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule T L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedVeronese.lean	154	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule T L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedVeronese.lean	163	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule T L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedVeronese.lean	288	dropped	prefix of a left-out declaration	include hd in
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartSectionPullbackMul.lean	113	rewritten	open, left-out names taken out: unitPullback pullbackSectionHom_globalSection	open Stacks.PullbackUnitSection (unitPullback unitPullbackHom unitPullbackIso
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean	70	dropped	open of left-out declarations only	open AlgebraicGeometry.Proj (degreeOpen)
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean	71	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismsIntoProj	open Stacks.AlgebraicGeometry.MorphismsIntoProj
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean	72	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismToProjUniversal	open Stacks.AlgebraicGeometry.MorphismToProjUniversal
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean	74	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ProjSectionsUnique	open Stacks.AlgebraicGeometry.ProjSectionsUnique (Pair)
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean	201	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule Y L'] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean	222	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule Y L'] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleClassifyingMorphism.lean	272	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule Y L'] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleFunctorLaws.lean	69	dropped	open of left-out declarations only	open Stacks.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleFunctorLaws.lean	75	dropped	open of left-out declarations only	open Stacks.TensorSheafSpellingIso (pullbackIdIso pullbackCotensorator_id
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleFunctorLaws.lean	384	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismToProjUniversal	open Stacks.AlgebraicGeometry.MorphismToProjUniversal (unitorPow)
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	74	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismsIntoProj	open Stacks.AlgebraicGeometry.MorphismsIntoProj
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	75	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismToProjUniversal	open Stacks.AlgebraicGeometry.MorphismToProjUniversal
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	77	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ProjSectionsUnique	open Stacks.AlgebraicGeometry.ProjSectionsUnique (Pair eq_of_smul_restrict_eq)
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	130	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	142	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	180	dropped	prefix of a left-out declaration	omit [CommRing A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	215	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean	298	dropped	variable command, every binder removed: names left-out Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.toFun Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.unitGlobal	variable (ψ : VeroneseSections 𝒜 d L)
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleVeroneseRestrict.lean	72	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismToProjUniversal	open Stacks.AlgebraicGeometry.MorphismToProjUniversal (psiSection unitorPow)
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleVeroneseRestrict.lean	167	dropped	prefix of a left-out declaration	omit [CommRing A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleVeroneseRestrict.lean	245	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule Y L] in
StacksFrontier/AlgebraicGeometry/Crystalline/FrobeniusAlphaPCoverSmooth.lean	56	dropped	open of namespaces not in the extract: Stacks.Frobenius	open Stacks.Frobenius
StacksFrontier/AlgebraicGeometry/Crystalline/FrobeniusAlphaPCoverSmooth.lean	215	dropped	variable command, every binder removed: names left-out Crystalline.GlobalCrystallineSituation	variable (T : GlobalCrystallineSituation.{u})
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingDimensionDuality.lean	300	dropped	prefix of a left-out declaration	omit [IsProper f] in
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingTwistGenerationAlgClosed.lean	266	dropped	prefix of a left-out declaration	variable {S} in
StacksFrontier/AlgebraicGeometry/DerivedPushforward/Basic.lean	102	dropped	prefix of a left-out declaration	omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
StacksFrontier/AlgebraicGeometry/DerivedPushforward/Basic.lean	111	dropped	prefix of a left-out declaration	omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean	195	rewritten	variable command, 2 binder(s) removed: names left-out AlgebraicGeometry.BigZariskiSite AlgebraicGeometry.BigZariskiSite.Contains	variable (B : BigZariskiSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean	226	dropped	prefix of a left-out declaration	open Stacks.ModulesOnACategory.QuasiCoherentCohomology in
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean	249	dropped	prefix of a left-out declaration	open Stacks.ModulesOnACategory.QuasiCoherentCohomology in
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean	260	dropped	prefix of a left-out declaration	open Stacks.ModulesOnACategory.QuasiCoherentCohomology in
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean	278	rewritten	variable command, 2 binder(s) removed: names left-out AlgebraicGeometry.BigZariskiSite AlgebraicGeometry.BigZariskiSite.Contains	variable (B₀ : BigZariskiSite.{0}) (S₀ : Scheme.{0}) (hS₀ : B₀.Contains S₀)
StacksFrontier/AlgebraicGeometry/DerivedQCoh/Basic.lean	119	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] in
StacksFrontier/AlgebraicGeometry/DerivedQCoh/Basic.lean	127	dropped	prefix of a left-out declaration	omit [HasBinaryProducts C] in
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierWeilDivisor.lean	154	dropped	names left-out AlgebraicGeometry.PrimeDivisor AlgebraicGeometry.PrimeDivisor.idealSheaf AlgebraicGeometry.PrimeDivisor.integral AlgebraicGeometry.PrimeDivisor.mk AlgebraicGeometry.PrimeDivisor.support	/-- A prime divisor is determined by its underlying closed subset: the subscheme is integral,
StacksFrontier/AlgebraicGeometry/Divisors/EtaQuasicoherent.lean	68	dropped	open of namespaces not in the extract: Stacks.IdealTorsion.Eta	open Stacks.IdealTorsion.Eta (etaObj etaTerm idealPowerTerm)
StacksFrontier/AlgebraicGeometry/Divisors/FittingIdeals/Basic.lean	191	dropped	prefix of a left-out declaration	open Scheme.Modules in
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/RegularSections.lean	140	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/RegularSections.lean	154	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/AffineColimitReflexivePower.lean	69	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ReflexivePowers	open Stacks.AlgebraicGeometry.ReflexivePowers
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/AffineColimitReflexivePower.lean	82	dropped	names left-out AlgebraicGeometry.tilde_isCoherent_of_finite	attribute [local instance] AlgebraicGeometry.tilde_isCoherent_of_finite
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/AffineColimitReflexivePower.lean	94	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneTensorMonoid.lean	96	dropped	open of left-out declarations only	open Stacks.AlgebraicGeometry.ReflexiveModules (IsReflexive reflexiveHull dualSheaf unitModule
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneTensorMonoid.lean	98	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ReflexiveHull	open Stacks.AlgebraicGeometry.ReflexiveHull (CoherentModules CoherentReflexiveModules inclusion)
StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionCorrespondence.lean	179	dropped	prefix of a left-out declaration	omit [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionIntegral.lean	189	dropped	prefix of a left-out declaration	include L in
StacksFrontier/AlgebraicGeometry/Duality/AffineVanishing/DerivedBounds.lean	100	dropped	prefix of a left-out declaration	include F alpha in
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration.lean	207	dropped	prefix of a left-out declaration	omit [IsGrothendieckAbelian.{v} 𝒜] in
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QcqsCompactGeneration.lean	730	dropped	prefix of a left-out declaration	include hsq hcov in
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QuasiAffineQuasiCoherent.lean	270	dropped	prefix of a left-out declaration	include j in
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/SupportedCompactGeneration.lean	207	dropped	prefix of a left-out declaration	include hsq hcov in
StacksFrontier/AlgebraicGeometry/Duality/InvertibleTwistExt.lean	206	dropped	prefix of a left-out declaration	omit [IsInvertible X.presheaf X.ringCatSheaf.property L] in
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictUnit.lean	228	dropped	prefix of a left-out declaration	include hC₂ in
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictUnit.lean	419	dropped	prefix of a left-out declaration	open Stacks.Cohomology.PushforwardRestriction in
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictUnit.lean	445	dropped	prefix of a left-out declaration	open Stacks.Cohomology.PushforwardRestriction in
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictUnit.lean	461	dropped	prefix of a left-out declaration	open Stacks.Cohomology.PushforwardRestriction in
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportSheafHomComplex.lean	203	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportSheafHomComplex.lean	215	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/QcqsRightAdjoint.lean	156	dropped	prefix of a left-out declaration	omit [QuasiCompact f] [QuasiSeparated f] [CompactSpace ↥Y] in
StacksFrontier/AlgebraicGeometry/Etale/LiftAcrossClosedImmersion.lean	201	dropped	prefix of a left-out declaration	open AlgebraicGeometry in
StacksFrontier/AlgebraicGeometry/Etale/LiftAcrossClosedImmersion.lean	217	dropped	prefix of a left-out declaration	open AlgebraicGeometry in
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/SmallEtaleHigherDirectImageVanishing.lean	68	dropped	open of namespaces not in the extract: Stacks.Cohomology.HigherDirectImageOnACover	open Stacks.Cohomology.HigherDirectImageOnACover
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ClosedPointSupport/Basic.lean	89	rewritten	variable command, 2 binder(s) removed: names left-out AlgebraicGeometry.BigEtaleSite AlgebraicGeometry.BigEtaleSite.Contains	variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleDerivedSheafHomPullback.lean	135	rewritten	variable command, 2 binder(s) removed: names left-out AlgebraicGeometry.BigEtaleSite AlgebraicGeometry.BigEtaleSite.Contains	variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleDerivedSheafHomPullback.lean	164	dropped	variable command, every binder removed: names left-out AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf	variable [PreservesFiniteLimits (associatedModuleOfSheaf B S hS)]
StacksFrontier/AlgebraicGeometry/EtaleCohomology/StalkEquivalence/FieldFiber.lean	56	dropped	names left-out GeometricPoint.residueFieldAlgebra	attribute [local instance] GeometricPoint.residueFieldAlgebra
StacksFrontier/AlgebraicGeometry/EtaleCohomology/StalkEquivalence/FieldFiber.lean	94	rewritten	variable command, 3 binder(s) removed: names left-out AlgebraicGeometry.BigEtaleSite AlgebraicGeometry.BigEtaleSite.Contains AlgebraicGeometry.GeometricPoint	variable (B : BigEtaleSite.{u}) (K : Type u) [Field K] (hK : B.Contains (Spec (.of K)))
StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/KernelGlue.lean	83	dropped	prefix of a left-out declaration	attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/KernelGlue.lean	177	dropped	prefix of a left-out declaration	attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/Locality.lean	58	rewritten	attribute command, left-out names taken out: enoughInjectivesModules	attribute [local instance] abelianModules enoughInjectivesModules
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/MayerVietoris.lean	57	rewritten	attribute command, left-out names taken out: enoughInjectivesModules	attribute [local instance] abelianModules enoughInjectivesModules
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/FiniteLocallyFreeCanonical.lean	747	dropped	prefix of a left-out declaration	omit [Stacks.Morphisms.IsFiniteLocallyFree q] in
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Existence.lean	836	dropped	names left-out DevissageChart.etale_g DevissageChart.locallyOfFiniteType_h DevissageChart.quasicoherent DevissageChart.finiteType	attribute [instance] DevissageChart.etale_g DevissageChart.locallyOfFiniteType_h
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeAtGenericPoints.lean	100	dropped	names left-out smooth isQuasicoherent isFiniteType	attribute [instance] smooth isQuasicoherent isFiniteType
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankLocus.lean	157	rewritten	variable command, 1 binder(s) removed: names left-out AlgebraicGeometry.FreeAtGenericPointsSituation	variable (D : FreeAtGenericPointsSituation.{u}) (p : ℕ)
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/MonoAfterBaseChange.lean	498	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/AlgebraicGeometry/Flatness/ThickeningBaseChange.lean	70	rewritten	open of namespaces not in the extract: Stacks.Thickenings	open AlgebraicGeometry CategoryTheory IsLocalRing Stacks.Thickenings
StacksFrontier/AlgebraicGeometry/Flatness/ThickeningBaseChange.lean	71	dropped	open of namespaces not in the extract: Stacks.Thickenings	open Stacks.Thickenings
StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicInverseSystem/IdealPowers.lean	83	rewritten	attribute command, left-out names taken out: sectionsModuleRingCatSheaf	attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf
StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicInverseSystem/IdealPowers.lean	130	dropped	variable command, every binder removed: names left-out Stacks.Algebraization.AdicInverseSystem	variable (S : AdicInverseSystem.{u})
StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicInverseSystem/Sections.lean	85	rewritten	attribute command, left-out names taken out: sectionsModuleRingCatSheaf	attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf
StacksFrontier/AlgebraicGeometry/FormalGeometry/AlgebraizeAffine.lean	179	dropped	names left-out Stacks.Coherent.isLocallyNoetherian_of_isNoetherianRing_top	attribute [local instance] Stacks.Coherent.isLocallyNoetherian_of_isNoetherianRing_top
StacksFrontier/AlgebraicGeometry/FormalGeometry/AlgebraizeAffine.lean	188	rewritten	attribute command, left-out names taken out: sectionsModuleΓPresheaf sectionsModuleΓSheafPresheaf sectionsModuleΓSheafVal	attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/AffineComparison.lean	83	rewritten	attribute command, left-out names taken out: Stacks.Algebraization.sectionsModuleRingCatSheaf	attribute [local instance] Stacks.Algebraization.sectionsModuleΓ
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/SectionsComplete.lean	549	dropped	prefix of a left-out declaration	omit [IsClosedImmersion i] [Gc.obj.IsQuasicoherent] in
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/SectionsComplete.lean	658	dropped	prefix of a left-out declaration	omit [IsClosedImmersion i] [Gc.obj.IsQuasicoherent] in
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/SectionsComplete.lean	677	dropped	prefix of a left-out declaration	omit [IsClosedImmersion i] [Gc.obj.IsQuasicoherent] in
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/InternalHom.lean	97	rewritten	attribute command, left-out names taken out: sectionsModuleΓPresheaf sectionsModuleΓSheafPresheaf sectionsModuleΓSheafVal	attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/InternalHom.lean	222	dropped	prefix of a left-out declaration	omit [IsLocallyNoetherian X] in
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/IntegralTransformQcoh/Basic.lean	147	dropped	names left-out quasicoherentIntegralTransformData	attribute [local irreducible] quasicoherentIntegralTransformData
StacksFrontier/AlgebraicGeometry/FundamentalGroup/AlgebraicClosureBaseChange.lean	62	rewritten	open of namespaces not in the extract: Stacks.FundamentalGroup	open CategoryTheory CategoryTheory.Limits Stacks.FundamentalGroup
StacksFrontier/AlgebraicGeometry/GlueingNearClosedPoints/Germ.lean	1489	dropped	variable command, every binder removed: names left-out AlgebraicGeometry.CompatibleRelativeGluingData	variable (D : AlgebraicGeometry.CompatibleRelativeGluingData.{u})
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Basic.lean	414	rewritten	attribute command, left-out names taken out: Stacks.SheafOfModules.symmetricCategory	attribute [local instance] Stacks.SheafOfModules.monoidalCategory
StacksFrontier/AlgebraicGeometry/GradedSectionRing/CoherentNormalisation.lean	119	rewritten	attribute command, left-out names taken out: Stacks.SheafOfModules.symmetricCategory	attribute [local instance] Stacks.SheafOfModules.monoidalCategory
StacksFrontier/AlgebraicGeometry/GradedSectionRing/CoherentSectionMul.lean	105	rewritten	attribute command, left-out names taken out: symmetricCategory	attribute [local instance] monoidalCategory braidedCategory symmetricCategory
StacksFrontier/AlgebraicGeometry/GradedSectionRing/NatPowerSystem.lean	181	rewritten	attribute command, left-out names taken out: Stacks.SheafOfModules.symmetricCategory	attribute [local instance] Stacks.SheafOfModules.monoidalCategory
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Preadditive.lean	68	dropped	prefix of a left-out declaration	include L hι c in
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Preadditive.lean	75	dropped	prefix of a left-out declaration	include L hι c in
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Preadditive.lean	82	dropped	prefix of a left-out declaration	include L hι c in
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Preadditive.lean	137	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Preadditive.lean	142	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
StacksFrontier/AlgebraicGeometry/Groupoids/FittingIdealSheaf.lean	123	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/AlgebraicGeometry/Groupoids/FittingIdealSheaf.lean	147	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/AlgebraicGeometry/Groupoids/FittingIdealSheaf.lean	177	dropped	prefix of a left-out declaration	open Opposite in
StacksFrontier/AlgebraicGeometry/Groupoids/FittingIdealSheaf.lean	234	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/AlgebraicGeometry/IdealPowerHomColimit/Restriction.lean	70	dropped	open of namespaces not in the extract: Stacks.LocalCohomology	open Stacks.LocalCohomology
StacksFrontier/AlgebraicGeometry/IntegralReduction/Transport.lean	49	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.IdealPowerHomColimit	open Stacks.AlgebraicGeometry.IdealPowerHomColimit
StacksFrontier/AlgebraicGeometry/Intersection/Projections/OffDiagonalIncidenceVariety.lean	197	dropped	prefix of a left-out declaration	omit [FiniteDimensional k V] [Nontrivial V] in
StacksFrontier/AlgebraicGeometry/Intersection/Projections/OffDiagonalIncidenceVariety.lean	204	dropped	prefix of a left-out declaration	omit [FiniteDimensional k V] [Nontrivial V] in
StacksFrontier/AlgebraicGeometry/Intersection/Projections/OffDiagonalIncidenceVariety.lean	259	dropped	prefix of a left-out declaration	omit [FiniteDimensional k V] [Nontrivial V] in
StacksFrontier/AlgebraicGeometry/Intersection/Projections/OffDiagonalIncidenceVariety.lean	269	dropped	prefix of a left-out declaration	omit [FiniteDimensional k V] [Nontrivial V] in
StacksFrontier/AlgebraicGeometry/Intersection/Projections/OffDiagonalIncidenceVariety.lean	277	dropped	prefix of a left-out declaration	omit [FiniteDimensional k V] [Nontrivial V] in
StacksFrontier/AlgebraicGeometry/Intersection/ProperIntersections/PreimageDimension.lean	458	dropped	names left-out Stacks.Conormal.conormalSheafStalkModule Stacks.Conormal.stalkMapAlgebra Stacks.Conormal.cotangentStalkModule	attribute [local instance] Stacks.Conormal.conormalSheafStalkModule
StacksFrontier/AlgebraicGeometry/InvertibleLocallyFree/Basic.lean	190	dropped	prefix of a left-out declaration	include hO in
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/SectionGenerator.lean	270	dropped	prefix of a left-out declaration	variable (L) in
StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/Coproduct.lean	114	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.DevissageBounded	open Stacks.AlgebraicGeometry.DevissageBounded
StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/Filtration.lean	78	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.DevissageBounded	open Stacks.AlgebraicGeometry.DevissageBounded
StacksFrontier/AlgebraicGeometry/LimitApproxChain/StageIndex.lean	157	dropped	open of namespaces not in the extract: Stacks.FiniteTypeOpenModel	open Stacks.FiniteTypeOpenModel (IsOpenModel exists_openModel)
StacksFrontier/AlgebraicGeometry/LimitApproxClose/CompatibleFamily.lean	132	dropped	prefix of a left-out declaration	include hc in
StacksFrontier/AlgebraicGeometry/Limits/FlatImageSystem.lean	958	dropped	prefix of a left-out declaration	omit [FinallySmall.{u} I] in
StacksFrontier/AlgebraicGeometry/Limits/FlatImageSystem.lean	978	dropped	prefix of a left-out declaration	omit [FinallySmall.{u} I] in
StacksFrontier/AlgebraicGeometry/Limits/FlatImageSystem.lean	1003	dropped	prefix of a left-out declaration	omit [FinallySmall.{u} I] in
StacksFrontier/AlgebraicGeometry/LocalCohomology/PushforwardCoherence/FirstLocalCohomologyFiniteness.lean	112	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.CodimensionOneObstruction	open Stacks.AlgebraicGeometry.CodimensionOneObstruction
StacksFrontier/AlgebraicGeometry/MayerVietorisHgroup/Basic.lean	185	dropped	prefix of a left-out declaration	omit [P.Additive] in
StacksFrontier/AlgebraicGeometry/MayerVietorisHgroup/Basic.lean	488	dropped	prefix of a left-out declaration	omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
StacksFrontier/AlgebraicGeometry/Meromorphic/IdealTimesModule.lean	111	dropped	prefix of a left-out declaration	open Scheme.Modules in
StacksFrontier/AlgebraicGeometry/ModuleLimits/Basic.lean	89	dropped	prefix of a left-out declaration	include hc in
StacksFrontier/AlgebraicGeometry/ModuleLimits/Basic.lean	142	dropped	prefix of a left-out declaration	include hc in
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalAffine.lean	87	rewritten	open of namespaces not in the extract: Stacks.ModuleCat	open Stacks.ModuleCat Stacks.AlgebraicGeometry.SectionsBaseChange
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalAffine.lean	88	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.PicardBaseChange	open Stacks.AlgebraicGeometry.PicardBaseChange (appLE_top_top)
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalAffine.lean	267	dropped	prefix of a left-out declaration	include hpi in
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalAffine.lean	268	dropped	prefix of a left-out declaration	omit [IsAffine W] [IsAffine Z] [IsAffine X] in
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalAffine.lean	278	dropped	prefix of a left-out declaration	include hpi in
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalAffine.lean	329	dropped	prefix of a left-out declaration	include hpi in
StacksFrontier/AlgebraicGeometry/ModuleLimits/EventualMapEq.lean	211	rewritten	open of namespaces not in the extract: CategoryTheory.Functor.FullImage	open CategoryTheory.Functor CategoryTheory.Functor.FullImage
StacksFrontier/AlgebraicGeometry/ModuleLimits/EventualMapEq.lean	216	dropped	prefix of a left-out declaration	include c in
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentGlue.lean	222	dropped	prefix of a left-out declaration	include hpi hR in
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentGlue.lean	288	dropped	prefix of a left-out declaration	include hpi hres hW₂ in
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentGlue.lean	367	dropped	prefix of a left-out declaration	include hR hW₂ hW₀' in
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentGlue.lean	414	dropped	prefix of a left-out declaration	include hpi in
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentRefine.lean	324	rewritten	open of namespaces not in the extract: CategoryTheory.Functor.FullImage	open CategoryTheory.Functor CategoryTheory.Functor.FullImage
StacksFrontier/AlgebraicGeometry/Modules/RestrictLocality.lean	148	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.CoherentTFAE in
StacksFrontier/AlgebraicGeometry/Modules/RestrictLocality.lean	157	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.CoherentTFAE in
StacksFrontier/AlgebraicGeometry/Modules/RestrictLocality.lean	206	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.CoherentTFAE in
StacksFrontier/AlgebraicGeometry/Modules/RestrictLocality.lean	225	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.CoherentTFAE in
StacksFrontier/AlgebraicGeometry/Modules/SpecFieldDerivedPullback.lean	112	dropped	prefix of a left-out declaration	include hR hS in
StacksFrontier/AlgebraicGeometry/Modules/SpecFieldDerivedPullback.lean	124	dropped	prefix of a left-out declaration	include hR hS in
StacksFrontier/AlgebraicGeometry/Modules/SpecFieldDerivedPullback.lean	137	dropped	prefix of a left-out declaration	include hR hS in
StacksFrontier/AlgebraicGeometry/Modules/SupportedSections.lean	51	dropped	open of namespaces not in the extract: AlgebraicGeometry.SheafOfModules	open AlgebraicGeometry.SheafOfModules (supportedSections)
StacksFrontier/AlgebraicGeometry/Modules/TildeKFlat.lean	171	dropped	names left-out module_specStructureStalk_stalkObj	attribute [local instance] module_specStructureStalk_stalkObj
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/ConnectedFibresOverField.lean	87	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.ProperGeomConnected in
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FibreStalk.lean	91	dropped	names left-out FlatMorphismWithCohenMacaulaySource.sourceLocallyNoetherian FlatMorphismWithCohenMacaulaySource.targetLocallyNoetherian FlatMorphismWithCohenMacaulaySource.flat	attribute [instance]
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniAffineSpaceChart.lean	101	dropped	prefix of a left-out declaration	variable (n) in
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniAffineSpaceChart.lean	153	dropped	prefix of a left-out declaration	variable (n) in
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniCommonZeroSet.lean	150	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Bertini.FamilyDivisors.restrictedModule	variable {D} {U : D.X.Opens}
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniCommonZeroSet.lean	220	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Bertini.FamilyDivisors.restrictedModule	variable {D} {U : D.X.Opens}
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/Defs.lean	93	dropped	names left-out RelativeFinitePresentationExactSequenceSituation.locallyOfFiniteType RelativeFinitePresentationExactSequenceSituation.leftQuasicoherent RelativeFinitePresentationExactSequenceSituation.middleQuasicoherent RelativeFinitePresentationExactSequenceSituation.rightQuasicoherent	attribute [instance]
StacksFrontier/AlgebraicGeometry/NonvanishingSpelling/Trivialize.lean	97	dropped	prefix of a left-out declaration	omit [Stacks.Ample.IsInvertibleModule X M] in
StacksFrontier/AlgebraicGeometry/NormalExtension/Basic.lean	80	dropped	prefix of a left-out declaration	omit [IsIntegral X] in
StacksFrontier/AlgebraicGeometry/Normalization/BaseChangeToCompletion.lean	152	rewritten	attribute command, left-out names taken out: restrictScalarsAlgebra	attribute [local instance] restrictScalarsCommRing restrictScalarsAlgebra
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeRestriction.lean	95	dropped	open of namespaces not in the extract: AlgebraicGeometry.BaseChangeTorAmplitude	open AlgebraicGeometry.BaseChangeTorAmplitude
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/AugmentationInvertedByDerivedFunctor.lean	107	dropped	open of namespaces not in the extract: Stacks.Perfect.ExtendedAlternatingCech	open Stacks.Perfect.ExtendedAlternatingCech
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/AugmentationInvertedByDerivedFunctor.lean	472	dropped	prefix of a left-out declaration	include H α in
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/AugmentationInvertedByDerivedFunctor.lean	520	dropped	prefix of a left-out declaration	include H α in
StacksFrontier/AlgebraicGeometry/Perfect/VectorBundleKGroup.lean	320	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/AlgebraicGeometry/PicardBaseChange/Injectivity.lean	220	dropped	prefix of a left-out declaration	variable (X) in
StacksFrontier/AlgebraicGeometry/PicardBaseChange/Injectivity.lean	288	dropped	prefix of a left-out declaration	variable (X) in
StacksFrontier/AlgebraicGeometry/PicardBaseChange/Injectivity.lean	303	dropped	prefix of a left-out declaration	variable (X) in
StacksFrontier/AlgebraicGeometry/PicardBaseChange/MulIsomorphism.lean	114	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.PicardBaseChange	open Stacks.AlgebraicGeometry.PicardBaseChange
StacksFrontier/AlgebraicGeometry/PicardGroup/Basic.lean	291	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
StacksFrontier/AlgebraicGeometry/PicardGroup/Basic.lean	297	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
StacksFrontier/AlgebraicGeometry/PicardGroup/Basic.lean	307	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
StacksFrontier/AlgebraicGeometry/ProductFamilyTwist/Basic.lean	495	dropped	example	/-- **The hypotheses of Tag 01VS, in its own binder order, and the four named inputs last.**
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/Basic.lean	151	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.AlgebraicGeometry.ProjRepresentsF1.TensorAlgebras	variable {S : Scheme.{u}} (A : SheafGradedAlgebra.{u} S) (TA : TensorAlgebras.{u})
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/TwistPowers.lean	149	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/TwistPowers.lean	197	rewritten	variable command, 2 binder(s) removed: names left-out Stacks.AlgebraicGeometry.ProjRepresentsF1.TensorAlgebras Stacks.AlgebraicGeometry.RelativeProjTwists.TwistData	variable {S : Scheme.{u}} {A : SheafGradedAlgebra.{u} S} (TA : TensorAlgebras.{u})
StacksFrontier/AlgebraicGeometry/ProjShared/MapDomain.lean	225	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
StacksFrontier/AlgebraicGeometry/ProjSheafFunctoriality/Basic.lean	284	dropped	prefix of a left-out declaration	omit [Decomposition 𝒨] in
StacksFrontier/AlgebraicGeometry/ProjSheafFunctoriality/Basic.lean	296	dropped	prefix of a left-out declaration	omit [Decomposition 𝒨] [Decomposition 𝒩] in
StacksFrontier/AlgebraicGeometry/ProjTwistChain/MY.lean	300	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
StacksFrontier/AlgebraicGeometry/ProjTwistChain/MY.lean	312	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
StacksFrontier/AlgebraicGeometry/ProjTwistChain/MY.lean	332	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
StacksFrontier/AlgebraicGeometry/ProjTwistCompare/Twist.lean	154	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
StacksFrontier/AlgebraicGeometry/ProjTwistDegreeOneCover/Basic.lean	104	dropped	open of left-out declarations only	open Stacks.GradedModule (shiftedGrading)
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/CechWeightSplitting.lean	129	dropped	open of namespaces not in the extract: Stacks.PartialLaurent	open Stacks.PartialLaurent
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/ModelComparison.lean	424	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation in
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/ModelComparison.lean	440	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation in
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/WeightSplittingNaturality.lean	77	dropped	open of namespaces not in the extract: Stacks.PartialLaurent	open Stacks.PartialLaurent
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CoherentSerreVanishing.lean	67	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ProjSerreDevissage	open Stacks.AlgebraicGeometry.ProjSerreDevissage
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CoherentSerreVanishing.lean	68	dropped	open of left-out declarations only	open Stacks.AlgebraicGeometry.ProjTwistPowers
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/HypersurfaceCohomology.lean	114	dropped	open of left-out declarations only	open Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover (twistMultiplicationIso)
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Dimension/Basic.lean	193	dropped	prefix of a left-out declaration	omit [Finite σ] in
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/HyperplaneIsProjectiveSpace.lean	137	dropped	prefix of a left-out declaration	omit [GradedRing 𝒮] in
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/BundleTwistVanishing.lean	111	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedApproximation.lean	93	rewritten	attribute command, left-out names taken out: overFunctor_additive	attribute [local instance] overFunctor_preservesZeroMorphisms overFunctor_additive
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TransportAlongIso.lean	85	dropped	open of namespaces not in the extract: AlgebraicGeometry.BaseChangeTorAmplitude	open AlgebraicGeometry.BaseChangeTorAmplitude
StacksFrontier/AlgebraicGeometry/PullbackTensor/Basic.lean	554	dropped	prefix of a left-out declaration	include hf in
StacksFrontier/AlgebraicGeometry/PullbackTensor/Basic.lean	562	dropped	prefix of a left-out declaration	include hf in
StacksFrontier/AlgebraicGeometry/PullbackTensor/Basic.lean	576	dropped	prefix of a left-out declaration	include hf in
StacksFrontier/AlgebraicGeometry/PullbackTensorIso/PullbackStalkTensor.lean	106	dropped	names left-out commStalkModule	attribute [local instance] commStalkModule
StacksFrontier/AlgebraicGeometry/PuncturedSpectrumPicard/PuncturedSpectrumFirstHalf.lean	82	dropped	open of left-out declarations only	open Stacks.Thickenings (nthOrderInfinitesimalNeighbourhood nthOrderZeroIso globalRestrict)
StacksFrontier/AlgebraicGeometry/PuncturedSpectrumPicard/PuncturedSpectrumFirstHalf.lean	83	dropped	open of left-out declarations only	open Stacks.LocalCohomology
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Extend/IdealAnnihilatorQuasicoherent.lean	98	dropped	prefix of a left-out declaration	omit [Mono i] in
StacksFrontier/AlgebraicGeometry/Reflexive/ExtensionChain/Depth.lean	78	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ReflexiveModules	open Stacks.AlgebraicGeometry.ReflexiveModules
StacksFrontier/AlgebraicGeometry/ReflexiveExtensionGate/Basic.lean	73	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ReflexiveModules	open Stacks.AlgebraicGeometry.ReflexiveModules
StacksFrontier/AlgebraicGeometry/ReflexiveExtensionGate/Basic.lean	74	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ReflexiveHull	open Stacks.AlgebraicGeometry.ReflexiveHull
StacksFrontier/AlgebraicGeometry/RelativeAmpleComposition/Basic.lean	333	dropped	example	/-- **Stacks Tag 0C4L**, in the statement's binder order, with the one extra binder `[IsAffine S]`.
StacksFrontier/AlgebraicGeometry/RelativeAmpleComposition/Basic.lean	341	dropped	example	/-- **Stacks Tag 0C4K**, in the statement's binder order, with the two extra binders `[IsAffine S]`
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Degreewise.lean	67	dropped	prefix of a left-out declaration	omit [AddSubgroupClass τ B] [GradedRing ℬ] in
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Fibre.lean	59	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
StacksFrontier/AlgebraicGeometry/RelativeProjFiniteType/Basic.lean	141	dropped	prefix of a left-out declaration	include A in
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/GradedPieces.lean	117	dropped	prefix of a left-out declaration	include A in
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/GradedPieces.lean	129	dropped	prefix of a left-out declaration	include A in
StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ThetaChartDatum.lean	89	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ProjChartGradedTheta	open Stacks.AlgebraicGeometry.ProjChartGradedTheta (twistM)
StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ThetaChartDatum.lean	90	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ProjChartGradedThetaBuild	open Stacks.AlgebraicGeometry.ProjChartGradedThetaBuild (theta laurentRestrict)
StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ThetaChartDatum.lean	91	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ProjChartIntPullbackMul	open Stacks.AlgebraicGeometry.ProjChartIntPullbackMul (intPullIso)
StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ThetaChartDatum.lean	95	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.Tag07ZGTwist	open Stacks.AlgebraicGeometry.Tag07ZGTwist (relativeTwist chartTwistIso)
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Basic.lean	169	dropped	names left-out modulesAbelian modulesHasCoproducts	attribute [local instance] modulesAbelian modulesHasCoproducts
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Basic.lean	273	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting	variable {T S : Scheme.{u}} {f : T ⟶ S}
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentIdentity.lean	68	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr	open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionFunctor.lean	98	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr	open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionFunctor.lean	100	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition	open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionFunctor.lean	101	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr	open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr
StacksFrontier/AlgebraicGeometry/RelativeProjTwistQcoh/Basic.lean	106	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/RelativeSpecRepresentability/Basic.lean	328	dropped	prefix of a left-out declaration	omit [A.IsQuasicoherent] [IsAffine X] in
StacksFrontier/AlgebraicGeometry/RelativeTorAmplitudeAffine.lean	513	dropped	open of left-out declarations only	open Stacks.SheafOfModules.DerivedTensorProduct
StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Basic.lean	94	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Criterion.lean	123	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Criterion.lean	263	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ' R'] [GradedRing ℬ] in
StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Criterion.lean	274	dropped	prefix of a left-out declaration	omit [AddSubgroupClass σ' R'] [GradedRing ℬ] in
StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/Basic.lean	175	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/DegreeOne.lean	95	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFrobeniusSheafMap.lean	153	dropped	prefix of a left-out declaration	omit [Fact p.Prime] [CharP X.functionField p] in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/DominateByNormalizedBlowUps/Basic.lean	1509	dropped	prefix of a left-out declaration	open IsLocalRing in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/DominateByNormalizedBlowUps/Basic.lean	1602	dropped	prefix of a left-out declaration	open IsLocalRing in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CaseTwoInvariant.lean	146	dropped	prefix of a left-out declaration	omit [IsLocalRing B] in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/GradedDimensions.lean	331	dropped	prefix of a left-out declaration	omit [IsProper (exceptionalDivisorToCentre (Stacks.Blowup.residuePoint S.A))] in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/GradedDimensions.lean	347	dropped	prefix of a left-out declaration	omit [IsProper (exceptionalDivisorToCentre (Stacks.Blowup.residuePoint S.A))] in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/DualizingPullback.lean	135	rewritten	variable command, 1 binder(s) removed: names left-out AlgebraicGeometry.RationalSingularitySituation.DualizingTraceSequence	variable (ωA : ModuleCat.{u} S.A)
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalCurve.lean	524	dropped	prefix of a left-out declaration	open Stacks.Blowup in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedBlowUpRationalSingularity.lean	178	dropped	prefix of a left-out declaration	open GlueingNearPoint in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingExistence.lean	430	dropped	prefix of a left-out declaration	omit [IsLocallyNoetherian S.X] in
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingExistence.lean	539	dropped	prefix of a left-out declaration	omit [IsLocallyNoetherian S.X] in
StacksFrontier/AlgebraicGeometry/SchemeModulesSpelling/Basic.lean	225	dropped	names left-out Stacks.SheafOfModules.tensorRightEquiv	attribute [local instance] Stacks.SheafOfModules.tensorRightEquiv
StacksFrontier/AlgebraicGeometry/SectionExtension/Multiplication.lean	86	rewritten	attribute command, left-out names taken out: Stacks.SheafOfModules.monoidalPreadditive	attribute [local instance] Stacks.SheafOfModules.monoidalCategory
StacksFrontier/AlgebraicGeometry/SectionExtension/Multiplication.lean	154	dropped	notation, names left-out tensorPowerModule'	local notation "Lpow[" n "]" => tensorPowerModule' L ((n : ℕ) : ℤ)
StacksFrontier/AlgebraicGeometry/SectionProduct/Basic.lean	318	rewritten	attribute command, left-out names taken out: Stacks.SectionRingGeometric.schemeSectionCommRing	attribute [local instance] Stacks.SectionRingGeometric.schemePreadditive
StacksFrontier/AlgebraicGeometry/SectionProduct/PullbackUnitSection.lean	75	rewritten	open, left-out names taken out: unitOne	open Stacks.SectionRingGeometric (unitComparison unitModule unitOne)
StacksFrontier/AlgebraicGeometry/SectionRingGeometric/Basic.lean	411	rewritten	attribute command, left-out names taken out: presheafMonoidalPreadditiveStructure	attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
StacksFrontier/AlgebraicGeometry/SectionRingGeometric/Basic.lean	459	rewritten	attribute command, left-out names taken out: presheafMonoidalPreadditiveStructure	attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
StacksFrontier/AlgebraicGeometry/SectionRingGeometric/GlobalSections.lean	187	rewritten	attribute command, left-out names taken out: presheafMonoidalPreadditiveStructure	attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
StacksFrontier/AlgebraicGeometry/SectionsIso/Descent.lean	290	dropped	example	/-- The degree-zero case of [Stacks, Tag 0CKW] for the structure sheaf, with the hypotheses
StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreCharts.lean	216	dropped	prefix of a left-out declaration	open Stacks.RingTheory.SegreProduct in
StacksFrontier/AlgebraicGeometry/SegreGlue/Glue.lean	357	dropped	prefix of a left-out declaration	omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)] in
StacksFrontier/AlgebraicGeometry/SegreGlue/Glue.lean	372	dropped	prefix of a left-out declaration	omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)] in
StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/LongExactSequence.lean	187	dropped	example	/-- **Cross-check against an independently proved theorem.**
StacksFrontier/AlgebraicGeometry/SheafInternalHom/Basic.lean	345	dropped	names left-out monoidalClosed	attribute [local instance] monoidalClosed
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/AffineChartSections.lean	170	dropped	prefix of a left-out declaration	include hV in
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/AffineChartSections.lean	177	dropped	prefix of a left-out declaration	include hV in
StacksFrontier/AlgebraicGeometry/SheafifyStalk/Basic.lean	251	dropped	names left-out isRightAdjoint_presheafOfModules_pushforward	attribute [local instance] isRightAdjoint_presheafOfModules_pushforward
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	785	dropped	prefix of a left-out declaration	omit [IsNoetherianRing A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	829	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	867	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	892	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	903	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1007	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1023	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1031	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1043	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1072	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1084	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1091	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1099	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1134	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1174	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1203	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1245	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1259	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1310	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1326	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1371	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1398	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1469	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	1489	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] [IsLocalRing R] [IsNoetherianRing A] [IsNoetherianRing P] [Algebra P A] in
StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean	2112	dropped	names left-out FinFSPresentation.commRing FinFSPresentation.algRP FinFSPresentation.algPA FinFSPresentation.tower FinFSPresentation.fs FinFSPresentation.free FinFSPresentation.fin FinFSPresentation.noeth	attribute [instance] FinFSPresentation.commRing FinFSPresentation.algRP
StacksFrontier/AlgebraicGeometry/Spaces/ProetaleComparison.lean	201	dropped	names left-out Scheme.etaleToProetale_isContinuous	attribute [instance] Scheme.etaleToProetale_isContinuous
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	303	dropped	names left-out pointTopology	attribute [local instance] pointTopology
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	374	dropped	prefix of a left-out declaration	include hs in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	383	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	390	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	444	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	546	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	582	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	593	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	628	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	663	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	718	dropped	prefix of a left-out declaration	include hs in
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean	784	dropped	prefix of a left-out declaration	include hs he in
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/SectionUniverseLiftColimits.lean	164	dropped	prefix of a left-out declaration	omit [J.WEqualsLocallyBijective AddCommGrpCat.{max t m}]
StacksFrontier/AlgebraicGeometry/SystemUniqueness/Basic.lean	229	dropped	prefix of a left-out declaration	include G in
StacksFrontier/AlgebraicGeometry/SystemUniqueness/Basic.lean	234	dropped	prefix of a left-out declaration	include G in
StacksFrontier/AlgebraicGeometry/SystemUniqueness/Basic.lean	238	dropped	prefix of a left-out declaration	include G in
StacksFrontier/AlgebraicGeometry/SystemUniqueness/Basic.lean	391	dropped	example	example {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
StacksFrontier/AlgebraicGeometry/TensorPowerDivision/IntegerLaurent.lean	45	rewritten	open, left-out names taken out: monoidalMulIso	open Stacks.SheafOfModules.TensorPower (tensorPower mulBilinear mulBilinear_app monoidalMulIso
StacksFrontier/AlgebraicGeometry/TensorPowers/Basic.lean	299	rewritten	attribute command, left-out names taken out: Stacks.SheafInternalHom.monoidalClosed	attribute [local instance] Stacks.SheafInternalHom.monoidalCategory
StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Basic.lean	101	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Basic.lean	123	dropped	names left-out sheafifyMonoidal	attribute [local instance] sheafifyMonoidal
StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Basic.lean	135	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWatts.lean	242	dropped	prefix of a left-out declaration	omit [G.Additive] [H.Additive] in
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWatts.lean	397	dropped	prefix of a left-out declaration	omit [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F] in
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SituationProjective.lean	226	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
StacksFrontier/AlgebraicGeometry/Topologies/Etale.lean	293	dropped	variable command, every binder removed: names left-out AlgebraicGeometry.StacksBigEtaleSite	variable (B : StacksBigEtaleSite.{u})
StacksFrontier/AlgebraicGeometry/Topologies/ModuleTypesOnSite.lean	433	dropped	names left-out IsCoherentOnSite.isFiniteType	attribute [instance] IsCoherentOnSite.isFiniteType
StacksFrontier/AlgebraicGeometry/TorsionQuasicoherent/Basic.lean	71	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.TorsionSubsheaf	open Stacks.AlgebraicGeometry.TorsionSubsheaf
StacksFrontier/AlgebraicGeometry/TotalDirectImage/DerivedUpperBound.lean	360	dropped	prefix of a left-out declaration	include F alpha hRF in
StacksFrontier/AlgebraicGeometry/TotalDirectImage/QuasiCoherentDirectImage.lean	119	dropped	prefix of a left-out declaration	omit [R.CommShift ℤ] [R.IsTriangulated] in
StacksFrontier/AlgebraicGeometry/TotalDirectImage/QuasiCoherentDirectImage.lean	120	dropped	prefix of a left-out declaration	include hPiso hQ hSingle in
StacksFrontier/AlgebraicGeometry/TotalDirectImage/QuasiCoherentDirectImage.lean	140	dropped	prefix of a left-out declaration	include hPiso hPzero hQ hSingle in
StacksFrontier/AlgebraicGeometry/TotalDirectImage/QuasiCoherentDirectImage.lean	189	dropped	prefix of a left-out declaration	include hPiso hPzero hQ hSingle in
StacksFrontier/AlgebraicGeometry/TotalDirectImage/QuasiCoherentDirectImage.lean	234	dropped	prefix of a left-out declaration	include hPiso hPzero hQ hSingle in
StacksFrontier/AlgebraicGeometry/TwistRigidity/Chart.lean	74	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/TwistRigidity/Chart.lean	132	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.AlgebraicGeometry.RelativeProjTwists.SchemeGradedAlgebra	variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}
StacksFrontier/AlgebraicGeometry/TwistRigidity/Pointwise.lean	51	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/TwistRigidityDegreeOne/Basic.lean	126	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.RelativeProjTwists	open Stacks.AlgebraicGeometry.RelativeProjTwists
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/OverFieldAction.lean	86	rewritten	open of namespaces not in the extract: Stacks.SheafOfModules.TwistAction Stacks.TwistActionLinear	open Stacks.Cohomology Stacks.SheafOfModules Stacks.SheafOfModules.TwistAction
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/OverFieldAction.lean	251	dropped	names left-out Stacks.SheafOfModules.tensorRightEquiv	attribute [local instance] Stacks.SheafOfModules.tensorRightEquiv
StacksFrontier/AlgebraicGeometry/TwistedSheaf/EmbeddedPointStep.lean	308	dropped	prefix of a left-out declaration	open Stacks.AlgebraicGeometry.CoherentSubquotients in
StacksFrontier/AlgebraicGeometry/Variety/Curve/SectionDegree.lean	102	dropped	open of left-out declarations only	open Stacks.AlgebraicGeometry.ComponentDegrees
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialNumerical.lean	276	dropped	names left-out isCoherent_projectiveTwist	attribute [local instance] isCoherent_projectiveTwist
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean	86	rewritten	open, left-out names taken out: tensorPowerCoherence	open Stacks.SheafOfModules.Invertible
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean	273	dropped	prefix of a left-out declaration	include hdim hL in
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean	286	dropped	prefix of a left-out declaration	include hdim in
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean	341	dropped	prefix of a left-out declaration	include hdim in
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean	375	dropped	prefix of a left-out declaration	include hdim hL in
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean	459	dropped	prefix of a left-out declaration	include hdim hL in
StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/Basic.lean	356	dropped	prefix of a left-out declaration	omit q in
StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/Basic.lean	376	dropped	prefix of a left-out declaration	omit q in
StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/CoordinateCharts.lean	72	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.MorphismsIntoProj	open Stacks.AlgebraicGeometry.MorphismsIntoProj
StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/CoordinateCharts.lean	73	dropped	open of namespaces not in the extract: Stacks.AlgebraicGeometry.ProjChartAlphaInstance	open Stacks.AlgebraicGeometry.ProjChartAlphaInstance
StacksFrontier/CategoryTheory/Abelian/Projective/ResolutionLift.lean	302	dropped	prefix of a left-out declaration	omit [∀ n, Projective (P.X n)] [QuasiIso ε] in
StacksFrontier/CategoryTheory/EssentiallyConstant/Defs.lean	105	dropped	prefix of a left-out declaration	omit [IsDirectedOrder I] [Nonempty I] in
StacksFrontier/CategoryTheory/EssentiallyConstant/Defs.lean	112	dropped	prefix of a left-out declaration	omit [IsDirectedOrder I] [Nonempty I] in
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean	97	rewritten	open, left-out names taken out: LeftFractionCat leftDiagram	open StacksDerivedShift (RightFractionCat LeftFractionCat rightDiagram leftDiagram)
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean	467	dropped	prefix of a left-out declaration	include hiso in
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean	484	dropped	prefix of a left-out declaration	include hiso in
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean	503	dropped	prefix of a left-out declaration	include hiso in
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean	513	dropped	prefix of a left-out declaration	include hiso in
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean	518	dropped	prefix of a left-out declaration	include hiso in
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean	542	dropped	prefix of a left-out declaration	include hiso in
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	411	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	488	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	501	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	513	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	616	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	675	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	692	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean	704	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
StacksFrontier/CategoryTheory/Limits/FunctorCategory/ShortExactColimit.lean	86	dropped	prefix of a left-out declaration	include hS hc₂ hc₃ in
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean	489	dropped	prefix of a left-out declaration	omit [S.HasLeftCalculusOfFractions] [S'.HasRightCalculusOfFractions] in
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean	497	dropped	prefix of a left-out declaration	omit [S.HasLeftCalculusOfFractions] [S'.HasRightCalculusOfFractions] in
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean	506	dropped	prefix of a left-out declaration	omit [S.HasLeftCalculusOfFractions] [S'.HasRightCalculusOfFractions] in
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean	516	dropped	prefix of a left-out declaration	omit [S.HasLeftCalculusOfFractions] [S'.HasRightCalculusOfFractions] in
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean	527	dropped	prefix of a left-out declaration	omit [S.HasLeftCalculusOfFractions] in
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean	545	dropped	prefix of a left-out declaration	omit [S'.HasRightCalculusOfFractions] in
StacksFrontier/CategoryTheory/Localization/Saturated/Closure.lean	185	dropped	prefix of a left-out declaration	omit [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions] in
StacksFrontier/CategoryTheory/Preadditive/Injective/Adjunction.lean	233	dropped	prefix of a left-out declaration	set_option linter.unusedSectionVars false in
StacksFrontier/CategoryTheory/Shift/CommShiftTwoPostcomp.lean	202	dropped	example	example : (T ⋙ (whiskeringRight B B E).obj P).CommShift₂Int := by infer_instance
StacksFrontier/CategoryTheory/Shift/CommShiftTwoPostcomp.lean	204	dropped	example	example : (P ⋙ (S ⋙ (whiskeringLeft B E E).obj P)).CommShift₂Int := by infer_instance
StacksFrontier/CategoryTheory/Shift/CommShiftTwoPostcomp.lean	206	dropped	example	example : (L ⋙ ((T ⋙ (whiskeringRight B B E).obj P) ⋙
StacksFrontier/CategoryTheory/Shift/CommShiftTwoPostcomp.lean	209	dropped	example	example : (L ⋙ ((P ⋙ (S ⋙ (whiskeringLeft B E E).obj P)) ⋙
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedEquivalence.lean	164	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedEquivalence.lean	302	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedUnitDegreeZero.lean	361	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningMorphismOfRingedSites.lean	93	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningMorphismOfRingedSites.lean	187	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean	175	dropped	prefix of a left-out declaration	include hA in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean	176	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean	270	dropped	prefix of a left-out declaration	omit hUnit in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean	305	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] [A'.IsWeakSerreClass] in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean	326	dropped	prefix of a left-out declaration	omit [A.IsWeakSerreClass] in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean	268	dropped	prefix of a left-out declaration	include hmos hA hEquiv hUnit basisCover vanishing basisCover' vanishing' in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean	372	dropped	prefix of a left-out declaration	include hmos hA hEquiv hUnit basisCover vanishing basisCover' vanishing' in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean	428	dropped	prefix of a left-out declaration	include hmos hA hEquiv hUnit basisCover vanishing basisCover' vanishing' in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean	449	dropped	prefix of a left-out declaration	include hmos hA hEquiv hUnit basisCover vanishing basisCover' vanishing' in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean	511	dropped	prefix of a left-out declaration	include hmos hf hA in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean	512	dropped	prefix of a left-out declaration	omit [EnoughInjectives (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))]
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean	533	dropped	prefix of a left-out declaration	include hmos hf hA hEquiv basisCover vanishing basisCover' vanishing' in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean	150	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean	422	dropped	prefix of a left-out declaration	include hf hA in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean	423	dropped	prefix of a left-out declaration	omit [EnoughInjectives (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))]
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean	492	dropped	prefix of a left-out declaration	include hf hA hEquiv basisCover vanishing basisCover' vanishing' in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean	493	dropped	prefix of a left-out declaration	omit [EnoughInjectives (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))] in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean	565	dropped	prefix of a left-out declaration	omit [EnoughInjectives (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))] in
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalenceRelativeSituation.lean	593	dropped	prefix of a left-out declaration	omit [EnoughInjectives (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/BoundedCohomologicalDimensionPushforward.lean	166	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/OlssonLaszloSituation.lean	234	dropped	names left-out OlssonLaszloPrimeSituation.hasSheafify OlssonLaszloPrimeSituation.wEqualsLocallyBijective OlssonLaszloPrimeSituation.enoughInjectives OlssonLaszloPrimeSituation.weakSerre	attribute [instance] OlssonLaszloPrimeSituation.hasSheafify
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/PushforwardBoundedCohomologicalDimension.lean	477	dropped	names left-out sourceSituation targetSituation	attribute [local implicit_reducible] sourceSituation targetSituation
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/PushforwardBoundedCohomologicalDimension.lean	910	dropped	prefix of a left-out declaration	include hA hA' basisCover vanishing basisCover' vanishing' himage hvanishImage hmos in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/PushforwardBoundedCohomologicalDimension.lean	969	dropped	prefix of a left-out declaration	include hA hA' basisCover vanishing basisCover' vanishing' himage hvanishImage hmos in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationTowerConvergence.lean	465	dropped	names left-out moduleHomotopySectionsPresheaf_hasRightDerivedFunctor	attribute [local instance] moduleHomotopySectionsPresheaf_hasRightDerivedFunctor
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/ChangeOfRingsReduction.lean	148	dropped	prefix of a left-out declaration	omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackExistence.lean	130	dropped	prefix of a left-out declaration	include hmos in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackExistence.lean	171	dropped	prefix of a left-out declaration	include hmos in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackExistence.lean	178	dropped	prefix of a left-out declaration	include hmos in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/FactorizationThroughAnAuxiliaryTopos.lean	164	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	172	rewritten	attribute command, left-out names taken out: hasSheafifyAddCommGrpCatKFlat	attribute [local instance high] hasWeakSheafifyAddCommGrpCatKFlat hasSheafifyAddCommGrpCatKFlat
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	203	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	234	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	323	dropped	prefix of a left-out declaration	omit [HasSheafify Z.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	358	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	376	dropped	prefix of a left-out declaration	omit [HasSheafify Y.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	394	dropped	prefix of a left-out declaration	omit [HasSheafify Y.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	423	dropped	prefix of a left-out declaration	omit [HasSheafify Y.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	458	dropped	prefix of a left-out declaration	omit [HasSheafify Y.J AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	502	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	566	dropped	prefix of a left-out declaration	omit [HasSheafify Y.J AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean	592	dropped	prefix of a left-out declaration	omit [HasSheafify Y.J AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackCyclesInput.lean	130	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackCyclesInput.lean	148	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionAcyclicityInput.lean	215	dropped	prefix of a left-out declaration	omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionAcyclicityInput.lean	236	dropped	prefix of a left-out declaration	omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean	524	dropped	prefix of a left-out declaration	omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean	609	dropped	prefix of a left-out declaration	omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean	610	dropped	prefix of a left-out declaration	include hP hinv in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean	630	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean	666	dropped	prefix of a left-out declaration	omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean	682	dropped	prefix of a left-out declaration	omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/CohomologySheavesOfTheDerivedDirectImage.lean	104	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/LerayForUnboundedSections.lean	407	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/AbelianHigherDirectImageSheafification.lean	110	dropped	prefix of a left-out declaration	omit [Abelian A] [HasSheafify K A] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean	404	dropped	prefix of a left-out declaration	omit [F.IsCocontinuous J K] [F.Full] [F.Faithful] [HasPullbacks C]
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean	424	dropped	prefix of a left-out declaration	omit [F.IsCocontinuous J K] [F.Full] [F.Faithful] [HasPullbacks C]
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean	506	dropped	prefix of a left-out declaration	omit [F.Full] [F.Faithful] [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean	517	dropped	prefix of a left-out declaration	omit [F.Full] [F.Faithful] [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean	527	dropped	prefix of a left-out declaration	omit [F.Full] [F.Faithful] [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean	539	dropped	prefix of a left-out declaration	omit [F.Full] [F.Faithful] [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean	551	dropped	prefix of a left-out declaration	omit [F.IsCocontinuous J K] [F.Full] [F.Faithful] [HasPullbacks C] [PreservesLimitsOfShape
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/LongExactSequence.lean	233	rewritten	attribute command, left-out names taken out: hasSheafify_addCommGrpCat	attribute [local instance] hasSheafify_addCommGrpCat HasDerivedCategory.standard
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/LongExactSequence.lean	242	dropped	names left-out enoughInjectives_sheaf_addCommGrpCat	attribute [local instance] enoughInjectives_sheaf_addCommGrpCat
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModulePushforwardComparison.lean	258	dropped	names left-out Stacks.Cohomology.HigherDirectImageDelta.hasSheafify_addCommGrpCat Stacks.Cohomology.HigherDirectImageDelta.enoughInjectives_sheaf_addCommGrpCat Stacks.Cohomology.ObjectSections.toSheaf_preservesFiniteColimits	attribute [local instance] Stacks.Cohomology.HigherDirectImageDelta.hasSheafify_addCommGrpCat
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModulePushforwardComparison.lean	349	dropped	prefix of a left-out declaration	omit [HasExt.{max u₁ v₁} (Sheaf K AddCommGrpCat.{max u₁ v₁})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModulePushforwardComparison.lean	356	dropped	prefix of a left-out declaration	omit [HasExt.{max u₁ v₁} (Sheaf K AddCommGrpCat.{max u₁ v₁})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean	231	dropped	prefix of a left-out declaration	omit [HasSheafify J𝒟 AddCommGrpCat] [J𝒟.WEqualsLocallyBijective AddCommGrpCat] in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean	256	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean	292	dropped	prefix of a left-out declaration	omit [HasSheafify J𝒟 AddCommGrpCat] [J𝒟.WEqualsLocallyBijective AddCommGrpCat]
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean	458	dropped	prefix of a left-out declaration	omit [HasSheafify J𝒟 AddCommGrpCat] [J𝒟.WEqualsLocallyBijective AddCommGrpCat]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionUnit.lean	469	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedEvaluation.lean	426	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomAdditive.lean	160	dropped	names left-out linearCatCenterRingSheaf	attribute [local instance] linearCatCenterRingSheaf
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomRestriction.lean	149	dropped	names left-out restrictionPreservesZero	attribute [local instance] restrictionPreservesZero
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DiagonalUnitality.lean	273	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DiagonalUnitality.lean	294	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationLocality.lean	122	dropped	prefix of a left-out declaration	omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationLocality.lean	146	dropped	prefix of a left-out declaration	omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationLocality.lean	186	dropped	prefix of a left-out declaration	omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationLocality.lean	267	dropped	prefix of a left-out declaration	omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationLocality.lean	312	dropped	prefix of a left-out declaration	omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplexGlobalValue.lean	186	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplexGlobalValue.lean	197	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplexGlobalValue.lean	208	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplexGlobalValue.lean	234	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplexGlobalValue.lean	249	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SectionsIsoOpenNaturalityDerived.lean	181	dropped	prefix of a left-out declaration	omit [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] in
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SectionsIsoOpenNaturalityDerived.lean	242	dropped	names left-out additiveOverMap	attribute [local instance] additiveOverMap
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SectionsIsoOpenNaturalityDerived.lean	310	dropped	names left-out hasSheafifyOver wEqualsLocallyBijectiveOver additiveOverMap preservesFiniteLimitsOverMap preservesFiniteColimitsOverMap	attribute [local instance] hasSheafifyOver wEqualsLocallyBijectiveOver additiveOverMap
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeStrictlyPerfect.lean	88	rewritten	attribute command, left-out names taken out: curriedTensorAdditive	attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeUnitSource.lean	70	rewritten	attribute command, left-out names taken out: curriedTensorAdditive	attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalReindexSections.lean	65	rewritten	attribute command, left-out names taken out: curriedTensorAdditive	attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalShiftSections.lean	65	rewritten	attribute command, left-out names taken out: curriedTensorAdditive	attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/CyclesOfAnAcyclicKFlatComplex.lean	126	dropped	prefix of a left-out declaration	omit [Abelian A] [F.Additive]
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/RestrictionToSlice.lean	132	dropped	prefix of a left-out declaration	omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/RestrictionToSlice.lean	260	dropped	prefix of a left-out declaration	omit [Limits.HasBinaryProducts C] in
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TwoOutOfThreeShortExact.lean	228	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TwoOutOfThreeShortExact.lean	241	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TwoOutOfThreeShortExact.lean	263	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/DerivedDirectImageAndRestriction.lean	162	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/HigherDirectImageLocalVanishing.lean	107	dropped	prefix of a left-out declaration	omit [HasSheafify J AddCommGrpCat.{t}] [J.HasSheafCompose (forget AddCommGrpCat.{t})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/HigherDirectImageLocalVanishing.lean	151	dropped	prefix of a left-out declaration	omit [u.IsContinuous J K] in
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/HigherDirectImageLocalVanishing.lean	214	rewritten	variable command, 11 binder(s) removed: names left-out Stacks.Topology.LocallyQuasiCompactHausdorff Stacks.Topology.LocallyQuasiCompactZariskiSituation Stacks.Topology.LocallyQuasiCompactZariskiSituation.category Stacks.Topology.LocallyQuasiCompactZariskiSituation.zariskiTopology	variable {S₀ : Set LocallyQuasiCompactHausdorff.{u}} {Bound : Cardinal.{u} → Cardinal.{u}}
StacksFrontier/CategoryTheory/Sites/Cohomology/MayerVietoris/CanonicalMapOfASquare.lean	127	dropped	prefix of a left-out declaration	omit [F.Additive] in
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/CohomologyOfModules.lean	361	dropped	prefix of a left-out declaration	attribute [local instance] site_hasSheafify_addCommGrp in
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/CohomologyOfModules.lean	374	dropped	attribute command, left-out names taken out: site_isGrothendieckAbelian_addCommGrp	attribute [local instance] site_hasSheafify_addCommGrp site_isGrothendieckAbelian_addCommGrp in
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/CohomologyOfModules.lean	381	dropped	attribute command, left-out names taken out: site_isGrothendieckAbelian_addCommGrp	attribute [local instance] site_hasSheafify_addCommGrp site_isGrothendieckAbelian_addCommGrp in
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianBrownRepresentability.lean	99	dropped	names left-out qcι_preservesColimitsOfShape_discrete	attribute [local instance] qcι_preservesColimitsOfShape_discrete
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianBrownRepresentability.lean	221	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 400000 in
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjects.lean	82	rewritten	open, left-out names taken out: mapDerivedCategoryCompIso_inv_app_Q	open Stacks.DerivedCategoryComparisons (mapDerivedCategoryIsoOfNatIso mapDerivedCategoryCompIso
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean	73	rewritten	open, left-out names taken out: isIso_app_of_retract localization_liftNatTrans_commShift	open Stacks.DerivedCategoryComparisons (isIso_app_of_retract
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean	131	dropped	prefix of a left-out declaration	variable (O) in
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean	138	dropped	prefix of a left-out declaration	variable (O) in
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean	170	dropped	prefix of a left-out declaration	variable (O) in
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean	246	dropped	prefix of a left-out declaration	variable (O) in
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean	266	dropped	names left-out derivedRestrictionCommShift derivedBaseChangeCommShift	attribute [local instance] derivedRestrictionCommShift derivedBaseChangeCommShift
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/PullbackPreservesQuasiCoherent.lean	279	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.ModulesOnACategory.PullbackPreservesQuasiCoherent.StructureBaseChange	variable {sbc : StructureBaseChange F O O' φ} {bc : BaseChangeData.{max u' v'} O}
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/ComparisonWithTheDerivedTensorProduct.lean	66	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{d} (Mod R)] in
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean	210	dropped	prefix of a left-out declaration	omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean	238	dropped	prefix of a left-out declaration	omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/CompositionStructureSheafMiddle.lean	84	rewritten	attribute command, left-out names taken out: curriedTensorAdditive	attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexIntoASingleComplex.lean	160	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}]
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexOfAStrictlyPerfectComplex.lean	366	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexOfAStrictlyPerfectComplex.lean	412	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexOfAStrictlyPerfectComplex.lean	433	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexOfAStrictlyPerfectComplex.lean	455	dropped	prefix of a left-out declaration	omit [HasSheafify X.J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalRepresentationOfADerivedMap.lean	236	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{d}
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/TensorOfStrictlyPerfectComplexes.lean	135	dropped	prefix of a left-out declaration	omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/AssociatorOnLocalSections.lean	139	dropped	prefix of a left-out declaration	omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexComparison.lean	160	dropped	prefix of a left-out declaration	omit [∀ (K L : CochainComplex
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexShift.lean	81	rewritten	attribute command, left-out names taken out: curriedTensorAdditive	attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/UnitLeftFactorCollapse.lean	145	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/CategoryTheory/Sites/Continuous.lean	117	dropped	prefix of a left-out declaration	set_option backward.defeqAttrib.useBackward true in
StacksFrontier/CategoryTheory/Sites/Continuous.lean	118	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/CategoryTheory/Sites/CoverLifting.lean	267	dropped	prefix of a left-out declaration	include adj in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	242	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions A] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	250	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions A] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	259	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions A] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	288	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions A] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	440	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions A] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	449	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions A] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	545	dropped	prefix of a left-out declaration	omit [HasExt.{v} A] [HasExt.{v} B] [EnoughInjectives B] [PreservesFiniteColimits F] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	660	dropped	prefix of a left-out declaration	omit [EnoughInjectives B] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	734	dropped	prefix of a left-out declaration	omit [HasExt.{v} B] [HasInjectiveResolutions B] [EnoughInjectives B] in
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean	802	dropped	prefix of a left-out declaration	omit [HasExt.{v} A] [HasExt.{v} B] [EnoughInjectives B] in
StacksFrontier/CategoryTheory/Sites/Modules/Colimits.lean	246	rewritten	attribute command, left-out names taken out: toSheaf_preservesLimits	attribute [instance] toSheaf_preservesLimits toSheaf_preservesColimits
StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean	126	dropped	prefix of a left-out declaration	set_option linter.checkUnivs false in
StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean	179	dropped	names left-out RingedToposOverBase.cat RingedToposOverBase.hsc	attribute [instance] RingedToposOverBase.cat RingedToposOverBase.hsc
StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean	183	dropped	variable command, every binder removed: names left-out Stacks.Sheaves.Differentials.RingedToposOverBase	variable (X : RingedToposOverBase.{v, u})
StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean	238	dropped	names left-out MorphismOverBase.continuous MorphismOverBase.isRightAdjoint	attribute [instance] MorphismOverBase.continuous MorphismOverBase.isRightAdjoint
StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean	242	dropped	variable command, every binder removed: names left-out Stacks.Sheaves.Differentials.MorphismOverBase Stacks.Sheaves.Differentials.RingedToposOverBase	variable {X' X : RingedToposOverBase.{v, u}} (f : MorphismOverBase X' X)
StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean	283	dropped	variable command, every binder removed: names left-out Stacks.Sheaves.Differentials.MorphismOverBase Stacks.Sheaves.Differentials.RingedToposOverBase	variable {X' X : RingedToposOverBase.{v, u}} (f : MorphismOverBase X' X)
StacksFrontier/CategoryTheory/Sites/Modules/FlatTensorShortExact.lean	188	dropped	prefix of a left-out declaration	omit [HasWeakSheafify J AddCommGrpCat.{u}] in
StacksFrontier/CategoryTheory/Sites/Modules/GrothendieckAbelianSmall.lean	152	dropped	prefix of a left-out declaration	omit [UnivLE.{r, v}] in
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean	86	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean	94	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean	127	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean	152	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean	165	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean	191	dropped	names left-out AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat	attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/SheafTensorHom.lean	122	dropped	open of left-out declarations only	open Stacks.PresheafOfModules.InternalHom (presheafTensorHomEquiv
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/SheafTensorHom.lean	165	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/StalkCriterion.lean	208	dropped	names left-out RingedToposHom.invPreservesFiniteLimits	attribute [instance] RingedToposHom.invPreservesFiniteLimits
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/StalkCriterion.lean	209	dropped	names left-out RingedToposHom.invPreservesColimits	attribute [instance] RingedToposHom.invPreservesColimits
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/StalkCriterion.lean	213	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Sheaves.LocallyRingedTopos.RingedToposHom	variable {X Y : RingedTopos.{u}} (f : RingedToposHom X Y)
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/StalkCriterion.lean	286	dropped	names left-out Point.preservesFiniteLimits	attribute [instance] Point.preservesFiniteLimits
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/StalkCriterion.lean	287	dropped	names left-out Point.preservesColimits	attribute [instance] Point.preservesColimits
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/StalkCriterion.lean	291	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Sheaves.LocallyRingedTopos.Point	variable {X : RingedTopos.{u}} (p : Point X)
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposSiteHomOfRingedSite.lean	113	dropped	names left-out hasSheafCompose_forget₂_ringCat	attribute [local instance] hasSheafCompose_forget₂_ringCat
StacksFrontier/CategoryTheory/Sites/Modules/Tensor.lean	122	dropped	prefix of a left-out declaration	omit [Presheaf.IsLocallySurjective J f] in
StacksFrontier/CategoryTheory/Sites/Modules/Tensor.lean	249	dropped	names left-out pairMap_injective pairMap_surjective	attribute [local instance] pairMap_injective pairMap_surjective
StacksFrontier/CategoryTheory/Sites/Modules/Tensor.lean	277	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/CategoryTheory/Sites/Modules/Tensor.lean	292	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/CategoryTheory/Sites/Modules/TensorUnit.lean	264	dropped	prefix of a left-out declaration	omit [HasWeakSheafify J AddCommGrpCat.{max u v}]
StacksFrontier/CategoryTheory/Sites/Modules/TensorUnit.lean	266	dropped	prefix of a left-out declaration	open CochainComplex.KFlatBifunctor in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ModuleFilteredColimitSections.lean	126	dropped	prefix of a left-out declaration	omit [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ModuleFilteredColimitSections.lean	134	dropped	prefix of a left-out declaration	omit [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ModuleFilteredColimitSections.lean	164	dropped	prefix of a left-out declaration	omit [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	324	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	340	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	423	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	915	dropped	prefix of a left-out declaration	open Stacks.Sites.QuasiCompactCriterion in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	1835	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	1842	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	1879	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	1906	dropped	prefix of a left-out declaration	omit [IsFiltered I] [HasColimitsOfShape I (Type (max u v))] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	2030	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	2035	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	2053	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	2067	dropped	prefix of a left-out declaration	omit [IsFiltered I] in
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean	2174	dropped	prefix of a left-out declaration	open Stacks.Sites.ColimitGlobalSections in
StacksFrontier/CategoryTheory/Sites/SemiRepresentable/Family/Flat.lean	244	dropped	open of namespaces not in the extract: CategoryTheory.SemiRepresentable	open CategoryTheory.SemiRepresentable
StacksFrontier/CategoryTheory/Sites/SemiRepresentable/Family/Flat.lean	246	dropped	names left-out componentwiseTopology_hasSheafCompose_forget₂	attribute [local instance] componentwiseTopology_hasSheafCompose_forget₂
StacksFrontier/CategoryTheory/Sites/WeaklyContractible.lean	81	dropped	prefix of a left-out declaration	omit [Small.{v} C] [HasSheafify J (Type v)] in
StacksFrontier/CategoryTheory/Triangulated/AdmissibleSubcategories.lean	1192	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] in
StacksFrontier/CategoryTheory/Triangulated/AdmissibleSubcategories.lean	1211	dropped	prefix of a left-out declaration	omit [HasZeroObject D] [Pretriangulated D] in
StacksFrontier/CategoryTheory/Triangulated/CoproductComparison.lean	298	dropped	prefix of a left-out declaration	omit [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
StacksFrontier/CategoryTheory/Triangulated/Elementary.lean	1044	dropped	prefix of a left-out declaration	open CategoryTheory.Pretriangulated.Opposite in
StacksFrontier/CategoryTheory/Triangulated/LocalObjects.lean	137	dropped	example	example : (P.localizingClosure.{w}).rightOrthogonal.IsClosedUnderIsomorphisms := inferInstance
StacksFrontier/CategoryTheory/Triangulated/LocalObjects.lean	139	dropped	example	example : (P.localizingClosure.{w}).rightOrthogonal.IsStableUnderRetracts := inferInstance
StacksFrontier/CategoryTheory/Triangulated/LocalObjects.lean	141	dropped	example	example : (P.localizingClosure.{w}).rightOrthogonal.IsStableUnderShift ℤ := inferInstance
StacksFrontier/CategoryTheory/Triangulated/LocalObjects.lean	143	dropped	example	example : (P.localizingClosure.{w}).rightOrthogonal.IsTriangulated := inferInstance
StacksFrontier/CategoryTheory/Triangulated/LocalObjects.lean	145	dropped	example	example (J : Type*) [Category J] :
StacksFrontier/CategoryTheory/Triangulated/LocalObjects.lean	154	dropped	prefix of a left-out declaration	omit [IsTriangulated C] in
StacksFrontier/CategoryTheory/Triangulated/LocalizingClosure.lean	169	dropped	prefix of a left-out declaration	variable {P} in
StacksFrontier/CategoryTheory/Triangulated/LocalizingClosure.lean	216	dropped	prefix of a left-out declaration	variable {P} in
StacksFrontier/CategoryTheory/Triangulated/NeemanThomason.lean	125	dropped	prefix of a left-out declaration	omit [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
StacksFrontier/CategoryTheory/Triangulated/NeemanThomason.lean	162	dropped	prefix of a left-out declaration	omit [HasCoproducts.{v} D] [∀ i, IsCompactObject.{v} (G i)] in
StacksFrontier/CategoryTheory/Triangulated/OperationsOnFullSubcategories.lean	822	dropped	prefix of a left-out declaration	omit [HasShift C ℤ] in
StacksFrontier/CategoryTheory/Triangulated/OperationsOnFullSubcategories.lean	823	dropped	prefix of a left-out declaration	omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	304	dropped	names left-out isStableUnderRetracts_isZero isStableUnderShift_isZero isTriangulatedClosed₂_isZero isStableUnderRetracts_inverseImage isStableUnderRetracts_isoClosure	attribute [local instance] isStableUnderRetracts_isZero isStableUnderShift_isZero
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	319	dropped	names left-out isTriangulated_isZero	attribute [local instance] isTriangulated_isZero
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	753	dropped	prefix of a left-out declaration	open ZeroObject in
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	754	dropped	prefix of a left-out declaration	omit [IsTriangulated C] in
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	762	dropped	prefix of a left-out declaration	open ZeroObject in
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	994	dropped	prefix of a left-out declaration	variable [HasZeroMorphisms A] in
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	1157	dropped	example	noncomputable example (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	1162	dropped	example	noncomputable example (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean	1266	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency true in
StacksFrontier/Deformation/ToposThickening/ExtensionDifference.lean	76	rewritten	open, left-out names taken out: RingedToposHom	open AlgebraicGeometry (RingedTopos RingedToposHom)
StacksFrontier/Deformation/ToposThickening/ExtensionDifference.lean	460	rewritten	variable command, 1 binder(s) removed: names left-out AlgebraicGeometry.RingedToposHom	variable {X : RingedTopos.{v, u, w}}
StacksFrontier/Homology/CompositeCollapse.lean	199	dropped	prefix of a left-out declaration	omit [HasInjectiveResolutions D] in
StacksFrontier/Homology/DerivedCategory/InverseSystem/Rlim.lean	2018	dropped	prefix of a left-out declaration	set_option linter.tacticCheckInstances false in
StacksFrontier/Homology/DerivedComplete/KoszulTensorVanishing.lean	74	rewritten	open of namespaces not in the extract: StacksDraft.PowerTorsionVanishing	open CochainComplex.DerivedTensor StacksDraft.PowerTorsionVanishing
StacksFrontier/Homology/DerivedComplete/PrincipalTorsionTower.lean	211	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/DerivedTensor/KFlatDescent.lean	153	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] in
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean	787	dropped	names left-out kFlatQ_essSurj	attribute [local instance] kFlatQ_essSurj
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean	3756	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{v} (ModuleCat.{u} R)] in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedBelowCase.lean	188	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedBelowCase.lean	206	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	59	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	84	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	86	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	274	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	383	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	385	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	402	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean	425	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	271	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	281	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	380	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	416	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	428	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	435	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	451	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	459	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	481	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	507	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	529	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	542	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	557	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	708	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	726	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean	743	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/ProjectiveComparison.lean	672	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/ProjectiveComparison.lean	674	dropped	prefix of a left-out declaration	set_option maxHeartbeats 800000 in
StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexAdjunction.lean	280	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexChangeOfRings.lean	179	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelRestrictScalars.lean	135	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelRestrictScalars.lean	164	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelRestrictScalars.lean	644	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Injectives/KInjective/Criterion.lean	764	dropped	prefix of a left-out declaration	attribute [-instance] CategoryTheory.ReflQuiver.toQuiver in
StacksFrontier/Homology/KFlat/BaseChange.lean	137	dropped	prefix of a left-out declaration	open CategoryTheory.GradedObject CategoryTheory.Limits in
StacksFrontier/Homology/KFlat/BifunctorBoundedAbove.lean	529	dropped	prefix of a left-out declaration	omit [HasZeroObject B] [HasBinaryBiproducts B]
StacksFrontier/Homology/KFlat/BifunctorCommShiftTwoInstances.lean	225	dropped	example	/-- `totalToHomotopy F` commutes with the shifts in both variables, by instance search. -/
StacksFrontier/Homology/KFlat/BifunctorCommShiftTwoInstances.lean	378	dropped	example	/-- Instance search proves that `(derivedBifunctor F).flip.obj L` is exact. -/
StacksFrontier/Homology/KFlat/BifunctorCommShiftTwoInstances.lean	382	dropped	example	/-- Instance search proves that `(derivedBifunctor F).obj K` is exact. -/
StacksFrontier/Homology/KFlat/BifunctorCommShiftTwoInstances.lean	386	dropped	example	/-- `(derivedBifunctor F).flip.obj L` is exact at
StacksFrontier/Homology/KFlat/BifunctorCommShiftTwoInstances.lean	394	dropped	example	/-- `(derivedBifunctor F).obj K` is exact at `CategoryTheory.Functor.CommShift₂.commShiftObj`,
StacksFrontier/Homology/KFlat/BifunctorLocalization.lean	840	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B]
StacksFrontier/Homology/KFlat/BifunctorLocalization.lean	862	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B]
StacksFrontier/Homology/KFlat/BifunctorLocalization.lean	887	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory D]
StacksFrontier/Homology/KFlat/BifunctorLocalization.lean	893	dropped	prefix of a left-out declaration	omit [HasDerivedCategory B] [HasDerivedCategory D]
StacksFrontier/Homology/KFlat/BifunctorLocalization.lean	899	dropped	names left-out kFlatQ_essSurj kFlatQLeft_essSurj	attribute [local instance] kFlatQ_essSurj kFlatQLeft_essSurj
StacksFrontier/Homology/KFlat/BifunctorShift.lean	87	dropped	example	example : HasShift (kFlatObjects F).FullSubcategory ℤ := inferInstance
StacksFrontier/Homology/KFlat/BifunctorShift.lean	89	dropped	example	example : (kFlatObjects F).ι.CommShift ℤ := inferInstance
StacksFrontier/Homology/KFlat/BifunctorShift.lean	91	dropped	example	example : HasShift (kFlatObjectsLeft F).FullSubcategory ℤ := inferInstance
StacksFrontier/Homology/KFlat/BifunctorShift.lean	93	dropped	example	example : (kFlatObjectsLeft F).ι.CommShift ℤ := inferInstance
StacksFrontier/Homology/KFlat/BifunctorShift.lean	95	dropped	example	example [HasDerivedCategory B] : (kFlatQ F).CommShift ℤ := inferInstance
StacksFrontier/Homology/KFlat/BifunctorShift.lean	97	dropped	example	example [HasDerivedCategory A] : (kFlatQLeft F).CommShift ℤ := inferInstance
StacksFrontier/Homology/KFlat/FilteredColimitShifts.lean	145	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/KFlat/FilteredColimitShifts.lean	784	dropped	prefix of a left-out declaration	omit [Preadditive C] in
StacksFrontier/Homology/KFlat/FilteredColimitShifts.lean	903	dropped	prefix of a left-out declaration	omit [Small.{v} R] in
StacksFrontier/Homology/KFlat/FilteredColimitShifts.lean	915	dropped	prefix of a left-out declaration	omit [Small.{v} R] in
StacksFrontier/Homology/KFlat/FilteredColimitShifts.lean	996	dropped	names left-out moduleCat_exactColimits_nat	attribute [local instance] moduleCat_exactColimits_nat
StacksFrontier/Homology/KFlat/FilteredColimitShifts.lean	1005	dropped	names left-out moduleCat_forget_preservesColimits_nat	attribute [local instance] moduleCat_forget_preservesColimits_nat
StacksFrontier/Homology/MapHomologicalComplexMonoidal.lean	312	dropped	prefix of a left-out declaration	omit [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
StacksFrontier/Homology/Perfect/LargeUniverse.lean	93	dropped	names left-out moduleCat_hasExactLimitsOfShape_discrete_nat	attribute [local instance] moduleCat_hasExactLimitsOfShape_discrete_nat
StacksFrontier/Homology/Perfect/Local.lean	925	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	951	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	961	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	986	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	1013	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	1053	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	1101	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	1125	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	1192	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/Local.lean	1219	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/Perfect/MinimalRepresentative/ElementarySplitting.lean	248	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/MinimalRepresentative/PrincipalNeighbourhood.lean	570	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/MinimalRepresentative/PrincipalNeighbourhood.lean	621	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean	31	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean	336	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean	430	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean	453	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean	593	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Perfect/ProjectiveAmplitude.lean	233	rewritten	open, left-out names taken out: upperVanishing_of_extOutsideVanishes extOutsideVanishes_of_upperVanishing endpointVanishing_of_upperVanishing homologyVanishing_of_endpointVanishing hasProjectiveAmplitude_of_endpointVanishing	open StacksDraft.ProjectiveDimension (ext_vanishes_of_hasProjectiveAmplitude
StacksFrontier/Homology/PseudoCoherent/BaseChange.lean	105	dropped	names left-out opCounit_app	attribute [local simp] opCounit_app
StacksFrontier/Homology/PseudoCoherent/BaseChange.lean	196	dropped	prefix of a left-out declaration	set_option maxHeartbeats 2000000 in
StacksFrontier/Homology/PseudoCoherent/BaseChange.lean	620	dropped	prefix of a left-out declaration	open CochainComplex.DerivedExtensionScalars in
StacksFrontier/Homology/PseudoCoherent/Characterization.lean	83	rewritten	export command, left-out names taken out: exists_finiteFree_representative_le	export StacksDraft.PseudoCoherence (IsBoundedAboveFiniteFree IsPseudoCoherent
StacksFrontier/Homology/PseudoCoherent/Relative/Locality.lean	443	dropped	prefix of a left-out declaration	open scoped ChangeOfRings in
StacksFrontier/Homology/PseudoCoherent/Relative/Locality.lean	444	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	48	dropped	open of namespaces not in the extract: RingTheory.TorIndependence	open RingTheory.TorIndependence
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	388	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	405	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	423	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	470	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	535	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	595	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	806	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	813	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	830	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	846	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	867	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	881	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean	909	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/Homology/TensorComplex/Monoidal.lean	235	dropped	prefix of a left-out declaration	omit [HasZeroObject C] [HasBinaryBiproducts C] in
StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean	377	dropped	names left-out opCounit_app	attribute [local simp] opCounit_app
StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean	954	rewritten	attribute command, left-out names taken out: HomotopyCategory.isLocalization_opQuotient	attribute [local instance] DerivedCategory.isLocalization_opQ
StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean	968	rewritten	attribute command, left-out names taken out: HomotopyCategory.isLocalization_opQuotient	attribute [local instance] DerivedCategory.isLocalization_opQ
StacksFrontier/Homology/Tor/DerivedTensorFunctorLargeUniverse.lean	81	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/Tor/DerivedTensorFunctorLargeUniverse.lean	104	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/Tor/DerivedTensorFunctorLargeUniverse.lean	144	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Homology/Tor/DerivedTensorFunctorLargeUniverse.lean	146	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} (ModuleCat.{max u v} R)] in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	192	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency.types false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	193	dropped	prefix of a left-out declaration	set_option backward.defeqAttrib.useBackward true in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	210	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	238	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	253	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	493	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	560	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	576	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	765	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	863	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	894	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	902	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	925	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	951	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	1032	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	1049	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	1067	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	1080	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/Tor/IteratedDerivedChangeOfRings.lean	1163	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/TorAmplitude/DerivedComparison.lean	384	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/Homology/TorAmplitude/Triangle.lean	260	dropped	names left-out DerivedTensoringLarge.commShift DerivedTensoringLarge.isTriangulated	attribute [instance] DerivedTensoringLarge.commShift DerivedTensoringLarge.isTriangulated
StacksFrontier/Homology/TorAmplitude/Triangle.lean	337	dropped	prefix of a left-out declaration	include commShift triangulated in
StacksFrontier/Homology/TorAmplitude/Triangle.lean	367	dropped	prefix of a left-out declaration	include commShift triangulated in
StacksFrontier/Homology/TorAmplitude/Triangle.lean	395	dropped	prefix of a left-out declaration	include commShift triangulated in
StacksFrontier/LinearAlgebra/Matrix/DeterminantalRank/ExteriorRank.lean	256	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/RingTheory/AdicCompletion/Algebraization.lean	495	rewritten	attribute command, left-out names taken out: restrictScalarsAlgebra	attribute [local instance] restrictScalarsCommRing restrictScalarsAlgebra
StacksFrontier/RingTheory/AdicCompletion/Basic.lean	322	dropped	example	example {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M]
StacksFrontier/RingTheory/AdicCompletion/SectionsAlgebra.lean	263	rewritten	attribute command, left-out names taken out: restrictScalarsAlgebra	attribute [local instance] restrictScalarsCommRing restrictScalarsAlgebra
StacksFrontier/RingTheory/AffineBlowup/ChartEquiv.lean	279	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/ChartEquiv.lean	319	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/ChartEquiv.lean	332	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/ChartEquiv.lean	347	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	199	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	206	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	214	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	228	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	259	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	280	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	355	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	363	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	369	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	474	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean	488	dropped	prefix of a left-out declaration	omit [IsFractionRing R K] in
StacksFrontier/RingTheory/Algebra/DirectLimit/Hom.lean	225	dropped	prefix of a left-out declaration	omit [Nonempty ι] [IsDirectedOrder ι] in
StacksFrontier/RingTheory/Algebra/DirectLimit/Hom.lean	229	dropped	prefix of a left-out declaration	omit [Nonempty ι] [IsDirectedOrder ι] in
StacksFrontier/RingTheory/Branches/MinimalPrimes.lean	292	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Branches/MinimalPrimes.lean	479	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Branches/MinimalPrimes.lean	480	dropped	prefix of a left-out declaration	set_option maxHeartbeats 0 in
StacksFrontier/RingTheory/Branches/MinimalPrimes.lean	872	dropped	prefix of a left-out declaration	set_option maxHeartbeats 400000 in
StacksFrontier/RingTheory/Catenary/Defs.lean	65	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Catenary/Formal.lean	526	dropped	prefix of a left-out declaration	attribute [local instance] MvPolynomial.algebraMvPolynomial in
StacksFrontier/RingTheory/Catenary/Henselization.lean	79	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Catenary/Henselization.lean	88	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean	545	dropped	prefix of a left-out declaration	include k in
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean	562	dropped	prefix of a left-out declaration	include k hS in
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean	576	dropped	prefix of a left-out declaration	include k hS in
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean	590	dropped	prefix of a left-out declaration	include k hS in
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean	608	dropped	prefix of a left-out declaration	include k hS in
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean	627	dropped	prefix of a left-out declaration	include k hS in
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean	651	dropped	prefix of a left-out declaration	include k hS in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	83	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	126	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	160	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	181	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	226	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	245	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	255	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	317	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	411	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	439	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	483	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	532	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	557	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	576	dropped	prefix of a left-out declaration	open Module Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	636	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	678	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	745	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	768	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	787	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	879	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/DepthCoheight.lean	891	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	57	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	80	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	90	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	100	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	137	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	148	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	160	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	170	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	180	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	196	dropped	prefix of a left-out declaration	open Module in
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean	211	dropped	prefix of a left-out declaration	open Module RingTheory.Sequence Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/RegularSequenceExtension.lean	142	dropped	prefix of a left-out declaration	open scoped Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/Module/RegularSequenceExtension.lean	204	dropped	prefix of a left-out declaration	open scoped Pointwise in
StacksFrontier/RingTheory/CohenMacaulay/RegularSequence/Depth.lean	468	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/CohenMacaulay/RegularSequence/Depth.lean	540	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/CompleteIntersection/RingMap/Criteria.lean	899	dropped	prefix of a left-out declaration	open MvPolynomial.FiberAtPrime (mk residueMap basePrime algebra isLocalization
StacksFrontier/RingTheory/Depth/Criteria.lean	379	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] in
StacksFrontier/RingTheory/Depth/ExactnessCriterion/NumericalConditions.lean	375	dropped	prefix of a left-out declaration	omit [IsNoetherianRing R] in
StacksFrontier/RingTheory/Depth/Ext.lean	235	dropped	prefix of a left-out declaration	open scoped Pointwise in
StacksFrontier/RingTheory/Depth/Ext.lean	797	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Depth/Localization.lean	136	dropped	prefix of a left-out declaration	include g in
StacksFrontier/RingTheory/Depth/Localization.lean	176	dropped	prefix of a left-out declaration	include g in
StacksFrontier/RingTheory/Derivation/Extension.lean	136	dropped	prefix of a left-out declaration	include S in
StacksFrontier/RingTheory/DiscreteValuationRing/Abhyankar/AbhyankarLemma.lean	669	dropped	prefix of a left-out declaration	open IsLocalRing in
StacksFrontier/RingTheory/DiscreteValuationRing/AdjoinPthRoot.lean	105	dropped	prefix of a left-out declaration	omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] hp in
StacksFrontier/RingTheory/DiscreteValuationRing/AdjoinPthRoot.lean	162	dropped	prefix of a left-out declaration	omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] hp in
StacksFrontier/RingTheory/DiscreteValuationRing/AdjoinPthRoot.lean	173	dropped	prefix of a left-out declaration	omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
StacksFrontier/RingTheory/DiscreteValuationRing/ArtinSchreier/OrbitPolynomial.lean	381	dropped	prefix of a left-out declaration	open IsLocalRing in
StacksFrontier/RingTheory/DiscreteValuationRing/ArtinSchreier/WeakSolutionCriteria.lean	132	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/DiscreteValuationRing/EliminateRamificationSolution/ReducedTensorLocalization.lean	218	dropped	prefix of a left-out declaration	open IsDiscreteValuationRing in
StacksFrontier/RingTheory/DiscreteValuationRing/EliminateRamificationSolution/ReducedTensorLocalization.lean	237	dropped	prefix of a left-out declaration	open IsDiscreteValuationRing in
StacksFrontier/RingTheory/DiscreteValuationRing/EppFactorPackage.lean	305	dropped	names left-out algebraIntegralClosureFactor	attribute [local instance] algebraIntegralClosureFactor
StacksFrontier/RingTheory/DiscreteValuationRing/EppFactorPackage.lean	376	dropped	prefix of a left-out declaration	omit [IsDomain B] [IsDiscreteValuationRing B] [HenselianLocalRing B] [FiniteDimensional L E] in
StacksFrontier/RingTheory/DiscreteValuationRing/EppFactorPackage.lean	377	dropped	prefix of a left-out declaration	include L in
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/FactorSolutions.lean	49	dropped	prefix of a left-out declaration	include A L in
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/FactorSolutions.lean	325	dropped	prefix of a left-out declaration	include A B K L K₁ K₂ R in
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/FactorSolutions.lean	420	dropped	prefix of a left-out declaration	include A B K L K₁ K₂ R in
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/FactorSolutions.lean	510	dropped	prefix of a left-out declaration	include A B K L K₁ K₂ R in
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/FactorSolutions.lean	626	dropped	prefix of a left-out declaration	include A B K L K₁ K₂ R in
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/PrescribedFamily.lean	173	dropped	names left-out EppMember.commRingA EppMember.commRingB EppMember.isDomainA EppMember.isDomainB EppMember.dvrA EppMember.dvrB EppMember.fieldK EppMember.fieldL EppMember.algebraAB EppMember.algebraAK EppMember.algebraAL EppMember.algebraBL EppMember.algebraKL EppMember.algebraKK₂ EppMember.algebraAK₂ EppMember.isExtensionAB EppMember.isFractionRingAK EppMember.isFractionRingBL EppMember.towerABL EppMember.towerAKL EppMember.towerAKK₂ EppMember.finiteKK₂ EppMember.completeA EppMember.completeB EppMember.perfectA EppMember.galoisKK₂ EppMember.solvableKK₂	attribute [instance] EppMember.commRingA EppMember.commRingB EppMember.isDomainA
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/TameConstantNumerator.lean	45	dropped	prefix of a left-out declaration	include A B K L K₁ R in
StacksFrontier/RingTheory/DiscreteValuationRing/EppSharedFactorSync/WildLayerDescent.lean	44	dropped	prefix of a left-out declaration	include A B K L K₁ R in
StacksFrontier/RingTheory/DiscreteValuationRing/EppStep3Wild.lean	125	dropped	example	/-- **The composition check: condition (b) applies at `A^`, with the residue transports.**
StacksFrontier/RingTheory/DiscreteValuationRing/EppStep3Wild.lean	277	dropped	example	/-- **Tag 09EJ applies over `A_n` at `Khat := K^⟮ρ⟯`, and this records that it does.**
StacksFrontier/RingTheory/DiscreteValuationRing/EppWeakSolutionBridge.lean	70	dropped	prefix of a left-out declaration	attribute [local instance] Algebra.TensorProduct.rightAlgebra in
StacksFrontier/RingTheory/DiscreteValuationRing/EppWeakSolutionBridge.lean	92	dropped	prefix of a left-out declaration	attribute [local instance] Algebra.TensorProduct.rightAlgebra in
StacksFrontier/RingTheory/DiscreteValuationRing/EppWildCaseReduction.lean	283	dropped	prefix of a left-out declaration	include A B B' in
StacksFrontier/RingTheory/DiscreteValuationRing/FundamentalIdentity.lean	61	dropped	prefix of a left-out declaration	omit [FaithfulSMul A B] in
StacksFrontier/RingTheory/DiscreteValuationRing/HenselianIntegralClosure.lean	242	dropped	prefix of a left-out declaration	omit [HenselianLocalRing A] in
StacksFrontier/RingTheory/DiscreteValuationRing/HenselianIntegralClosure.lean	249	dropped	prefix of a left-out declaration	omit [HenselianLocalRing A] [FiniteDimensional K K₁] in
StacksFrontier/RingTheory/DiscreteValuationRing/HenselianIntegralClosure.lean	250	dropped	prefix of a left-out declaration	include K in
StacksFrontier/RingTheory/DiscreteValuationRing/Kummer/Ramification.lean	366	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 1000000 in
StacksFrontier/RingTheory/DiscreteValuationRing/Kummer/Ramification.lean	370	dropped	prefix of a left-out declaration	set_option linter.deprecated false in
StacksFrontier/RingTheory/DiscreteValuationRing/Kummer/RingOfIntegers.lean	236	dropped	prefix of a left-out declaration	omit [IsDiscreteValuationRing A] in
StacksFrontier/RingTheory/DiscreteValuationRing/Kummer/RingOfIntegers.lean	252	dropped	prefix of a left-out declaration	omit [IsDomain A] [IsDiscreteValuationRing A] in
StacksFrontier/RingTheory/DiscreteValuationRing/Kummer/RingOfIntegers.lean	317	dropped	prefix of a left-out declaration	omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
StacksFrontier/RingTheory/DiscreteValuationRing/PurelyInseparable.lean	77	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/DiscreteValuationRing/ReducedTensorTower.lean	170	rewritten	export command, left-out names taken out: reductionMap_id reducedTensorMap_includeLeft reducedTensorMap_includeRight	export _root_.ReducedTensorTower
StacksFrontier/RingTheory/DiscreteValuationRing/Unramified.lean	214	dropped	prefix of a left-out declaration	include A in
StacksFrontier/RingTheory/DividedPowers/AugmentationIdeal.lean	184	dropped	prefix of a left-out declaration	variable (R M) in
StacksFrontier/RingTheory/DividedPowers/AugmentationIdeal.lean	205	dropped	prefix of a left-out declaration	variable (R M) in
StacksFrontier/RingTheory/DividedPowers/Ring/Basic.lean	429	dropped	prefix of a left-out declaration	attribute [-instance] CategoryTheory.catToReflQuiver in
StacksFrontier/RingTheory/DividedPowers/TateResolution/Basic.lean	201	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedPolynomialMap.lean	170	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean	365	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm 𝒞] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean	453	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm 𝒞] [IsStrictlyGradedComm 𝒜] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean	462	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm 𝒞] [IsStrictlyGradedComm 𝒜] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean	470	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm 𝒞] [IsStrictlyGradedComm 𝒜] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean	478	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm 𝒞] [IsStrictlyGradedComm 𝒜] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	103	dropped	prefix of a left-out declaration	omit [GradedAlgebra Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	118	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	210	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] [GradedAlgebra Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	225	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] [GradedAlgebra Aᵢ] [GradedAlgebra Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	278	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] [GradedAlgebra Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	289	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] [GradedAlgebra Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	300	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] [GradedAlgebra Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	307	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] [GradedAlgebra Dᵢ] in
StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean	367	dropped	prefix of a left-out declaration	omit [IsStrictlyGradedComm Aᵢ] in
StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean	335	dropped	prefix of a left-out declaration	omit [e.functor.Additive] in
StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean	341	dropped	prefix of a left-out declaration	omit [e.functor.Additive] in
StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean	920	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} (ModuleCat.{max u v} R)] in
StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean	932	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} (ModuleCat.{max u v} R)] in
StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean	940	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w} (ModuleCat.{max u v} R)] in
StacksFrontier/RingTheory/Dualizing/CohenMacaulayConcentration.lean	162	dropped	prefix of a left-out declaration	omit [IsNoetherianRing A] [IsLocalRing A] in
StacksFrontier/RingTheory/Dualizing/DerivedHomFinite.lean	235	dropped	prefix of a left-out declaration	include f α in
StacksFrontier/RingTheory/Dualizing/DualizingDerivedHom.lean	435	dropped	prefix of a left-out declaration	omit [e.functor.Additive] in
StacksFrontier/RingTheory/Dualizing/DualizingDerivedHom.lean	448	dropped	prefix of a left-out declaration	omit [e.functor.Additive] in
StacksFrontier/RingTheory/Dualizing/DualizingDerivedHom.lean	522	dropped	prefix of a left-out declaration	open CategoryTheory.MonoidalCategory in
StacksFrontier/RingTheory/Dualizing/Ext.lean	415	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C] in
StacksFrontier/RingTheory/Dualizing/Ext.lean	626	dropped	prefix of a left-out declaration	omit [HasDerivedCategory C] [HasDerivedCategory E] in
StacksFrontier/RingTheory/Dualizing/GorensteinMinimalMultiplicity.lean	183	dropped	prefix of a left-out declaration	omit [IsLocalRing R] in
StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatBaseChangeHomology.lean	121	dropped	names left-out homologicalHomologyFunctor_linear	attribute [local instance] homologicalHomologyFunctor_linear
StacksFrontier/RingTheory/Etale/Basic/FirstProperties.lean	160	dropped	prefix of a left-out declaration	open CategoryTheory Limits in
StacksFrontier/RingTheory/Etale/Basic/FirstProperties.lean	171	dropped	prefix of a left-out declaration	open CategoryTheory Limits in
StacksFrontier/RingTheory/Etale/Basic/FirstProperties.lean	336	dropped	prefix of a left-out declaration	include p in
StacksFrontier/RingTheory/Etale/Basic/FirstProperties.lean	415	dropped	prefix of a left-out declaration	attribute [local instance] Algebra.TensorProduct.rightAlgebra in
StacksFrontier/RingTheory/Etale/Basic/FirstProperties.lean	416	dropped	prefix of a left-out declaration	open Stacks.Cotangent.H1BaseChange in
StacksFrontier/RingTheory/Etale/IndEtaleFibres.lean	171	dropped	prefix of a left-out declaration	omit [IsDirectedOrder ι] [Nonempty ι] in
StacksFrontier/RingTheory/Etale/ModuloPowers.lean	134	dropped	prefix of a left-out declaration	omit [IsLocalRing R] in
StacksFrontier/RingTheory/Etale/ResidueFieldExtension.lean	627	dropped	prefix of a left-out declaration	open IsLocalRing in
StacksFrontier/RingTheory/Etale/ResidueFieldExtension.lean	682	dropped	prefix of a left-out declaration	open IsLocalRing Stacks.Etale.SeparableResidueAtPrime in
StacksFrontier/RingTheory/F6Sweep/LocalCohomologySupportSurjectivity.lean	180	dropped	names left-out smallLocalizationUnit_isLocalizedModule	attribute [local instance] smallLocalizationUnit_isLocalizedModule
StacksFrontier/RingTheory/F6Sweep/LocalCohomologySupportSurjectivity.lean	375	rewritten	attribute command, left-out names taken out: smallLocalizationUnit_isLocalizedModule	attribute [local instance] smallLocalizationUnit_isLocalizedModule
StacksFrontier/RingTheory/F6Sweep/LocalCohomologySupportSurjectivity.lean	398	dropped	names left-out uliftLocalizationUnit_isLocalizedModule	attribute [local instance] uliftLocalizationUnit_isLocalizedModule
StacksFrontier/RingTheory/F6Sweep/LocalCohomologySupportSurjectivity.lean	527	rewritten	attribute command, left-out names taken out: smallLocalizationUnit_isLocalizedModule	attribute [local instance] smallLocalizationUnit_isLocalizedModule
StacksFrontier/RingTheory/F6Sweep/LocalCohomologySupportSurjectivity.lean	966	rewritten	attribute command, left-out names taken out: smallLocalizationUnit_isLocalizedModule	attribute [local instance] smallLocalizationUnit_isLocalizedModule
StacksFrontier/RingTheory/FinitePresentation/ColimitsII/FaithfullyFlatModel.lean	110	dropped	prefix of a left-out declaration	omit [Algebra.FiniteType ℤ R₀] [Algebra.FiniteType R₀ S₀] [Algebra.IsPushout R₀ A S₀ B] in
StacksFrontier/RingTheory/FinitePresentation/ColimitsII/FaithfullyFlatModel.lean	133	dropped	prefix of a left-out declaration	variable (B) in
StacksFrontier/RingTheory/FinitePresentation/ColimitsII/FaithfullyFlatModel.lean	192	dropped	prefix of a left-out declaration	open Algebra.FiniteTypeSystem in
StacksFrontier/RingTheory/FinitePresentation/ColimitsII/FaithfullyFlatModel.lean	211	dropped	prefix of a left-out declaration	attribute [local instance] Algebra.TensorProduct.rightAlgebra in
StacksFrontier/RingTheory/FinitePresentation/FiniteTypeDescent.lean	123	dropped	names left-out isScalarTower_quotient_mvPolynomial	attribute [local instance] isScalarTower_quotient_mvPolynomial
StacksFrontier/RingTheory/FinitePresentation/ModuleDescent/ModuleColimit.lean	169	dropped	prefix of a left-out declaration	omit [IsDirected ι fun x1 x2 ↦ x1 ≤ x2] [Nonempty ι] in
StacksFrontier/RingTheory/Flat/DevissageProjectiveStages.lean	371	dropped	prefix of a left-out declaration	open AlgebraicGeometry in
StacksFrontier/RingTheory/Flat/DevissageProjectiveStages.lean	436	dropped	prefix of a left-out declaration	open AlgebraicGeometry in
StacksFrontier/RingTheory/Flat/DirectLimit.lean	514	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/RingTheory/Flat/DirectLimit.lean	571	dropped	prefix of a left-out declaration	open scoped Classical in
StacksFrontier/RingTheory/Flat/FaithfullyFlat/Descent.lean	340	dropped	prefix of a left-out declaration	include S in
StacksFrontier/RingTheory/Flat/FaithfullyFlat/Descent.lean	356	dropped	prefix of a left-out declaration	include S in
StacksFrontier/RingTheory/Flat/FibreCriterionNilpotent.lean	245	dropped	prefix of a left-out declaration	open IsLocalRing in
StacksFrontier/RingTheory/Flat/FibrewiseCriterion.lean	180	dropped	names left-out tmulComp_tmul	attribute [local simp] tmulComp_tmul
StacksFrontier/RingTheory/Flat/FibrewiseCriterion.lean	242	dropped	names left-out idealMapHom_val	attribute [local simp] idealMapHom_val
StacksFrontier/RingTheory/Flat/FibrewiseCriterion.lean	301	dropped	names left-out quotComp_mk	attribute [local simp] quotComp_mk
StacksFrontier/RingTheory/Flat/FiniteFreeResidueExtension.lean	333	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/Flat/FiniteFreeResidueExtension.lean	352	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/Flat/FiniteFreeResidueExtension.lean	366	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/Flat/FiniteFreeResidueExtension.lean	375	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/Flat/FiniteFreeResidueExtension.lean	413	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/Flat/FiniteFreeResidueExtension.lean	424	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/Flat/GeometricFibresStage.lean	284	dropped	prefix of a left-out declaration	omit [Algebra.FiniteType R₀ S₀] in
StacksFrontier/RingTheory/Flat/LocalCriteria/FibreCriteria.lean	827	dropped	prefix of a left-out declaration	open CategoryTheory Limits IsLocalRing in
StacksFrontier/RingTheory/Flat/LocalCriteria/TorAndNilpotentDescent.lean	149	dropped	prefix of a left-out declaration	omit [PreservesFiniteColimits F] in
StacksFrontier/RingTheory/Flat/Nilpotent.lean	300	dropped	prefix of a left-out declaration	open CategoryTheory Limits in
StacksFrontier/RingTheory/Flat/OpenFlatLocus.lean	1000	dropped	prefix of a left-out declaration	omit [Module.Finite S₀ P] [Algebra.FiniteType ℤ R₀] [Algebra.FiniteType R₀ S₀] in
StacksFrontier/RingTheory/Flat/ShortExact.lean	77	dropped	prefix of a left-out declaration	open TensorProduct in
StacksFrontier/RingTheory/Flat/ShortExact.lean	94	dropped	prefix of a left-out declaration	open TensorProduct in
StacksFrontier/RingTheory/Flat/ShortExact.lean	169	dropped	prefix of a left-out declaration	open TensorProduct in
StacksFrontier/RingTheory/Flat/UniversallyExact.lean	129	rewritten	variable command, 1 binder(s) removed: names left-out DirectedSES	variable {ι : Type v} [Preorder ι]
StacksFrontier/RingTheory/GRing/Criteria.lean	339	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/GeometricallyIntegral/FibrewiseDense.lean	596	dropped	prefix of a left-out declaration	omit [Algebra.FiniteType A B] in
StacksFrontier/RingTheory/GeometricallyReduced/Basic.lean	122	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1456	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1473	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1491	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1493	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1522	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1588	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1658	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean	1659	dropped	prefix of a left-out declaration	set_option maxHeartbeats 600000 in
StacksFrontier/RingTheory/GeometricallyRegular/PurelyInseparableCriterion.lean	338	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	168	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Veronese.veroneseGrading	variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	176	dropped	names left-out Stacks.Veronese.veroneseGrading	omit [GradedRing 𝒜] [GradedRing (veroneseGrading 𝒜 d)] in
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	184	dropped	names left-out Stacks.Veronese.veroneseGrading	omit [GradedRing 𝒜] [GradedRing (veroneseGrading 𝒜 d)] in
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	197	dropped	names left-out Stacks.Veronese.veroneseGrading	omit [AddSubgroupClass σ A] [GradedRing 𝒜] [GradedRing (veroneseGrading 𝒜 d)] in
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	204	dropped	names left-out Stacks.Veronese.veroneseGrading	omit [GradedRing 𝒜] [GradedRing (veroneseGrading 𝒜 d)] in
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	218	dropped	names left-out Stacks.Veronese.veroneseGrading	omit [GradedRing (veroneseGrading 𝒜 d)] in
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	223	dropped	names left-out Stacks.Veronese.veroneseGrading	omit [GradedRing (veroneseGrading 𝒜 d)] in
StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean	229	dropped	names left-out Stacks.Veronese.veroneseGrading	omit [GradedRing (veroneseGrading 𝒜 d)] in
StacksFrontier/RingTheory/HilbertFunction/PolynomialQuotient.lean	478	dropped	prefix of a left-out declaration	open Polynomial Filter in
StacksFrontier/RingTheory/HilbertFunction/PolynomialQuotient.lean	502	dropped	prefix of a left-out declaration	open Polynomial Filter in
StacksFrontier/RingTheory/HilbertFunction/PolynomialQuotient.lean	526	dropped	prefix of a left-out declaration	open Polynomial Filter in
StacksFrontier/RingTheory/HilbertFunction/PolynomialQuotient.lean	547	dropped	prefix of a left-out declaration	open Polynomial Filter in
StacksFrontier/RingTheory/HomogeneousLocalization/AwayFlatOverBase.lean	144	dropped	prefix of a left-out declaration	include h0 in
StacksFrontier/RingTheory/HomogeneousLocalization/DegreeZero/Construction.lean	99	rewritten	variable command, 1 binder(s) removed: listed in tools/cut-binders.tsv or mentions removed variables	variable (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
StacksFrontier/RingTheory/HomogeneousLocalization/DegreeZero/Construction.lean	180	dropped	prefix of a left-out declaration	set_option linter.unusedSectionVars false in
StacksFrontier/RingTheory/HomogeneousLocalization/GradedLocalizedModule.lean	253	dropped	prefix of a left-out declaration	omit [AddSubgroupClass τ M] [Decomposition 𝒨] in
StacksFrontier/RingTheory/HomogeneousLocalization/GradedLocalizedModule.lean	268	dropped	prefix of a left-out declaration	omit [Decomposition 𝒨] in
StacksFrontier/RingTheory/Ideal/Over/HeightOne.lean	318	dropped	prefix of a left-out declaration	open Stacks.PrimesOver.CodimensionOneFibre in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	191	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	372	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	378	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	385	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	401	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	410	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	431	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean	491	dropped	prefix of a left-out declaration	open scoped TensorProduct in
StacksFrontier/RingTheory/KrullAkizuki/IntermediateRingNoetherian.lean	89	dropped	prefix of a left-out declaration	omit [IsDomain R] in
StacksFrontier/RingTheory/KrullAkizuki/IntermediateRingNoetherian.lean	105	dropped	prefix of a left-out declaration	include K instAlgRK instFR instAlgKL instFin instTower in
StacksFrontier/RingTheory/KrullAkizuki/IntermediateRingNoetherian.lean	681	dropped	prefix of a left-out declaration	include K instAlgRK instFR instAlgKL instFin instTower in
StacksFrontier/RingTheory/KrullAkizuki/IntermediateRingNoetherian.lean	682	dropped	prefix of a left-out declaration	open Pointwise in
StacksFrontier/RingTheory/LocalCohomology/BaseChangeGeneralSupport/ComparisonMap.lean	48	dropped	names left-out extendScalars_isLeftAdjoint	attribute [local instance] extendScalars_isLeftAdjoint
StacksFrontier/RingTheory/LocalCohomology/BaseChangeGeneralSupport/ComparisonMap.lean	55	dropped	names left-out extendScalars_additive	attribute [local instance] extendScalars_additive
StacksFrontier/RingTheory/LocalCohomology/BaseChangeGeneralSupport/ComparisonMap.lean	225	dropped	names left-out mapDerivedCategory_isLeftAdjoint	attribute [local instance] mapDerivedCategory_isLeftAdjoint
StacksFrontier/RingTheory/LocalCohomology/HigherDegree/CohomologyWithSupportComparison.lean	179	dropped	open of namespaces not in the extract: Stacks.Cohomology.SectionsWithSupport	open Stacks.Cohomology.SectionsWithSupport
StacksFrontier/RingTheory/LocalCohomology/HigherDegree/CohomologyWithSupportComparison.lean	180	dropped	open of namespaces not in the extract: Stacks.LocalCohomologyTilde	open Stacks.LocalCohomologyTilde
StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle/Sections.lean	213	dropped	prefix of a left-out declaration	variable {F} in
StacksFrontier/RingTheory/LocalProperties/StandardCover.lean	137	dropped	prefix of a left-out declaration	open TensorProduct in
StacksFrontier/RingTheory/LocalProperties/StandardCover.lean	138	dropped	prefix of a left-out declaration	attribute [local instance] Algebra.TensorProduct.rightAlgebra in
StacksFrontier/RingTheory/LocalRing/FiniteModification.lean	946	dropped	prefix of a left-out declaration	open IsLocalRing in
StacksFrontier/RingTheory/LocalRing/ProjectiveDimension.lean	166	dropped	prefix of a left-out declaration	open CategoryTheory Limits in
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/BaseChange.lean	327	dropped	prefix of a left-out declaration	set_option maxHeartbeats 800000 in
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/MainTheorem.lean	587	dropped	prefix of a left-out declaration	omit [Algebra R S] in
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/MainTheorem.lean	600	dropped	prefix of a left-out declaration	omit [Algebra R S] in
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/MainTheorem.lean	615	dropped	prefix of a left-out declaration	omit [Algebra R S] in
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/MainTheorem.lean	662	dropped	prefix of a left-out declaration	omit [Algebra R S] in
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/MainTheorem.lean	701	dropped	prefix of a left-out declaration	omit [Algebra R S] in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	102	dropped	prefix of a left-out declaration	include p in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	113	dropped	prefix of a left-out declaration	include p in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	134	dropped	prefix of a left-out declaration	omit [∀ i, (σ i).IsPrime] in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	135	dropped	prefix of a left-out declaration	include p hsurj in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	140	dropped	prefix of a left-out declaration	include p in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	157	dropped	prefix of a left-out declaration	omit [∀ i, (σ i).IsPrime] in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	158	dropped	prefix of a left-out declaration	include p in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	167	dropped	prefix of a left-out declaration	omit [∀ i, (σ i).IsPrime] in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	168	dropped	prefix of a left-out declaration	include hmem hinj in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	176	dropped	prefix of a left-out declaration	include p hfin in
StacksFrontier/RingTheory/MinimalPrimes/Localization.lean	200	dropped	prefix of a left-out declaration	include p hfin hmem hinj in
StacksFrontier/RingTheory/MinimalPrimes/Reduced.lean	307	dropped	prefix of a left-out declaration	open Ideal in
StacksFrontier/RingTheory/Module/DirectLimit/FinitePresentation.lean	214	dropped	prefix of a left-out declaration	omit [DirectedSystem S fun i j h ↦ ⇑(f i j h)] [∀ j, IsScalarTower A (S j) R] [Algebra A R] in
StacksFrontier/RingTheory/Module/DirectLimit/FinitePresentation.lean	215	dropped	prefix of a left-out declaration	include f hf hsurj in
StacksFrontier/RingTheory/Module/DirectLimit/FinitePresentation.lean	223	dropped	prefix of a left-out declaration	omit [DirectedSystem S fun i j h ↦ ⇑(f i j h)] [∀ j, IsScalarTower A (S j) R] [Algebra A R] in
StacksFrontier/RingTheory/Module/DirectLimit/FinitePresentation.lean	224	dropped	prefix of a left-out declaration	include f hf hsurj in
StacksFrontier/RingTheory/Module/DirectLimit/FinitePresentation.lean	245	dropped	prefix of a left-out declaration	include hf in
StacksFrontier/RingTheory/Module/DirectLimit/FinitePresentation.lean	253	dropped	prefix of a left-out declaration	include hR in
StacksFrontier/RingTheory/Module/DirectLimit/FinitePresentation.lean	260	dropped	prefix of a left-out declaration	include hR in
StacksFrontier/RingTheory/Module/Projective/Lifting.lean	431	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/RingTheory/Module/Projective/Lifting.lean	473	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/RingTheory/Module/Projective/Lifting.lean	503	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/RingTheory/Module/Projective/Lifting.lean	544	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/RingTheory/Module/Projective/Lifting.lean	839	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/RingTheory/MvPolynomial/HypersurfaceDimension.lean	136	dropped	prefix of a left-out declaration	omit [Finite ι] in
StacksFrontier/RingTheory/MvPolynomial/LinearSubspaceDimension.lean	352	dropped	prefix of a left-out declaration	omit [Fintype τ] in
StacksFrontier/RingTheory/Nagata/Basic.lean	217	dropped	prefix of a left-out declaration	omit [IsDomain R] in
StacksFrontier/RingTheory/Nagata/Basic.lean	349	dropped	prefix of a left-out declaration	set_option linter.unusedSectionVars false in
StacksFrontier/RingTheory/Nagata/Basic.lean	409	dropped	prefix of a left-out declaration	omit [IsDomain R] in
StacksFrontier/RingTheory/Nagata/Basic.lean	445	dropped	prefix of a left-out declaration	omit [IsDomain R] in
StacksFrontier/RingTheory/Nagata/Descent.lean	357	dropped	prefix of a left-out declaration	open Stacks.GeometricallyReduced.Separability in
StacksFrontier/RingTheory/Nagata/Japanese/NagataScheme.lean	489	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/NaiveCotangent/Localization.lean	168	dropped	prefix of a left-out declaration	omit [IsScalarTower R S T] in
StacksFrontier/RingTheory/NaiveCotangent/Localization.lean	1239	dropped	prefix of a left-out declaration	include M in
StacksFrontier/RingTheory/NaiveCotangent/Localization.lean	1242	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/NaiveCotangent/Localization.lean	1278	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/NaiveCotangent/Localization.lean	1315	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/NaiveCotangent/Localization.lean	1515	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	192	dropped	prefix of a left-out declaration	open Submodule LinearMap in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	305	dropped	prefix of a left-out declaration	open Submodule LinearMap in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	404	dropped	prefix of a left-out declaration	open Submodule LinearMap in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	531	dropped	prefix of a left-out declaration	open Matrix in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	625	dropped	prefix of a left-out declaration	open Matrix in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	643	dropped	prefix of a left-out declaration	open Ring in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	717	dropped	prefix of a left-out declaration	open Matrix in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	811	dropped	prefix of a left-out declaration	open Matrix in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	2210	dropped	prefix of a left-out declaration	set_option linter.deprecated false in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	2390	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	2630	dropped	prefix of a left-out declaration	set_option linter.deprecated false in
StacksFrontier/RingTheory/OrderOfVanishing/Norm.lean	2742	dropped	prefix of a left-out declaration	set_option linter.deprecated false in
StacksFrontier/RingTheory/Regular/Ideal.lean	249	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Regular/Ideal.lean	260	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Regular/RegularRingHom.lean	554	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Regular/RegularRingHom.lean	994	dropped	prefix of a left-out declaration	omit [q.IsPrime] in
StacksFrontier/RingTheory/RegularLocalRing/Colimit.lean	199	dropped	prefix of a left-out declaration	omit [IsDirectedOrder J] in
StacksFrontier/RingTheory/RegularLocalRing/Colimit.lean	267	dropped	prefix of a left-out declaration	omit [IsDirectedOrder J] in
StacksFrontier/RingTheory/RegularLocalRing/Colimit.lean	273	dropped	prefix of a left-out declaration	omit [IsDirectedOrder J] in
StacksFrontier/RingTheory/RegularLocalRing/MaximalCohenMacaulay.lean	1997	dropped	prefix of a left-out declaration	open IsLocalRing RingTheory.Sequence in
StacksFrontier/RingTheory/RegularLocalRing/MaximalCohenMacaulay.lean	2021	dropped	prefix of a left-out declaration	open IsLocalRing RingTheory.Sequence in
StacksFrontier/RingTheory/Rig/FlatIsLocal.lean	95	dropped	open of namespaces not in the extract: TopologicalRing	open TopologicalRing
StacksFrontier/RingTheory/Rig/FlatIsLocal.lean	111	rewritten	variable command, 1 binder(s) removed: names left-out TopologicalRing.IsIdealOfDefinition	variable {B A : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
StacksFrontier/RingTheory/Rig/FlatIsLocal.lean	123	dropped	prefix of a left-out declaration	omit [IsNoetherianRing B] in
StacksFrontier/RingTheory/Rig/FlatIsLocal.lean	137	dropped	prefix of a left-out declaration	omit [IsNoetherianRing B] in
StacksFrontier/RingTheory/Rig/FlatIsLocal.lean	153	dropped	prefix of a left-out declaration	omit [IsNoetherianRing B] in
StacksFrontier/RingTheory/Rig/FlatIsLocal.lean	178	dropped	removed variables taken out: hI	include hI hIadic in
StacksFrontier/RingTheory/Rig/FlatIsLocal.lean	186	dropped	removed variables taken out: hI	include hI hIadic in
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/RegularIsQuasiRegular.lean	103	dropped	prefix of a left-out declaration	open scoped Pointwise in
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/RegularIsQuasiRegular.lean	687	dropped	prefix of a left-out declaration	omit [CommRing R] in
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/RegularIsQuasiRegular.lean	695	dropped	prefix of a left-out declaration	omit [CommRing R] in
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/RegularIsQuasiRegular.lean	704	dropped	prefix of a left-out declaration	omit [CommRing R] in
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/RegularIsQuasiRegular.lean	721	dropped	prefix of a left-out declaration	omit [CommRing R] in
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/RegularIsQuasiRegular.lean	738	dropped	prefix of a left-out declaration	omit [CommRing R] in
StacksFrontier/RingTheory/Sequence/Regular/Basic.lean	657	dropped	prefix of a left-out declaration	open RingTheory.Sequence in
StacksFrontier/RingTheory/Serre/Defs.lean	222	dropped	prefix of a left-out declaration	omit [Module.Finite R M] in
StacksFrontier/RingTheory/Serre/Defs.lean	223	dropped	prefix of a left-out declaration	open Module.associatedPrimes in
StacksFrontier/RingTheory/Serre/Defs.lean	246	dropped	prefix of a left-out declaration	omit [Module.Finite R M] in
StacksFrontier/RingTheory/Smooth/GenericFibrePoint.lean	120	dropped	prefix of a left-out declaration	variable (R B) in
StacksFrontier/RingTheory/Spectrum/Prime/Specialization.lean	455	dropped	prefix of a left-out declaration	open Topology in
StacksFrontier/RingTheory/Spectrum/Prime/Specialization.lean	466	dropped	prefix of a left-out declaration	open Topology in
StacksFrontier/RingTheory/Spectrum/Prime/Specialization.lean	478	dropped	prefix of a left-out declaration	open Topology in
StacksFrontier/RingTheory/Spectrum/Prime/Specialization.lean	496	dropped	prefix of a left-out declaration	open Topology in
StacksFrontier/RingTheory/Spectrum/Prime/Specialization.lean	547	dropped	prefix of a left-out declaration	open Topology in
StacksFrontier/RingTheory/Support/Basic.lean	228	dropped	prefix of a left-out declaration	open PrimeSpectrum in
StacksFrontier/RingTheory/Support/Finite.lean	139	dropped	prefix of a left-out declaration	open Module PrimeSpectrum in
StacksFrontier/RingTheory/Support/Finite.lean	160	dropped	prefix of a left-out declaration	open Module PrimeSpectrum in
StacksFrontier/RingTheory/Tor/TorOneBaseChange.lean	272	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/Tor/TorOneBaseChange.lean	386	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency false in
StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/GenerationCriteria.lean	248	dropped	prefix of a left-out declaration	attribute [local instance] Algebra.TensorProduct.rightAlgebra in
StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/GenerationCriteria.lean	267	dropped	prefix of a left-out declaration	open Polynomial in
StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/PowerConditions.lean	384	dropped	prefix of a left-out declaration	omit [Algebra k' Ω] [IsScalarTower k k' Ω] in
StacksFrontier/Topology/Constructible/InConstructible.lean	148	dropped	prefix of a left-out declaration	omit [TopologicalSpace X] in
StacksFrontier/Topology/Dimension/LocalDimensionComponents.lean	70	dropped	prefix of a left-out declaration	omit [TopologicalSpace X] in
StacksFrontier/Topology/Dimension/LocalDimensionComponents.lean	237	dropped	prefix of a left-out declaration	omit hN in
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechComplexOfAFiniteFamily.lean	77	dropped	prefix of a left-out declaration	omit [HasCoproducts.{w} A] in
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechComplexOfAFiniteFamily.lean	134	dropped	prefix of a left-out declaration	omit [HasProducts.{w} A] [HasCoproducts.{w} A] [Preadditive A] [HasFiniteProducts C] in
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechComplexOfAFiniteFamily.lean	141	dropped	prefix of a left-out declaration	omit [HasProducts.{w} A] [Preadditive A] [HasFiniteProducts C] [Finite T] in
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechComplexOfAFiniteFamily.lean	152	dropped	prefix of a left-out declaration	omit [HasFiniteProducts C] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/ExtendedHomologyDelta.lean	74	dropped	prefix of a left-out declaration	omit [HasDerivedCategory B] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/ExtendedHomologyDelta.lean	116	dropped	prefix of a left-out declaration	omit [HasDerivedCategory B] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/ExtendedHomologyDelta.lean	312	dropped	prefix of a left-out declaration	omit [HasDerivedCategory B] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	85	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	93	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	112	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	123	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	154	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	177	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	185	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	197	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	221	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	256	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	287	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	297	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [EnoughInjectives A] in
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	335	dropped	prefix of a left-out declaration	omit [EnoughInjectives A] [HasDerivedCategory B] [F.rightDerivedFunctorPlus.CommShift ℤ]
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	345	dropped	prefix of a left-out declaration	omit [EnoughInjectives A] [HasDerivedCategory B] [F.rightDerivedFunctorPlus.CommShift ℤ]
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean	358	dropped	prefix of a left-out declaration	omit [EnoughInjectives A] [HasDerivedCategory B] [F.rightDerivedFunctorPlus.CommShift ℤ]
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedEffaceability/EffaceabilityInput.lean	68	dropped	open of namespaces not in the extract: Stacks.Cohomology.CechDerived	open Stacks.Cohomology.CechDerived
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedEffaceability/EffaceabilityInput.lean	74	rewritten	variable command, 1 binder(s) removed: names left-out CechOpenCover	variable {Y : TopCat} (R : (Opens Y)ᵒᵖ ⥤ RingCat) (𝒰 : CechOpenCover Y)
StacksFrontier/Topology/Sheaves/Cohomology/CechOfPresheavesOfModules/TermFunctorExactness.lean	199	rewritten	variable command, 1 binder(s) removed: names left-out CechOpenCover	variable (R : (Opens X)ᵒᵖ ⥤ RingCat) (𝒰 : CechOpenCover X)
StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/InjectiveVanishing.lean	181	dropped	prefix of a left-out declaration	omit [UnivLE.{uI, uM}] in
StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/AcyclicCovering.lean	67	rewritten	open, left-out names taken out: exactAt_mapHomologicalComplex mono_iso_hom exactAt_cochainComplex	open Stacks.Cohomology.CechTotalComparison (exactAt_mapHomologicalComplex extendXIso_naturality
StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/ComparisonToDerivedSections.lean	75	rewritten	open, left-out names taken out: exactAt_cochainComplex inducesIsoKernel_extendZeroInclusion	open Stacks.Cohomology.CechTotalComparison (resolutionAug resolutionAug_comp_d
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/CoveringResolution.lean	288	dropped	names left-out CoveringResolution.hasHomology	attribute [instance] CoveringResolution.hasHomology
StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisDegreeOne.lean	733	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisDegreeOne.lean	748	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisDegreeOne.lean	767	dropped	prefix of a left-out declaration	set_option synthInstance.maxHeartbeats 200000 in
StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisForAbelianSheaves.lean	64	rewritten	open, left-out names taken out: isIso_colimit_post_H'functor_of_isCompact	open Stacks.Cohomology.AbelianColimit (abSections H'functor CechToCohomologyOnBasis
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ClosedMapIso.lean	142	dropped	prefix of a left-out declaration	include hZ hSep ih hS hinj in
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ClosedMapIso.lean	219	dropped	prefix of a left-out declaration	include hZ hSep in
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ClosedMapIso.lean	244	dropped	prefix of a left-out declaration	include hZ hSep in
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/CohomologyOfClosedMap.lean	462	dropped	prefix of a left-out declaration	omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/CohomologyOfClosedMap.lean	463	dropped	prefix of a left-out declaration	attribute [local instance 2000]
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/SubsetSections.lean	78	dropped	open of namespaces not in the extract: Stacks.GermPullbackComparison	open Stacks.GermPullbackComparison (pullbackToGerm pullbackToGerm_unit pullbackToGerm_isIso)
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/Composition.lean	328	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w₁} (ModuleSheaves X)] [HasDerivedCategory.{w₂} (ModuleSheaves Y)]
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/Composition.lean	338	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{w₁} (ModuleSheaves X)] [HasDerivedCategory.{w₂} (ModuleSheaves Y)]
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatResolvingDatum.lean	192	dropped	prefix of a left-out declaration	include hinv in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatResolvingDatum.lean	202	dropped	prefix of a left-out declaration	include hinv in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatResolvingDatum.lean	218	dropped	prefix of a left-out declaration	include hinv in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatResolvingDatum.lean	237	dropped	prefix of a left-out declaration	include hinv in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComplexCoherence.lean	86	rewritten	attribute command, left-out names taken out: symmetricModules monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes	attribute [local instance] monoidalModules symmetricModules monoidalPreadditiveModules
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/Composition.lean	189	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{wX} (ModuleSheaves X)] in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/Composition.lean	197	dropped	prefix of a left-out declaration	omit [HasDerivedCategory.{wX} (ModuleSheaves X)] in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ConnectivityOnABasis.lean	118	dropped	prefix of a left-out declaration	include hB in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ConnectivityOnABasis.lean	136	dropped	prefix of a left-out declaration	include hB in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ConnectivityOnABasis.lean	161	dropped	open of left-out declarations only	open Stacks.SheafOfModules (homSheafComplex homSheafObject isKInjective_homSheafComplex
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ConnectivityOnABasis.lean	265	dropped	prefix of a left-out declaration	include hB in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ConnectivityOnABasis.lean	283	dropped	prefix of a left-out declaration	include hB in
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/PullbackPushforwardAdjunction.lean	370	dropped	prefix of a left-out declaration	include hP hinv in
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianDerivedBaseChangeCriteria.lean	359	dropped	prefix of a left-out declaration	omit [NatTrans.CommShift τ ℤ] in
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/DerivedSectionsOfAPushforward.lean	165	dropped	prefix of a left-out declaration	omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/LocalizationComparison.lean	496	rewritten	attribute command, left-out names taken out: moduleRestrictionRightDerivedFunctorPlusUnit_isIso	attribute [local instance] moduleRestriction_preservesHomology
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean	1046	rewritten	attribute command, left-out names taken out: homologyDerivedUnit_isDerived_self	attribute [local instance] homologyDerivedUnit_isDerived_self homologyDerivedUnit_isDerived
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedMonoidalStructure.lean	121	dropped	prefix of a left-out declaration	omit [MonoidalCategory C] [MonoidalCategory D] [P.IsMonoidal] in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedMonoidalStructure.lean	583	dropped	prefix of a left-out declaration	open AlgebraicGeometry in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedMonoidalStructure.lean	594	dropped	prefix of a left-out declaration	open AlgebraicGeometry in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedMonoidalStructure.lean	603	dropped	prefix of a left-out declaration	open AlgebraicGeometry in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedRestrictionToOpens.lean	199	dropped	prefix of a left-out declaration	omit [HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}] in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedRestrictionToOpens.lean	263	dropped	prefix of a left-out declaration	omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	212	dropped	prefix of a left-out declaration	include ht in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	293	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	429	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	435	dropped	prefix of a left-out declaration	include ht in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	456	dropped	prefix of a left-out declaration	include ht in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	477	dropped	prefix of a left-out declaration	include ht in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	549	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	555	dropped	prefix of a left-out declaration	include hs in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	564	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	570	dropped	prefix of a left-out declaration	include hs in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	594	dropped	prefix of a left-out declaration	include hs in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	613	dropped	prefix of a left-out declaration	include hs in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	634	dropped	prefix of a left-out declaration	include hs in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	711	dropped	prefix of a left-out declaration	omit [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	747	dropped	prefix of a left-out declaration	include hP hsr hfac in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	784	dropped	prefix of a left-out declaration	include hP hsr in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	817	dropped	prefix of a left-out declaration	include hP hsr hfac in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	840	dropped	prefix of a left-out declaration	include hP hsr hfac in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	860	dropped	prefix of a left-out declaration	include hP hsr hfac in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean	889	dropped	prefix of a left-out declaration	include hP hsr in
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/InternalHomSheafAsSheafHom.lean	65	dropped	open of namespaces not in the extract: Stacks.SheafOfModules.SheafHomStalk	open Stacks.SheafOfModules.SheafHomStalk
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomKFlat.lean	203	dropped	prefix of a left-out declaration	omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomKFlatSite.lean	78	rewritten	attribute command, left-out names taken out: curriedTensorAdditive	attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean	65	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean	97	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean	112	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean	149	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean	163	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean	175	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean	185	dropped	prefix of a left-out declaration	omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
StacksFrontier/Topology/Sheaves/Cohomology/Leray/AbelianSheafSpectralSequence.lean	249	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Cohomology.Leray.FirstQuadrantAbutment	variable {E : CohomologicalSpectralSequenceNat C 2} {H : ℕ → C} (D : FirstQuadrantAbutment E H)
StacksFrontier/Topology/Sheaves/Cohomology/Locality/AbelianCohomologySheafOnSections.lean	244	dropped	prefix of a left-out declaration	omit [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}] in
StacksFrontier/Topology/Sheaves/Cohomology/Locality/CohomologyVanishesLocally.lean	257	dropped	prefix of a left-out declaration	omit [EnoughInjectives (SheafOfModules R)] in
StacksFrontier/Topology/Sheaves/Cohomology/Locality/CohomologyVanishesLocally.lean	298	dropped	prefix of a left-out declaration	omit [EnoughInjectives (SheafOfModules R)] in
StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/ComparisonAndDegreeZero.lean	301	dropped	prefix of a left-out declaration	omit [EnoughInjectives B] in
StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/ComparisonAndDegreeZero.lean	311	dropped	prefix of a left-out declaration	omit [EnoughInjectives B] in
StacksFrontier/Topology/Sheaves/Cohomology/ModulePushforwardComparison/HigherDirectImages.lean	185	dropped	prefix of a left-out declaration	open Stacks.Cohomology.HigherDirectImagePresheaf in
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/BasicProperties.lean	156	dropped	prefix of a left-out declaration	open scoped ZeroObject in
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/ClosedSupportPerfect.lean	105	rewritten	open, left-out names taken out: extensionByZeroToDerivedPushforward isIso_extensionByZeroToDerivedPushforward_app_of_supported isZero_sheafOfModules_of_stalk_isZero isZero_jStar_obj_of_stalk_isZero isZero_stalk_jShriek_of_supported cohomologySupportedOn_jShriek cohomologySupportedOn_of_iso isZero_derived_restrict_compl_of_supported	open Stacks.Cohomology.PushforwardRestriction (extensionByZeroToDerivedPushforward
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/Triangles.lean	184	dropped	prefix of a left-out declaration	open AlgebraicGeometry.RingedSpace.PseudoCoherence in
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/Triangles.lean	211	dropped	prefix of a left-out declaration	open AlgebraicGeometry.RingedSpace.PseudoCoherence in
StacksFrontier/Topology/Sheaves/Cohomology/SpectralLimitVertex/VanishingFromCechAcyclicity.lean	175	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Cohomology.SpectralLimit.SpectralAbelianSheafSystem	variable {J : Type u} [SmallCategory J] [IsCofiltered J]
StacksFrontier/Topology/Sheaves/Cohomology/SpectralSpaceLimit/CohomologyOnACofilteredLimit.lean	388	rewritten	variable command, 1 binder(s) removed: names left-out Stacks.Cohomology.SpectralLimit.SpectralAbelianSheafSystem	variable {K : Type v} [Category.{v'} K] [IsCofiltered K]
StacksFrontier/Topology/Sheaves/Cohomology/Vanishing/SpectralSpaces.lean	254	dropped	prefix of a left-out declaration	omit [SpectralSpace X] in
StacksFrontier/Topology/Sheaves/Functors/Module/SemilinearStalk.lean	38	rewritten	open of namespaces not in the extract: Stacks.PresheafOfModules.Pullback	open CategoryTheory TopologicalSpace Limits Opposite Stacks.PresheafOfModules.Pullback
StacksFrontier/Topology/Sheaves/Functors/Module/SemilinearStalk.lean	183	dropped	open of namespaces not in the extract: InverseImageModules	open InverseImageModules
StacksFrontier/Topology/Sheaves/Functors/Module/SheafAdjunctionOverPushforward.lean	103	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency.types false in
StacksFrontier/Topology/Sheaves/Functors/Module/SheafAdjunctionOverPushforward.lean	117	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency.types false in
StacksFrontier/Topology/Sheaves/Glueing/AlgebraicStructure.lean	304	rewritten	variable command, 1 binder(s) removed: names left-out TopCat.Sheaf.ModuleGlueData	variable {R : Type u} [Ring R] {ι : Type u} {U : ι → Opens X} (D : ModuleGlueData R X U)
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	77	dropped	variable command, every binder removed: names left-out TopCat.Presheaf.ExtensionByInitial.sp	variable (F : Presheaf C (sp U))
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	79	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	107	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	197	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	306	dropped	prefix of a left-out declaration	open Classical in
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	605	dropped	prefix of a left-out declaration	omit [HasInitial C] in
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	615	dropped	prefix of a left-out declaration	open ExtensionByInitial in
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean	634	dropped	prefix of a left-out declaration	open ExtensionByInitial in
StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleAdjunction.lean	167	dropped	prefix of a left-out declaration	set_option backward.isDefEq.respectTransparency.types false in
StacksFrontier/Topology/Sober/Soberification.lean	362	dropped	prefix of a left-out declaration	omit [T0Space Y] in
StacksFrontier/Topology/Sober/Soberification.lean	374	dropped	prefix of a left-out declaration	omit [T0Space Y] in
StacksFrontier/Topology/Sober/Soberification.lean	383	dropped	prefix of a left-out declaration	omit [T0Space Y] in
StacksFrontier/Topology/Sober/Soberification.lean	391	dropped	prefix of a left-out declaration	omit [QuasiSober Y] [T0Space Y] in
StacksFrontier/Topology/Sober/Soberification.lean	426	dropped	prefix of a left-out declaration	omit [T0Space Y] in
StacksFrontier/Topology/Sober/Soberification.lean	436	dropped	prefix of a left-out declaration	omit [T0Space Y] in
StacksFrontier/Topology/Spectral/ConstructibleTopology.lean	182	dropped	prefix of a left-out declaration	open WithConstructibleTopology in
StacksFrontier/Topology/Spectral/QuasiCompactOpenInter.lean	313	dropped	prefix of a left-out declaration	omit [TopologicalSpace X] in
StacksFrontier/Topology/Spectral/QuasiCompactOpenInter.lean	329	dropped	prefix of a left-out declaration	omit [TopologicalSpace X] in
StacksFrontier/Topology/Spectral/QuasiCompactOpenInter.lean	336	dropped	prefix of a left-out declaration	omit [TopologicalSpace X] in
```
