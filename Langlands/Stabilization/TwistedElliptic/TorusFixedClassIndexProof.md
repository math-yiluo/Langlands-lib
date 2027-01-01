# Comparing the adelic index with the index on invariant classes

`torusFixedClassIndex` proves `TorusFixedClassIndexStatement` by computing
the index of $\pi I_B$ in $C_H^0$ in two ways. Here $I_T$ denotes the image
of $T(\mathbb A_F)$ in the fixed geometric adelic classes $C_T^0$. Write
$s_T=\#\operatorname{ShaOne}(T)$ and use $D,E,N$ as in `TorusFixedClassIndex`.

By `TorusFixedBoundary`, the map from $H(\mathbb A_F)$ to $C_H^0$ has kernel
$H(F)$ and image of index $s_H$. Naturality sends the adelic image of $B$
to $\pi I_B$. Applying the subgroup image index formula gives
$[C_H^0:\pi I_B]=D s_H$ (`index_image`).

The exactness theorem `TorusResolution.TorusQuotient.classes_exact` supplies
exactness on geometric classes. An invariant element in the kernel has a
unique preimage in the classes of $K$, which must therefore be invariant.
Thus the kernel on $C_B^0$ is $k C_K^0$. Put $J=I_B\,k C_K^0$. The same
image index formula applied to the map of fixed classes gives

$$ [C_H^0:\pi I_B]=[C_B^0:J]N. $$

The relative index $[J:I_B]$ equals $[C_K^0:k^{-1}(I_B)]$ by restriction to
the image and pullback along $k$. Also $I_K\subseteq k^{-1}(I_B)$ by
naturality. Multiplying indices in these two towers gives

$$ [C_H^0:\pi I_B] [C_K^0:I_K]
   =[k^{-1}(I_B):I_K] [C_B^0:I_B] N. $$

This is the calculation in `index_identity`. By `FixedBoundary.relative_index`
and `CentralSequence.liftingIndex_eq_card`, the first factor on the right
is $E$. Substituting $[C_T^0:I_T]=s_T$ and the first count yields
$D s_K s_H=E s_B N$. No cancellation of a possibly infinite index occurs.
