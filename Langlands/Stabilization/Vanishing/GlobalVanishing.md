# Vanishing for a Levi without correspondence

`GlobalVanishingStatement` states James Arthur, *A stable trace formula I.
General expansions*, §9, Theorem 9.1 (pp. 114–115) and Corollary 9.4
(pp. 128–129), with the induction, transfer, splitting and arithmetic
inputs explicit.

Let $F$ be a number field and $G$ a global $K$-group with no quasi-split
component, so $\varepsilon(G)=0$. Fix central data $(Z,\zeta)$ and a
quasi-split inner twist $G^*$. For the rational Levi inclusion
$r:R\to G^*$ suppose `¬ ComesFrom S.twist r`. This excludes simultaneous
Levi transport to any component of $G$ in the enlarged multiple group,
as in Corollary 4.2. The global place set includes all archimedean places,
so it is nonempty. `GlobalTests J T` includes the conditions away from
$V$ on the group, levels and character and the presentation of the Hecke
space on the central height domain.

`LeviDatum` supplies the Levi condition, corresponding central data, an
elliptic datum $R'$ unramified outside $V$ and the auxiliary extension
with its stable indices. `Marking` supplies the induced data on the whole
marked coset. See `GlobalLevi` and `GlobalForms` for the relative weight,
canonical transfer from $G$ and zero transfer at irrelevant data. In
particular there is no hypothesis of a lift of $R'$ to $G$.

For all $f\in\mathcal H(G,V,\zeta)$ the two conclusions are
$$
 I_R^{\mathcal E}(\sigma',f)=0,\qquad I_R^{\mathcal E}(\psi',f)=0.
$$
The first ranges over the stable geometric basis $\Delta$ and uses the
geometric induction and splitting data. The second ranges over the
stable spectral basis $\Phi$ and uses its own induction and splitting
data. Thus either conclusion can be used without supplying the other's
weighted forms or splitting formulas. `GlobalSplitting` details the
one-step local assumptions, their induction hypotheses and the passage
from products. Its `rows` input includes the localized Levis, dual centre
models, character and transfer laws of `RelevantTuples`, `LeviObstruction`
and `LeviTranslation`. These are external data for realizing the global
argument. The statement does not assert their existence.
