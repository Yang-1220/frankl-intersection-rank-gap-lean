# Weighted Frankl under a genuine intersection-rank gap

Private complete analytic theorem for an arbitrary-size class, 16 December 2026 UTC. Project initiated and coordinated by Yang Chen, AI derivation. The proof uses the exact one-hole singleton/block exchange logic of `Tight-One-Hole-Singleton-Exchange.md` SHA `069cf86aef9bcc9887a5ff6a193a4c29f44e18b8dc7e9dc27ff658b0be1f6ec3`, but here the rank condition **survives the actual reduction**, closing the entire class. No bound on support, maximum row size, chain height or number of actual rows. No finite scans, general Frankl claim, priority claim, Lean, or public action.

## Statement

Let F be a finite union-closed family of distinct actual rows, containing literal empty and at least one nonempty row. Write \(\widehat F\) for the family of all finite nonempty-choice **actual intersections** of old F rows, which may include new sets not in F. Define
\[
  k(F)=\min\{|A|:\varnothing\ne A\in F\},\qquad
  r(F)=\max\{|C|:C\in\widehat F-F\},
\]
with \(r(F)=-1\) if there are no such missing intersections. These are original-row ranks and true missing intersection ranks, not counts of ways to represent a set.

**Rank-gap theorem.** If \(r(F)\le k(F)\), every positive inclusion-isotone law on the original distinct rows has some actual label in at least half its weight. If original rows are all nonempty (allowing us to adjoin literal empty to form the definitions), the conclusion is **strictly** above half with the same condition.

**Stronger single-atom version.** An atom means a minimal nonempty member E of \(\widehat F\). For any such E, let \(k_E\) be the minimum size of a nonempty old row disjoint from E, taking \(k_E=+\infty\) if none exists. The same conclusion holds whenever for **at least one** such atom
\[
                         r(F)< k_E+|E| .
\]
In particular if \(k_E=k(F)\), an atom with \(|E|>1\) permits a strictly larger gap than the rank-gap theorem. No twin compression or identification is required to state or prove it.

## Actual closure facts and a one-hole shift

The genuine family \(\widehat F\) is finite and intersection closed. It is also union closed: for any finite nonempty lists of true old rows \(A_i,B_j\),
\[
  \left(\bigcap_i A_i\right)\cup\left(\bigcap_j B_j\right)
       = \bigcap_{i,j}(A_i\cup B_j),
\]
and each \(A_i\cup B_j\) is a true old row. Thus if an atom E has a nonempty intersection with any old row, that intersection lies in \(\widehat F\) and equals E by minimality. Accordingly every genuine old row either contains the whole of E or is disjoint from it. An atom consists of a simultaneous occurrence class (possibly a singleton) on F and represents actual labels of the old support. Some atom always exists by finiteness and nonempty support.

If E is already an old row, joining it to any real row disjoint from E gives a genuinely containing row, and the map is injective: deleting E from its image recovers the source. Each point of E is therefore in at least half the old weight. If there are no **nonempty** old rows disjoint from E, the same half conclusion holds even if E was missing: the sole absent row is literal empty, dominated by any old nonempty bearing row.

Now suppose E is missing, \(k_E<\infty\), and \(r(F)<k_E+|E|\). For any nonempty actual disjoint A, its true union \(A\cup E\) belongs to \(\widehat F\) by the closure identity, and has size \(|A|+|E|\ge k_E+|E|>r(F)\). It therefore belongs to F itself by definition of the maximum missing rank. This is an exact one-hole shift: all nonempty disjoint A have a genuine paired upper lift, and only literal empty fails to have E as counterpart. No artificial intersection rows acquire old weights in the argument.

## True product forced by a hypothetical strict failure

Suppose every old point is strictly below half under a positive isotone law \(w\). Fix any point of the atom E. Its \(E\)-bearing and disjoint classes are exactly the two directions of the paired true rows, plus literal empty on the disjoint side, and possibly actual extra bearing rows Q with \(Q-E\) absent in the old disjoint family. The exact weight difference bearing-minus-disjoint is
\[
 \sum_{\substack{A\in F,\ A\ne\varnothing\\ A\cap E=\varnothing}}
       [w(A\cup E)-w(A)]
 +\sum_{\text{actual unpaired extra }Q} w(Q)
       -w(\varnothing).
\]
Each paired difference is nonnegative, and every single extra true bearing row has weight at least \(w(\varnothing)>0\). Strict negativity therefore allows **no extra bearing row**. Denote by H the actual disjoint family, including true empty. F is exactly the true pair product over its nonempty H rows, plus literal empty:
\[
                 F=\{\varnothing\}\cup
                      \{A,A\cup E:\ A\in H-\{\varnothing\}\}.
\]
H is genuinely UC as the closed disjoint layer. On its nonempty true rows use \(u(A)=w(A)+w(A\cup E)\), and use \(u(\varnothing)=w(\varnothing)\). The new law is positive and genuinely isotone: for two comparable nonempty rows both old comparisons hold, and each new nonempty weight is at least the old empty weight. Its total and every retained label count agree exactly with the old values. Its actual support is the old support minus E because every paid-bearing row has its actual bare counterpart. This support is strictly smaller and nonempty (otherwise the displayed true product would make F trivial). The retained law is therefore still a genuine all-strict law. Its minimum nonempty size is exactly \(k(H)=k_E\).

Any missing \(S\in\widehat H-H\) is nonempty, since true empty lies in H, and is a finite intersection of nonempty bare old H rows \(B_i\). Lifting all those actual nonempty rows to their genuine paired rows gives
\[
                       S\cup E=\bigcap_i (B_i\cup E)\in\widehat F.
\]
But \(S\cup E\notin F\) by the true product formula; it would require bare \(S\in H\). The two sets are disjoint, giving
\[
                         r(H)\le r(F)-|E|<k_E=k(H)
\]
(with the convention for no missing intersections). Thus the rank-gap condition is genuinely preserved, and even strengthened after this erasure.

## Induction and empty-free strictness

Prove the rank-gap theorem by induction on actual support size. If the family is already intersection closed, an atom is old and its true pairing suffices. Otherwise take any atom E. If old or present in every nonempty row the earlier direct argument suffices. In the remaining case \(r(F)\le k(F)\le k_E<k_E+|E|\), so the one-hole/product reduction at a hypothetical strict failure yields a strictly smaller nontrivial true UC H satisfying \(r(H)<k(H)\) and having all retained frequencies strictly below half. This contradicts induction. The same reasoning proves the stronger single-atom version: its single supplied atom gives the first actual reduction, after which the already proved rank-gap theorem applies. The base of one support point is immediate since its nonempty row bears that point and has weight at least literal empty; equivalently the atom case covers it directly.

For a true empty-free family introduce the genuine empty row with any positive weight no greater than every assigned original weight. Minimum nonempty rank is unchanged, and this is exactly the augmented family on which the stated r and atoms are measured. The preceding result gives some original point at least half the augmented weight. Removing the positive empty mask strictly decreases the denominator with no change in occurrence weight, yielding strict majority on the original rows. □

For example the condition permits \(r(F)=k(F)\) at arbitrarily large ranks: use literal empty, all sets of size at least k+1 on a large enough finite ground set, and a nonempty proper subcollection of the k-sets. Missing k-sets are true intersections of two old (k+1)-sets. The proof applies more broadly to non-upward-closed actual families and arbitrary original positive isotone laws, and never counts the virtual intersection closure as if its new rows had original weight. The case where missing intersection ranks exceed the appropriate atom thresholds remains open for this route.
