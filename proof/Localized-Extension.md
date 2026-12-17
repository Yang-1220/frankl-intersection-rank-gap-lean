# Localizing the intersection-rank condition to one atom (corrected separating example)

[定理部分不变，见原 Localized-Extension.md 前两段。以下替换原分离例。]

## Corrected separating example
Fix k>=2. Let V be a 2k-element set and E={y1,y2} disjoint from V. Let
F = {empty, E} union {S, S union E : S subset V, |S|>=k}.
F is union-closed: unions of two rows are of the same form with larger S, or E joined to a row.
The finite-intersection closure is {S, S union E : S subset V} (intersecting rows with
complementary k-subsets of V gives E; no proper nonempty subset of E occurs, since every
row contains both or neither of y1,y2), so E is an atom.
Missing intersections are S and S union E with |S|<k, S nonempty in the first case;
the largest has size k+1. Since k(F)=|E|=2, for k>=2 the global condition r(F)<=k(F)
fails (k+1>2).
For the localized condition at E: missing intersections containing E have size at most
k+1, and every nonempty row disjoint from E has size at least k, so
|S| <= k+1 < k+2 <= |A|+|E|. The localized condition holds.
Hence the localized hypothesis is strictly weaker than the global one.
(Verified computationally for k=2,3,4: UC, global fails, local holds, max missing k+1.)
