# Weighted majority in union-closed families under an intersection-rank gap

Author: Yang Chen (sole human author). AI contribution disclosure: derivation, formalization and writing were AI-assisted (OpenAI GPT-6.3 Astra); project initiation and coordination by Yang Chen.

Paper: https://www.alphaxiv.org/abs/2612.weighted-frankl-intersection-rank-gap

Theorem: for a finite union-closed family, if the largest missing finite intersection is no larger than the smallest nonempty member, some element carries at least half of any positive inclusion-monotone weight; localized to one atom of the intersection closure, and strict when the empty set is absent. No bound on size, rank or height. This does not prove the unrestricted Frankl conjecture.

Lean 4.36.0 formalization in lean/IntersectionRankGapLocalized.lean; main theorems depend only on propext, Classical.choice, Quot.sound.
