# Finite digit-sum patterns in Pascal rows and record growth for A249609

For every finite word of bits, and every arithmetic progression of row indices with positive modulus, infinitely many rows of Pascal's triangle have the prescribed binary digit-sum parities in columns 1 through the length of the word.

Let $M_{q,r}(X)$ be the largest value of A249609 among rows $n\le X$ with $n\equiv r\pmod q$. For every $q\ge1$, the project proves

$$
\liminf_{X\to\infty}\frac{M_{q,r}(X)}{\log\log X}\ \ge\ \frac{1}{4\log(1+\sqrt2)}.
$$

More precisely, every word of length $K\ge1$ already occurs at some row in the chosen progression satisfying $\log(n+2)\le100(q+3)\log 2\,(K+1)^6(1+\sqrt2)^{4K}$. All logarithms are natural. [Unconditional record theorem](CompactRecords.lean) · [Finite row bound](CompactRows.lean)

Choosing odd binary weight through column (k-1) and even weight in column (k) shows that every positive integer occurs as the value of A249609 infinitely often in every progression. It follows that the sequence of record positions A249650 is infinite. The conjecture in A249609 that there are exactly five zero terms remains open in this work. [A249609](https://oeis.org/A249609) · [A249650](https://oeis.org/A249650)

## Proof

The construction starts from a row in the chosen progression. For each target degree it expands the binomial columns as polynomials around that row. A finite pigeonhole argument supplies a scale for which all unwanted terms have even binary weight. Two shifted terms then share one binary position, only in the target degree. Their common set bit produces precisely one carry. This flips the target parity and preserves the lower degrees. Treating the target columns in increasing order realizes the entire word.

For the size bound, introduce two variables per column and choose whether their binary block positions have ratio $j$ or $j+1$. In degrees below $j$ the choice preserves the grouped coefficient weights. In degree $j$ it changes exactly one carry. Once the switches specify the requested word, every equality between distinct grouped positions excludes one linear equation in the $K$ labels. The difference of two monomial exponents has integer coordinates and total absolute value at most $2K$. Counting these differences gives positive labels at most $(1+\sqrt2)^{4K}$. The other factors in the binary length of the row cost a polynomial in $K$. [Simultaneous switch](CompactSwitch.lean) · [Counting](CompactCounting.lean) · [Label construction](CompactLabels.lean)

The four compared theorems and the definitions of column parity, first witness and record are in `Challenge.lean`. The proofs are in `Solution.lean`. Run `lake build` and `lake env leanchecker -v Solution`. The registry configuration is in `comparator.json`.

## Sources and development

Coons and Tachiya constructed pairs with a controlled discrepancy at one power and agreement at lower powers. Spiegelhofer and Stoll realized digit-sum tuples on arithmetic subsequences with a variable starting point and step. The result here prescribes parities of binomial coefficients with the row index in a given progression. Codex developed the proofs and formalization at the maintainer's direction. The project has undergone kernel verification and agent review. [Coons and Tachiya](https://arxiv.org/abs/2312.06981) · [Spiegelhofer and Stoll](https://arxiv.org/abs/1909.08849)

The definitions of a first witness follow the Formal Conjectures presentation of the OEIS entry. The human maintainer is Dhruvik Patel. The Lean sources are available under the Apache License 2.0. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/2055e5adadae0b2e392365938faa82ef6f1464f0/FormalConjectures/OEIS/249609.lean)

Moshe studied polynomial extractions of the Thue–Morse sequence. Shen's Lemma 5 preserves a finite tuple of polynomial digit-sum parities. His Lemma 6 flips one target in an equal-degree family with common leading coefficient and strictly ordered next coefficients. His proof also gives the qualitative Pascal result after an additional observation. At target degree d, cases a and b separate every nonzero block of a polynomial of smaller degree. A carry in case c requires a term of degree d. Lemma 2 then cancels the lower-degree blocks in pairs. The formal proof in this repository uses a different construction. [Moshe](https://doi.org/10.1016/j.tcs.2007.10.015) · [Shen](https://doi.org/10.5802/crmath.321)

