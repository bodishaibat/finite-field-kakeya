# A uniform Kakeya maximal inequality for planes over finite fields

Bodi Shaibat · [Paper and original Lean sources](https://doi.org/10.5281/zenodo.25712158) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

Fix a function on a finite vector space. For every direction of a plane, slide the plane to maximise the sum of the absolute values on it. How large can those maxima be on average?

## Results

Let $V$ have dimension $n$ over the field of order $q$. Write $M_k f(U)$ for the largest sum over the translates of a $k$-dimensional subspace $U$. Use counting measure on points and uniform probability on directions. For $1 \le k < n$ the endpoint is

$$
\left(\mathbb E_U M_k f(U)^n\right)^{1/n}
\le 5e \left(\sum_{v\in V} |f(v)|^{n/k}\right)^{k/n}.
$$

The same norm bound holds for $1 \le p \le n/k$ and $0<s<\infty$ with $s(p-1) \le (n-k)p$. At $p=1$ the supremum over directions is at most the sum over all points. The paper handles $k=n$ separately by the identity for the whole space.

For lines in dimension $d+1$, restrict to directions $(1,y)$ with $y$ in a $d$-dimensional coordinate space. The least multiplier on the $(d+1)$st moment is $(2-1/q)^d$. Taking the corresponding root gives the norm multiplier. Sharpness concerns this chart only. The uniform bound $5e$ carries no claim of optimality.

## Inspect the comparison

| Paper | Declaration in `FiniteKakeya` | Proof source |
| --- | --- | --- |
| Equation (2) | `planeEndpoint` | [Expanded endpoint](KakeyaProof/Statement.lean) |
| Theorem 1, finite exponents | `planeRange` | [Full range](KakeyaProof/Range.lean) |
| Theorem 1, supremum | `planeSup` | [Pointwise bound](KakeyaProof/Range.lean) |
| Theorem 2 | `lineMoment` | [Sharpness](KakeyaProof/Equality.lean) · [Upper bound](KakeyaProof/SharpLine.lean) |

[Challenge.lean](Challenge.lean) imports only Mathlib. Its four deliberate `sorry` markers specify the questions for Comparator. [Solution.lean](Solution.lean) proves identically named statements from the development without importing the challenge. The [configuration](comparator.json) allows only the standard three Lean axioms.

The plane statements multiply through by the number of directions. The line statement quantifies over every function choosing one intercept per slope. Because each set of intercepts is finite and nonempty, one choice attains all the maxima simultaneously. The line estimate is expressed for nonnegative weights. Taking the pointwise absolute value gives the formulation used in the paper.

## Run the checks

Use Linux x86-64 with Lean 4.37.1, Git, Python 3.10 or later, Bash, Bubblewrap, zstd and enabled unprivileged user namespaces. The [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. From the repository root run

```sh
python3 -B verify.py
```

The script obtains the Mathlib cache, builds the two modules separately, and runs Lake Comparator with the independent kernels from the specified toolchain. Check the exit status and the list of theorem names in the output. Warnings for the four holes in the challenge are expected. The proof does not depend on a Euclidean Kakeya result.

## Source and credit

This port adapts the [version 1.0 deposit](https://doi.org/10.5281/zenodo.25712158), originally written for Lean 4.34.1. It adds module headers, updates local imports and provides an independent statement file. The original finite-field conjecture is [Ellenberg, Oberlin and Tao, Conjecture 4.13](https://doi.org/10.1112/S0025579309000400). The dependency pins follow the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6).

Bodi Shaibat directed the research. OpenAI Codex developed the arguments, wrote the Lean formalization and drafted the paper. ChatGPT assisted with review and editing.

The Lean project in this repository is licensed under [CC BY-NC 4.0](LICENSE). The manuscript and the original deposit retain their own terms. Lean and Mathlib retain their respective licences.
