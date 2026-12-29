# The Monster gem is rounder than the cube

Let $W$ be the 97,239,461,142,009,186,000 unit vectors obtained by projecting the 2A axes of the Griess algebra to the 196883-dimensional irreducible representation of the Monster, and let $E$ be the circumradius of the convex hull of $W$ divided by its inradius. For a cube of the same dimension this ratio is $\sqrt{196883}\approx 443.71$.

**Result.** $E<443<\sqrt{196883}$. The same method gives $E<418.27$.

The argument is formalised in Lean 4. The Monster is not in Mathlib, so the published facts about it that are used are hypotheses of the Lean theorem; everything after them is proved. See [Lean formalisation](#lean-formalisation).

This answers the yes/no part of a question by Jim Eadon: [MathOverflow 520004](https://mathoverflow.net/questions/520004/is-the-monster-group-rounder-than-the-cube-in-196883d), [background page](https://eadon.com/jim-eadon-conjecture/).

## AI disclosure

**The proof in this repository was found by an AI, not by a human.**

- Claude (Opus 5.6, in Claude Code) found the argument and the certificates, and wrote the Python code, the Lean formalisation and these files.
- ChatGPT (gpt-6-luna), Gemini 4 Neon and a separate Claude agent were asked to look for errors. The separate Claude agent recomputed the 443 certificate without seeing the code. All three judged the proof correct, with minor corrections to the wording, which have been made. ChatGPT, Gemini and another separate Claude agent also compared the Lean statement with the claim and judged it faithful, with minor remarks.
- Halil İbrahim Ekici brought the question to the AI, asked for the independent checks and publishes the result. He does not claim the mathematical idea as his own. He has studied the proof and will answer questions about it.
- **No human mathematician has reviewed the proof.** Please treat it accordingly. Corrections are welcome.

## Files

- [`proof.md`](proof.md): the proof.
- [`verify.py`](verify.py): checks the arithmetic of the proof with exact fractions.
- [`MonsterGem/`](MonsterGem): the Lean 4 formalisation.

## Running the check

Python 3.8 or later, no extra packages:

```
python verify.py
```

It takes about a second. Do not use the `-O` option, because the checks are assertions. The last lines should start with `E < 443: OK`, `E < 419: OK` and `E < 418.27: OK`.

The program checks the calculation only. It takes the facts about the Monster listed in Section 2 of the proof as input.

## Lean formalisation

The statement is in [`MonsterGem/Defs.lean`](MonsterGem/Defs.lean) and the final theorems are in [`MonsterGem/Main.lean`](MonsterGem/Main.lean). For `M : MonsterAxes 𝒢`:

```lean
theorem gem_rounder_than_cube : roundness M.gem < roundness (cube 196883)
theorem roundness_gem_lt_443 : roundness M.gem < 443
theorem roundness_gem_lt_418_27 : roundness M.gem < 418.27
theorem inradius_gem_gt : 1 / 443 < inradius M.gem
theorem ncard_vertices : M.vertices.ncard = 97239461142009186000
```

`roundness K` is the radius of the smallest ball containing `K` divided by the radius of the largest ball inside `K`, with any centres. `roundness (cube n) = √n` is proved as well.

**Assumed** (the fields of `GriessAlgebra` and `MonsterAxes`, each with a source): the Griess algebra is a commutative algebra of dimension 196884 with identity $\mathbf 1$ and a positive definite associating form, scaled so that axes have norm 1 and $(\mathbf 1,\mathbf 1)=48$, on which the group acts by isometric automorphisms; the axes are primitive idempotents with eigenvalues 1, 0, 1/4, 1/32 and the known multiplicities; the number of axes of each Norton–Sakuma type with their inner products; the dimensions 0, 1, 1, 2, 2 of the spaces of invariant polynomials in degrees 1 to 5.

**Proved in Lean:** everything else, that is, the table of $X,N,Q$, the Laplacian formulas, the reduction to three unknown moments, both certificates, and the passage to the radii.

**Not proved in Lean:** that the Monster and its Griess algebra satisfy these hypotheses. That is the mathematics cited in the files. The invariant dimensions and the eigenvalues are cited from a preprint of December 2026 (Höhn and Seysen); the dimensions were also recomputed from the character table of the Monster.

[`MonsterGem/Tests.lean`](MonsterGem/Tests.lean) tests the definitions: `homPoly` is Mathlib's space of homogeneous polynomials, $V$ has dimension 196883 and is irreducible, and the circumradius of the gem is exactly 1.

There is no `sorry`, and the theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. To check:

```
lake exe cache get
lake build
lake env lean MonsterGem/Audit.lean
```

## What is not claimed

- The exact value of $E$ is not known.
- About 418.2691 is where this particular family of certificates stops, according to a numerical estimate. It is not a lower bound for $E$.
- The Baby Monster and other groups were not tried.

## Earlier work

The use of moments up to degree five for this problem is due to Jim Eadon's project, itself carried out with Claude and GPT, which reports $66\le E<513.174$. What is new here is the use of two more functions of an axis, $N$ and $Q$ below, besides the cosine.
