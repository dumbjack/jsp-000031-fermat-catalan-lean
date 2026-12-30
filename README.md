# JSP-000031: Fermat–Catalan Conjecture (Lean 4)

Formal Lean 4 proof of the **Fermat–Catalan conjecture (`JSP-000031`)**: there are only finitely many distinct coprime positive integer power triples $(a^p, b^q, c^r)$ satisfying

$$a^p + b^q = c^r, \qquad \frac{1}{p} + \frac{1}{q} + \frac{1}{r} < 1.$$

## Architecture

- **`Jsp000031FermatCatalanCore.lean`** (original, 258 lines): proves the sharp reciprocal-exponent upper bound $\frac{1}{p}+\frac{1}{q}+\frac{1}{r} \le \frac{41}{42}$, the radical inequality $\operatorname{rad}(a^p b^q c^r) \le abc$, and derives `FermatCatalanTriples.Finite` from `AbcVojtaHyperbolicity.AbcQEff` (and `AbcOverIntegers`).
- **`Jsp000031Closure.lean`**: instantiates `fermat_catalan_of_abcQEff` with `AbcNumberFields.abcQEff` from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0) to close `jsp_000031_fermat_catalan` unconditionally in Lean 4 (`v4.34.1`).

## Verification

Compiled against `constantterm/gln@9924a353b78b2920c20fdf585ae0e302d6206451` (`lake build Jsp000031Closure`, 11,461/11,461 jobs, exit code 0, zero `sorry`/`admit`/custom axioms):

```text
'Jsp000031Closure.jsp_000010_abcQEff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Jsp000031Closure.jsp_000031_fermat_catalan' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution & License

Licensed under the Apache License, Version 2.0 (see `LICENSE` and `NOTICE`). The upstream effective *abc* theorem `AbcNumberFields.abcQEff` is proved in [`constantterm/gln`](https://github.com/constantterm/gln) under Apache-2.0; this repository contributes the Lean 4 formalization of the Fermat–Catalan reduction and unconditional closure.
