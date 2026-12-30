import AbcConjecture.NumberFields.Effective.Main
import Jsp000031FermatCatalanCore

namespace Jsp000031Closure

open AbcVojtaHyperbolicity Jsp000031FermatCatalan

/-- JSP-000010 (effective abc conjecture over ℕ) from `constantterm/gln`. -/
theorem jsp_000010_abcQEff : AbcQEff :=
  AbcNumberFields.abcQEff

/-- JSP-000031 (Fermat–Catalan conjecture):
    There are only finitely many distinct coprime positive integer power triples
    `(a^p, b^q, c^r)` with `a^p + b^q = c^r` and `1/p + 1/q + 1/r < 1`.
    Derived unconditionally as a 1-step corollary of `AbcNumberFields.abcQEff`. -/
theorem jsp_000031_fermat_catalan : FermatCatalanTriples.Finite :=
  fermat_catalan_of_abcQEff AbcNumberFields.abcQEff

#print axioms jsp_000010_abcQEff
#print axioms jsp_000031_fermat_catalan

end Jsp000031Closure
