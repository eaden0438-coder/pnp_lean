# Shortcut survey on 3-SAT 

Wording: a shortcut keeps working, and what it saves stays saved. Only, in 3-SAT, as n grows without
bound, its *remaining* computation exceeds the finite polynomial observation window n^k + k. On any bounded
n-range the remaining computation fits some window (Lean `boundedRange_fits`, `observationWindow`).

Scope: every result below is about one METHOD FAMILY (a proof system or an algorithm template). None of them
covers arbitrary machines. A statement about all machines would be P ≠ NP (or ETH, which is stronger) and is open.

Citation check: every reference in §4 was looked up through the Crossref API and web search
(publisher, IEEE CSDL, episciences and arXiv pages). [V] = authors, title, venue, year (and volume/pages where
listed) confirmed. Two corrections were made against the previous version (see §4, last part).

## 1. Families of shortcuts

| Family | (a) structure it uses | (b) remaining work on 3-SAT (theorem) | (c) why 2-SAT / Horn / XOR stay inside the window |
|---|---|---|---|
| Unit propagation, DPLL, CDCL = resolution | derived clauses; a clause with all literals but one false forces the last literal | exponential size: pigeonhole [Haken 1985], Tseitin formulas on expanders [Urquhart 1987], random 3-CNF with cn clauses w.h.p. [Chvátal–Szemerédi 1988]; width ⇒ size [Ben-Sasson–Wigderson 2001]. CDCL polynomially simulates resolution [Pipatsrisawat–Darwiche 2011], so these bounds apply to CDCL runs | 2-SAT: resolvents of 2-clauses are 2-clauses, at most O(n²) of them, i.e. the implication graph (Lean `width2_forces`). Horn: unit propagation computes the minimal model. XOR: handled by Gaussian elimination (next row) |
| Gaussian elimination / few subpowers | affine (minority) or edge polymorphism: the solution set is described by at most polynomially many generators [Idziak et al. 2010] | needs an edge polymorphism; 3-SAT has only projections (Lean `pol_threeSAT_proj`), so the template does not apply to 3-SAT | XOR systems are closed under minority (Lean `xor_min`, `xorSystem_closed_min`); Tseitin formulas are easy for Gauss although hard for resolution |
| Local consistency / bounded width / Datalog | (k,l)-consistency [Feder–Vardi 1998]; it decides CSP(Γ) exactly for languages of bounded width [Barto–Kozik 2014] | k-consistency on CNF corresponds to resolution width [Atserias–Dalmau 2008]; random 3-CNF needs width Ω(n) [Ben-Sasson–Wigderson 2001], so no fixed k decides 3-SAT | 2-SAT and Horn have bounded width (majority, AND); XOR does not, but it has few subpowers |
| Cutting planes | linear inequalities with integer rounding | exponential lower bounds through interpolation / monotone circuits (clique–colouring formulas) [Pudlák 1997]; random k-CNF with k ≈ log n [Hrubeš–Pudlák 2017; Fleming–Pankratov–Pitassi–Robere 2017/2022]. NOTE: for random 3-CNF (constant k = 3) a cutting-planes lower bound is open (stated as open in Hrubeš–Pudlák) | 2-SAT and Horn: cutting planes simulate their polynomial resolution refutations |
| Polynomial calculus / Gröbner bases | reasoning in a polynomial ideal | linear degree for random CNF: char ≠ 2 [Ben-Sasson–Impagliazzo 1999/2010], general fields, non-binomial case [Alekhnovich–Razborov 2001]; degree d ⇒ size exp(Ω(d²/n)) [Impagliazzo–Pudlák–Sgall, not re-checked here] | XOR over GF(2): degree-1 (linear algebra) refutations; 2-SAT and Horn via resolution simulation |
| Sherali–Adams / Sum-of-Squares (Lasserre) / SDP | LP/SDP hierarchies | Positivstellensatz degree Ω(n) for parity / Tseitin [Grigoriev 2001]; linear-level Lasserre lower bounds for random 3-XOR and k-SAT [Schoenebeck 2008] | 2-SAT and Horn are captured at constant level |
| Algebraic CSP algorithms (general) | a polymorphism beyond projections (WNU / Siggers / Taylor) | CSP(Γ) is in P if Γ has a Siggers / WNU polymorphism, and NP-complete otherwise [Bulatov 2017; Zhuk 2017/2020; Siggers 2010]. 3-SAT has only projections (Lean `no_Siggers_threeSAT`, `no_WNU_threeSAT`), so it is on the NP-complete side | 2-SAT majority, Horn AND, XOR minority (Lean `maj_WNU`, `and_WNU`, `min_WNU`) |
| Exponential-base algorithms | random walk; random-order forcing plus guessing | they only lower the base: (4/3)^n [Schöning 1999]; PPSZ [Paturi–Pudlák–Saks–Zane 2005]; 3-SAT O(1.308^n) in general [Hertli 2011/2014]; Unique-3-SAT 1.307^n [Hansen–Kaplan–Zamir–Zwick 2019]; Unique-3-SAT O(1.306973^n) [Scheder 2021/2024]; unique ⇒ general lifting [Scheder–Steinberger 2024]; general 3-SAT O*(1.307031578^n), stated by its authors as the best known [Jiang–Cai 2026, arXiv preprint, not peer-reviewed] | not needed: these environments already fit the window with polynomial algorithms |

Barriers: relativization [Baker–Gill–Solovay 1975], natural proofs [Razborov–Rudich 1994/1997], algebrization
[Aaronson–Wigderson 2008/2009]. Any argument that covers all machines has to get past these.

[Schaefer 1978]: a Boolean CSP(Γ) is in P if Γ is 0-valid, 1-valid, Horn, dual Horn, bijunctive (2-SAT) or affine,
and NP-complete otherwise. That gives NP-completeness, not "not in P".

## 2. Why 3-SAT looks "proportional" 

1. In the tractable cases the closure operation describes the solution set, so the remaining work has no ratio to
   2^n:
   - 2-SAT: majority; the implication graph decides it in linear time.
   - Horn: AND; unit propagation gives the minimal model.
   - XOR: minority; the solution set is an affine subspace with a basis of at most n vectors.
2. 3-SAT has no closure: its polymorphisms are exactly the projections (`pol_threeSAT_proj`). Combining solutions
   coordinatewise returns one of the inputs (`threeSAT_combination_is_input`). Every ternary relation is
   pp-definable from 3-clauses (`every_ternary_pp_threeSAT`). By splitting long clauses with auxiliary variables,
   every subset of Bool^m is the projection of a 3-SAT solution set. This is formalised only up to arity 3.
3. Known 3-SAT algorithms keep working, but they only lower the base (§1, last row). The remaining work c^n with
   c > 1 exceeds every n^k + k beyond some N_k (`fixedRatio_exceeds`). On [0, N] it fits some k
   (`boundedRange_fits`).
4. ETH [Impagliazzo–Paturi 2001]: 3-SAT needs 2^{δn} time for some δ > 0. It is a conjecture, stronger than
   P ≠ NP, and unproved.

## 3. One step vs two steps and Part C scope

- Tractable environments: the structure supplies a fixed bounded-arity combining operation (Lean
  `not_onlyProjections_twoSAT / horn / dualHorn / xor`). The shortcut's own process is given by that structure,
  so fitting n into n^k + k and fitting the process are one act.
- 3-SAT: `OnlyProjections threeSATLang` (`onlyProjections_threeSAT`). The structure supplies no rule for the
  shortcut's process. By 1.2 that process is computation that is not skipped, and by 1.3 it counts within
  n^k + k, so fitting it is a second task. It must be done; this does not say it cannot be done
  (`SecondCompressionTaskP`, gate on ⇔ `SecondCompressionTask`, `gateP_threeSAT_iff`).
- Not reached: an arbitrary machine. "Every machine for 3-SAT keeps remaining work outside n^k + k" is P ≠ NP
  (the c^n form is ETH).

## 4. References (all [V] unless stated otherwise)

- [V] W. Haken, The intractability of resolution, Theoret. Comput. Sci. 39 (1985) 297–308.
- [V] A. Urquhart, Hard examples for resolution, J. ACM 34(1) (1987) 209–219.
- [V] V. Chvátal, E. Szemerédi, Many hard examples for resolution, J. ACM 35(4) (1988) 759–768.
- [V] E. Ben-Sasson, A. Wigderson, Short proofs are narrow—resolution made simple, J. ACM 48(2) (2001) 149–169 (STOC 1999).
- [V] K. Pipatsrisawat, A. Darwiche, On the power of clause-learning SAT solvers as resolution engines, Artif. Intell. 175 (2011) 512–525.
- [V] P. Pudlák, Lower bounds for resolution and cutting plane proofs and monotone computations, J. Symbolic Logic 62(3) (1997) 981–998.
- [V] P. Hrubeš, P. Pudlák, Random formulas, monotone circuits, and interpolation, FOCS 2017, 121–131.
- [V] N. Fleming, D. Pankratov, T. Pitassi, R. Robere, Random Θ(log n)-CNFs are hard for cutting planes, FOCS 2017, 109–120; J. ACM 69 (2022).
- [V] E. Ben-Sasson, R. Impagliazzo, Random CNF's are hard for the polynomial calculus, FOCS 1999, 415–421; Comput. Complexity 19 (2010) 501–519.
- [V] M. Alekhnovich, A. Razborov, Lower bounds for polynomial calculus: non-binomial case, FOCS 2001, 190–199.
- [V] D. Grigoriev, Linear lower bound on degrees of Positivstellensatz calculus proofs for the parity, Theoret. Comput. Sci. 259 (2001) 613–622.
- [V] G. Schoenebeck, Linear level Lasserre lower bounds for certain k-CSPs, FOCS 2008, 593–602.
- [V] T. Feder, M. Y. Vardi, The computational structure of monotone monadic SNP and constraint satisfaction: a study through Datalog and group theory, SIAM J. Comput. 28(1) (1998) 57–104.
- [V] A. Atserias, V. Dalmau, A combinatorial characterization of resolution width, J. Comput. Syst. Sci. 74(3) (2008) 323–334 (CCC 2003).
- [V] L. Barto, M. Kozik, Constraint satisfaction problems solvable by local consistency methods, J. ACM 61(1) (2014) art. 3, 1–19.
- [V] P. Idziak, P. Marković, R. McKenzie, M. Valeriote, R. Willard, Tractability and learnability arising from algebras with few subpowers, SIAM J. Comput. 39(7) (2010) 3023–3037 (LICS 2007).
- [V] A. Bulatov, A dichotomy theorem for nonuniform CSPs, FOCS 2017, 319–330.
- [V] D. Zhuk, A proof of CSP dichotomy conjecture, FOCS 2017, 331–342; J. ACM 67(5) (2020) 1–78.
- [V] M. H. Siggers, A strong Mal'cev condition for locally finite varieties omitting the unary type, Algebra Universalis 64 (2010) 15–20.
- [V] T. J. Schaefer, The complexity of satisfiability problems, STOC 1978, 216–226.
- [V] U. Schöning, A probabilistic algorithm for k-SAT and constraint satisfaction problems, FOCS 1999, 410–414.
- [V] R. Paturi, P. Pudlák, M. Saks, F. Zane, An improved exponential-time algorithm for k-SAT, J. ACM 52(3) (2005) 337–364 (FOCS 1998).
- [V] T. Hertli, 3-SAT faster and simpler—Unique-SAT bounds for PPSZ hold in general, FOCS 2011, 277–284; SIAM J. Comput. 43(2) (2014) 718–729 (bound O(1.308^n)).
- [V] T. D. Hansen, H. Kaplan, O. Zamir, U. Zwick, Faster k-SAT algorithms using biased-PPSZ, STOC 2019, 578–589 (Unique-3-SAT 1.308^n → 1.307^n).
- [V] D. Scheder, PPSZ is better than you think, FOCS 2021 (published 2022), 205–216; TheoretiCS 3 (2024) art. 5 (Unique-3-SAT O(1.306973^n)).
- [V] D. Scheder, J. Steinberger, PPSZ for general k-SAT and CSP—making Hertli's analysis simpler and 3-SAT faster, Comput. Complexity 33 (2024) art. 13.
- [V, preprint] T. Jiang, S. Cai, A better analysis for PPSZ for 3-SAT, arXiv:2607.10697 (v1 2026-07-12, v2 2026-10-27): general 3-SAT O*(1.307031578^n), Unique-3-SAT O*(1.306969598^n). Not peer-reviewed.
- [V] R. Impagliazzo, R. Paturi, On the complexity of k-SAT, J. Comput. Syst. Sci. 62(2) (2001) 367–375.
- [V] T. Baker, J. Gill, R. Solovay, Relativizations of the P =? NP question, SIAM J. Comput. 4(4) (1975) 431–442.
- [V] A. A. Razborov, S. Rudich, Natural proofs, J. Comput. Syst. Sci. 55(1) (1997) 24–35 (STOC 1994).
- [V] S. Aaronson, A. Wigderson, Algebrization: a new barrier in complexity theory, STOC 2008, 731–740; ACM Trans. Comput. Theory 1(1) (2009) art. 2, 1–54.
- [not re-checked] R. Impagliazzo, P. Pudlák, J. Sgall, lower bounds for the polynomial calculus and the Gröbner basis algorithm (degree ⇒ size); cited only for the size–degree relation.

Corrections compared with the previous version:
- Scheder's title is "PPSZ is better than you think" (not "... expect").
- Cutting planes: the result of Fleming et al. is for random Θ(log n)-CNFs, not random 3-CNF; for constant k = 3
  the lower bound is open.
- The previous version had dropped the Jiang–Cai preprint; it exists and is restored, marked as a preprint.
