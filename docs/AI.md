# Contributions of artificial intelligence

**The mathematics of the paper** is due to its author, M. Brescia, with the help of models of OpenAI (GPT-5.6, GPT-6
and GPT-6.2), as described in the last section of the paper; in particular, the idea of the lemma on the five
subgroups (Lemma 4.6), originally with seven subgroups, came from GPT-6.2.

**The formalization** was written by Claude (Anthropic), in December 2026, on the instructions of the author. In
detail:

* the author provided the manuscript and a description of the task: scope, rules on statements and axioms,
  verification, documentation. The rules are recorded in [CLAUDE.md](../CLAUDE.md);
* Claude Opus 5.6, in Claude Code, designed the architecture, wrote the definitions and the statements, proved the
  transfinite construction and the main theorems from the interfaces of the other modules, and wrote the scripts and
  the documentation;
* the other modules were proved by agents, also instances of Claude, each working on one module with fixed
  statements; other agents wrote the tests of the definitions;
* the statements were compared with the manuscript by further agents, which had not taken part in the work and were
  asked to find defects. Their findings and what was done about them are in [AUDIT.md](AUDIT.md).

No Lean code, statement or line of documentation was written by a human being. The author has compared the formal
statements with the paper, and found that they agree. This is the only thing which has to be checked by reading:
it concerns the definitions, about 230 lines, and the statements, which are collected in `lean/Challenge/Main.lean` and compared with the paper in [STATEMENTS.md](STATEMENTS.md). The proofs are checked by
the kernel of Lean and by five other checkers ([VERIFY.md](VERIFY.md)): for them it does not matter who wrote them.

The new arguments in [NEW_MATHEMATICS.md](NEW_MATHEMATICS.md) (the count of commuting elements which replaces the
action on the tree in Lemma 3.2, the coding of functions by pairs of elements in Proposition 2.2, the ambient group
of permutations, the uniform treatment of the two main theorems, the construction of `2^κ` automorphisms) were found
by Claude during the formalization. No search of the literature was made to establish whether they are known.
