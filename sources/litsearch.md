# Prior work

The works below are the nearest ones found. Notation is that of `target.md`.

## The case p = 2, n = 2 of the rule x_i x_(i+1)

- Jean Berstel, Maxime Crochemore, Jean-Éric Pin, *Thue-Morse sequence and p-adic topology for the
  free monoid*, Discrete Mathematics, 1989, doi:10.1016/0012-365X(89)90302-6. The full text of this
  paper was not read. Its main theorem is known to us as quoted in the next item, Théorème 6.1.
- Jean-Éric Pin, *Topologie p-adique sur les mots*, Journal de Théorie des Nombres de Bordeaux 5
  (1993), doi:10.5802/jtnb.93. Théorème 6.1 (p. 279) says: for every prime p and every length bound
  r there is a prefix of the Thue-Morse word in which every nonempty word of length at most r occurs
  as a subword a number of times divisible by p. For p = 2 the prefix of length 2^k serves, where
  F_(k-1) <= r < F_k and F_0 = F_1 = 1 are Fibonacci numbers. Section 4 has the Magnus expansion and
  the link between these subword counts and unitriangular matrices over F_p.
- Jean-Éric Pin, *Profinite methods in automata theory*, STACS 2009,
  doi:10.4230/LIPIcs.STACS.2009.1856. Theorem 6.8 has the convergence without the bound.
  The text after it gives explicit lengths, for p = 2 powers of 2 read off from the Fibonacci numbers,
  so it implies extinction for p = 2, n = 2 and W = y_0 y_1.

For p = 2, n = 2 and W = y_0 y_1 the iterates of the rule are Thue-Morse prefixes and D_3(t+1) = F_t.
So the quoted Théorème 6.1 implies the upper bound T_W(r,2) <= tau_2(r,2) of Part 2 for this one
rule on two sites, also for finite 2-groups. This upper bound is therefore credited to Berstel,
Crochemore and Pin. Whether their 1989 paper also shows that the bound is sharp is not known to us.

## Abelian and additive special cases

- *Reduction of behavior of additive cellular automata on groups* (Bulitko, 2010, arXiv:1004.4361).
  For sites Z/p^k Z with k >= 1, Corollary 2 gives extinction in at most n = p^k steps
  when the coefficients sum to zero in F_p. For word rules this is the bound T_W(1,n) <= n
  when p divides s(W). The Lean proof is independent.
- *Extinction dynamics in cellular automata: extensions of additive systems and nonlinear
  constructions* (Endo, 2026, doi:10.14495/jsiaml.18.29). Section 2.1 shows that summing p
  consecutive entries modulo p on a ring of p^i sites gives extinction in at most p^i steps.
  For i >= 1 this proves one rule of the r = 1 case of part2_universal_bound. The Lean proof
  is independent. The paper also gives nonlinear examples by conjugating additive automata
  with a reversible automaton.
- *Existence of Cycles in Ducci's Four-Number Games with Modular Multiplication* (Fellman and Klyve,
  2023, https://math.colgate.edu/~integers/x86/x86.pdf). The abelian case of the rule x_i x_(i+1) for
  p = 2, n = 4 and r = 1.

## Related subjects

- *Predicting Non-linear Cellular Automata Quickly by Decomposing Them into Linear Ones* (Moore, 1997,
  arXiv:patt-sol/9701008). The arXiv record lists Cristopher Moore alone. The title page of v1
  credits Cristopher Moore and Timofey Pnin. The paper studies the circuit complexity of predicting
  word automata over finite solvable and nilpotent groups on infinite lattices. It gives no
  extinction times.
- *Multiplicative Cellular Automata on Nilpotent Groups: Structure, Entropy, and Asymptotics*
  (Pivato, 2001, arXiv:math/0108084). Entropy and convergence to Haar measure for automata given by
  words over finite nilpotent groups on Z^D. No finite rings and no extinction times.

No work was found that treats extinction times of word automata over the nonabelian groups
U_(r+1)(F_p) for general words or general n = p^k, the recurrence D_m for m > 3, the criterion by
full words, or the gap in the rate.
