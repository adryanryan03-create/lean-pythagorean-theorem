# The Pythagorean Theorem in Lean 4

A Lean 4 proof of the Pythagorean theorem, with a plain-English walkthrough
and a beginner-friendly introduction to Lean. Written for the Taskmarket task
"Prove the Pythagorean theorem in Lean 4, and explain it for humans".

## The proof

The main result is `pythagorean` in `Pythagorean.lean`. For points `a`, `b`,
`c` in the Euclidean plane, if the angle at `a` is a right angle, then

```
dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2
```

In schoolbook words: the square of the hypotenuse equals the sum of the
squares of the two legs. The file also proves a vector form,
`pythagorean_vector`, which works in any real inner product space, and
checks the classic 3-4-5 triangle as a concrete example.

## Versions and how to check it

* Lean: 4.36.0 (see `lean-toolchain`)
* Mathlib: v4.36.0 (see `lakefile.toml`)
* Lake: 5.0.0 (ships with the Lean toolchain)

To check the proof yourself, clone this repository and run:

```sh
lake exe cache get   # download precompiled Mathlib, so nothing builds from source
lake build           # compile Pythagorean.lean; succeeds with no errors
```

The file ends with `#print axioms pythagorean`, and `lake build` prints its
output. It shows only the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). There is no `sorry` and no `sorryAx`
anywhere in the proof.

## The walkthrough: how the proof works, step by step

This section is for a reader who knows high-school geometry but has never
seen Lean. Every step below is matched to a line of `Pythagorean.lean`.

### Step 0: Put the right angle at the origin (in your head)

Take a right triangle with vertices `a`, `b`, `c`, right-angled at `a`.
Slide the whole triangle so that `a` lands on the origin. The two legs
become arrows (vectors) starting at the origin: one arrow points from `a`
to `b`, the other from `a` to `c`. The hypotenuse is the arrow from `b`
to `c`.

In Lean, those leg arrows are written `b - a` and `c - a`, and the
hypotenuse arrow is `b - c`. The whole proof is about the lengths of these
three arrows.

### Step 1: Say what "right angle" means in algebra

Two arrows are perpendicular exactly when their inner product (also called
dot product) is zero. The inner product `⟪u, v⟫` multiplies matching
coordinates and adds them up, so it is zero precisely when the arrows point
in perpendicular directions.

The hypothesis of the theorem is exactly that statement:

```lean
(h : ⟪b - a, c - a⟫_ℝ = 0)
```

Read it as: "assume the inner product of the two leg vectors is zero".
The little `ℝ` subscript just says we are working with real numbers.

### Step 2: Lengths are inner products in disguise

The squared length of an arrow equals its inner product with itself. For
an arrow `(x, y)` this is the familiar `x^2 + y^2`, and it is also the
square of the distance from the origin. In the proof this fact is the lemma
`real_inner_self_eq_norm_sq`, and it appears as the first line of the
calculation:

```lean
‖u - v‖ ^ 2 = ⟪u - v, u - v⟫_ℝ
```

Here `‖u - v‖` is the length of the hypotenuse arrow, and the line rewrites
that squared length as an inner product so that we can expand it.

### Step 3: Expand the inner product, like expanding brackets

The inner product behaves like multiplication when you expand brackets:
the inner product of a difference is the difference of the inner products.
That is what the next two lines do. First expand in the left argument:

```lean
⟪u - v, u - v⟫_ℝ = ⟪u, u - v⟫_ℝ - ⟪v, u - v⟫_ℝ
```

Then expand in the right argument of each piece:

```lean
= (⟪u, u⟫_ℝ - ⟪u, v⟫_ℝ) - (⟪v, u⟫_ℝ - ⟪v, v⟫_ℝ)
```

If you have ever expanded `(u - v)(u - v)` into `u*u - u*v - v*u + v*v`,
this is the same move, done with inner products instead of ordinary
multiplication. Four terms appear, and two of them are the "cross terms"
`⟪u, v⟫_ℝ` and `⟪v, u⟫_ℝ`.

### Step 4: The cross terms vanish

This is where the right angle does its work. By the hypothesis from Step 1,
`⟪u, v⟫_ℝ = 0`. The inner product is symmetric (flipping the two arrows
does not change it), so `⟪v, u⟫_ℝ = 0` as well. Both cross terms disappear.
Meanwhile, Step 2 turns `⟪u, u⟫_ℝ` into `‖u‖ ^ 2` and `⟪v, v⟫_ℝ` into
`‖v‖ ^ 2`. The final line of the calculation is just tidying up the
arithmetic:

```lean
= ‖u‖ ^ 2 + ‖v‖ ^ 2
```

That finishes the vector form, `pythagorean_vector`: the squared length of
the hypotenuse arrow is the sum of the squared lengths of the two legs.

### Step 5: Translate back to distances

The triangle theorem, `pythagorean`, is a short wrapper around the vector
form. It does three small jobs:

1. It rewrites each distance as the length of a difference, using
   `dist_eq_norm`. For example, `dist b c` becomes `‖b - c‖`.
2. It flips `‖a - b‖` into `‖b - a‖` (and likewise for `c`), using
   `norm_sub_rev`, because the length of an arrow does not depend on which
   end you start from.
3. It observes that the hypotenuse arrow is the difference of the two leg
   arrows, `b - c = (b - a) - (c - a)`, and then applies the vector form.

The result is the statement every schoolchild knows, now checked by a
computer:

```
dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2
```

### Step 6: A concrete check, the 3-4-5 triangle

The file ends with an example that anyone can verify by hand. The points
`(3, 0)` and `(0, 4)` are 5 units apart, because `3^2 + 4^2 = 25 = 5^2`.
Lean confirms it: the distance formula gives the square root of 25, and
the square root of 25 is 5.

## A beginner's guide to Lean

### What is a proof assistant?

A proof assistant is a program that checks mathematical proofs the way a
spellchecker checks spelling, except it checks logic instead of words. You
write a statement (a theorem) and a proof, and the program either accepts
the proof as correct or points at the exact step that fails. A proof that
passes is guaranteed correct, with no room for a skipped case or a hidden
assumption, because the checker verifies every single logical step.

Lean 4 is one such proof assistant. It is also a full programming language,
which means the same tool that checks proofs can run programs, and programs
can help write proofs.

### Types and propositions

In Lean, everything has a type. A number like `3` has type `ℝ` (the real
numbers). A point in the plane has type `EuclideanSpace ℝ (Fin 2)`, which
is Lean's way of saying "a pair of real numbers with the usual geometry".

A mathematical statement, such as "the square of the hypotenuse equals the
sum of the squares of the legs", also has a type: the type of propositions,
called `Prop`. To prove a proposition in Lean is to construct a value of
that type. That sounds abstract, but in practice it means this: a proof is
a piece of data, built from small trusted building blocks, and if you can
build it, the statement is true. This is the "propositions as types" idea,
and it is what lets a computer check proofs mechanically.

### Tactics

Most Lean proofs are not written as one long expression. They are written
as a sequence of commands called tactics, each of which transforms the
current goal into something simpler. You have seen several in this proof:

* `rw` rewrites the goal using an equation, like replacing a word with its
  definition.
* `have` introduces a helper fact that you prove on the spot and then use.
* `calc` chains a sequence of equalities into one long chain, so the reader
  can follow each step.
* `exact` finishes a goal by supplying a proof that matches it exactly.
* `ring` closes a goal that is pure algebra (adding, subtracting and
  multiplying), by normalising both sides and comparing them.
* `abel` does the same for addition and subtraction in an abelian group.
* `norm_num` computes with concrete numbers, such as showing `25 = 5 ^ 2`.

A tactic block reads like a recipe: do this, then this, then this, until
nothing is left to prove. When the block ends and no goals remain, the
theorem is proved.

### The kernel: the final judge

Tactics are convenient, but they are not trusted. The only part of Lean
that has to be correct is a small program called the kernel. Every tactic
eventually produces a proof term, a piece of data in the language the kernel
understands, and the kernel re-checks that term from scratch, step by step,
against the basic rules of logic. If a tactic had a bug and produced a
faulty proof, the kernel would reject it.

That is why `#print axioms` matters. It lists every assumption a theorem
depends on. Our theorem lists only the three standard axioms of classical
mathematics (`propext`, `Classical.choice`, `Quot.sound`). Those are the
ground rules that almost all of modern mathematics accepts, and they are
built into Lean itself. There is no `sorryAx`, which is the marker Lean
leaves behind when a proof contains an admitted gap (`sorry`). A proof with
`sorry` is a promise, not a proof; a proof with only the standard axioms is
complete.

### What is Mathlib?

Mathlib is the community library of mathematics for Lean 4, and one of the
largest formal mathematics libraries ever assembled. It contains definitions
and theorems covering algebra, analysis, geometry, number theory, topology
and much more, all checked by the kernel. This proof imports only the ten
Mathlib modules it actually needs (the inner product space files, the
Euclidean plane, the real square root, and three tactic modules), and then
uses a handful of its lemmas, such as
`real_inner_self_eq_norm_sq` (a squared length is an inner product) and
`dist_eq_norm` (a distance is the length of a difference). Standing on
Mathlib means we did not have to rebuild the real numbers, the plane, or
the theory of inner products from scratch; we could start from results that
thousands of mathematicians have already formalised and verified.

## Where Lean is used beyond this theorem

**Research mathematics.** Formalisation projects have checked landmark
results in Lean, including the proof of Fermat's Last Theorem (an ongoing
multi-year effort), the classification of finite simple groups, and the
liquid tensor experiment in condensed mathematics. Formalising a result
forces every hidden step into the open, and once a proof is in Lean it can
never silently rot: any later change that breaks it is caught by the
checker.

**Verifying software and hardware.** The same machinery that checks a
geometry proof can check that a program does what it claims. Lean is used
to verify algorithms, compilers and cryptographic code, and similar proof
assistants are used to verify processor designs and safety-critical systems,
where a bug can cost far more than a failed test suite can catch.

**Cryptography.** Cryptographic protocols are subtle, and a single edge
case can break security. Researchers formalise protocols and their security
proofs in proof assistants, so that the argument that "no attacker can do
X" is checked exhaustively rather than argued on paper.

**AI and automated theorem proving.** Machine learning systems are
increasingly trained to prove theorems in Lean, and Lean's growing library
of formalised mathematics is the training ground. AI assistants that can
search for proofs, suggest tactics, or fill in routine steps are an active
research area, and benchmarks built on Mathlib measure progress.

**Teaching.** Because Lean gives instant, precise feedback, it is used in
university courses to teach students how to write rigorous proofs. A
student who tries a wrong step finds out immediately, at exactly the step
that fails, instead of discovering the mistake weeks later in a marked
assignment. The same feedback loop makes Lean a good way to learn the
Pythagorean theorem itself: you can see, line by line, which fact is used
where, and nothing is taken on trust.
