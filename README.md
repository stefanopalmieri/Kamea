# Kamea

When does an interpreter, written in its own language, say which language that is?

<p align="center">
  <img src="melencolia.png" width="250" alt="Albrecht Dürer, Melencolia I (1514)" />
</p>
<p align="center"><sub>In loving memory of Boba</sub></p>

Suppose you have an interpreter for a small Lisp, written in that same Lisp, and a machine that can run
its text. You test it: every program gives the same on the machine as when the interpreter reads
it. Do you now know that the machine's language is the one the interpreter was written for?

In general no. Reynolds noted that such an interpreter "is not really a definition, since it is
trivial when the defining language is understood, and otherwise it is ambiguous". Here are two interpreters for one
language, and a proof in Lean 4 of what each does.

- **The short one passes that test on two machines with different languages.** One works out
  arguments before a call, the other puts them off. So passing says nothing of which you have.
- **The long one passes it only on machines whose language is the right one.** It holds for every machine
  that shares the basic rules, whatever that puts off, in whatever order it works, and whatever it
  does when a program goes wrong.

## The language

Six forms: lambda calculus, and three forms for data.

| Form | Written | What it does |
|---|---|---|
| variable | `x` | what `x` stands for |
| function | `(lambda (x) body)` | makes a function, which remembers the variables around it |
| call | `(f a)` | works out `f` and `a`, then runs the function on the argument |
| nothing | `nil` | the empty data |
| pair | `(cons a b)` | makes a pair |
| look | `(split d n (x y) p)` | if `d` is nil, does `n`; if it is a pair, names its parts `x` and `y` and does `p` |

A program goes wrong if it calls what is not a function, splits a function, or uses a variable nobody
bound. Then nothing comes of it, as nothing comes of a program that runs for ever. A program is
written as data by numbering the forms.

## The two interpreters

**Short**, 629 pairs of data as text. It reads a call by making a call, and so leaves to the machine when
an argument is worked out and what comes of a program that goes wrong.

**Long**, 2,426 pairs. It passes on what is to be done with an answer, instead of waiting for it. It
works out every argument before the call, sees that a thing is a function before calling it, and
goes on for ever where a program goes wrong. It needs the machine to do none of this: whatever it
hands over is already worked out.

This program tells the two machines apart: `((lambda (x) nil) loop)`, where `loop` never ends. A machine
that puts arguments off gives nil. The short interpreter, on that machine, gives nil as well. The
long one never ends there either, as the language says.

## What is proved

| Statement | Theorem | File |
|---|---|---|
| Read by the short interpreter, a closed program gives the same data | `self_interprets` | `Basic.lean` |
| The long one never needs anything put off or worked out for it, and never goes wrong | `never_silent` | `Settled.lean` |
| So it is right about every program on every machine: the same data, and an end only if there is one | `interp_anyhow` | `Settled.lean` |
| **If every closed program does the same on a machine directly and read by the long one, the machine's language is the six forms** | `long_settles` | `Lazy.lean` |
| There is such a machine | `settles_applies` | `Settled.lean` |
| The long one interprets itself, to any height | `tower_correct` | `Settled.lean` |
| On a machine that puts everything off, the short one agrees with the machine about every closed program | `short_agrees` | `Lazy.lean` |
| And on one that puts nothing off | `short_agrees_eager` | `Lazy.lean` |
| The two machines have different languages | `not_the_same` | `Lazy.lean` |
| **So the same test with the short one does not settle the language** | `short_does_not_settle` | `Lazy.lean` |

There is no `sorry`, and no axiom but two of Lean's usual three (`propext`, `Quot.sound`).

## What is assumed

A machine, here, is not anything at all. It shares with the language:

1. how the text is read as a program: which number is which form;
2. how a variable finds what it stands for: where the function was written, not where it is called;
3. what each form does when all goes well.

It may differ in what it puts off, each time as it likes, and in what it does when a program goes wrong. The
rules say nothing of the order in which the parts of a program are worked out. "Its language is the six forms" means that every
program gives the same data, and comes to an end, just when the six forms say so. That nothing
comes of a program that goes wrong is a choice made in the language, not a discovery.

So the interpreter does not define the language from nothing. It settles what the shared rules leave
open. Once `interp_anyhow` is proved, `long_settles` takes one line: the work is in the first.

## What is not ours

- An interpreter for Lisp in Lisp is McCarthy's (1960).
- That an interpreter takes its order of evaluation from the language below, and how to prevent it by
  passing on what waits for the answer, is Reynolds's (*Definitional Interpreters for Higher-Order
  Programming Languages*, 1972). The words quoted above are from *Definitional Interpreters
  Revisited* (1998).
- That programs so written come to the same whether arguments are put off or not is
  Plotkin's (*Call-by-name, call-by-value and the λ-calculus*, 1975).

What we have not found elsewhere, after looking but not exhaustively, is the statement `long_settles`, that an
interpreter in its own language, agreeing with the machine it runs on about every program, can settle
which language the machine has; and its contrast with `short_does_not_settle`, proved for one language and
checked by machine. If you know of either, please open an issue.

## Building

```bash
lake build
```

Lean 4.28.0 and nothing else. It takes a few seconds. There is no program to run: the language exists as
definitions and proofs.

## Before this

- Commit `435208c`, on the branch `everything`, has much more: a Lisp of ten forms after
  McCarthy's, translations, tree calculus, what a language needs to read itself, and an account of
  things given through their sides.
- The first Kamea, a Lisp in a table of sixteen elements, is at the tag
  [`pre-trim-2026-07`](https://github.com/stefanopalmieri/Kamea/tree/pre-trim-2026-07).
- [finite-magma-independence](https://github.com/stefanopalmieri/finite-magma-independence)
  is the work in between, on finite tables.

## License

MIT.
