# Kamea

A very small Lisp that can run itself, with the proofs that it does so correctly.

<p align="center">
  <img src="melencolia.png" width="250" alt="Albrecht Dürer, Melencolia I (1514)" />
</p>
<p align="center"><sub>In loving memory of Boba</sub></p>

The question behind it is what a language needs in order to describe itself. The test is a
tower: an interpreter for the language, written in the language, running itself, running
itself, to any height. If the program at the top still gives the right answer, the design is
sound. Here that is proved in Lean 4 rather than tried.

To read about the language first, without any Lean: [`SIX-FORMS.md`](SIX-FORMS.md).

## What is here

**The six forms.** Variables, `lambda`, application, `nil`, `cons`, and `split`, which asks
whether data is empty or a pair and hands over the two parts. That is lambda calculus and
three forms for data.

- It interprets itself from its own text, to any height.
- Two programs that always do the same can be exchanged anywhere.
- An interpreter written in it uses every form, except perhaps `nil`.
- Reading itself has a price: some programs must give no answer. That is Turing's, proved here for
  this language, with one made from its own interpreter that runs for ever.
- It has two interpreters. The short one goes along with the machine below: on one that puts
  arguments off, it describes another language. The longer one says what is left unsaid, and is
  right on any machine that shares the rules, whatever that puts off, in whatever order, and
  whatever it does when a program goes wrong. If it is also right about that machine, the
  machine's language is the six forms.

**The Lisp of ten forms**, in the manner of McCarthy's of 1960: `quote`, variables, `lambda`,
application, `if`, `car`, `cdr`, `pair?`, `cons` and `eq?`. It has named atoms, and says what
went wrong when something does.

- It has its own tower, also proved to any height.
- Every interpreter for it, written in it, uses all ten forms.
- One of its interpreters settles what is usually left to the machine underneath: the order
  of evaluation, how `if` works, and what happens in the cases a definition leaves open. If
  it is right about the machine it runs on, and that machine shares the core rules, then the
  machine's language is this one.
- Every program of it translates into the six forms with the same answers and the same errors.

**Sending.** The six forms again, in a language where nothing returns: a function is a `split`
closed up, and one can only send to it. This is continuation-passing style, long known. Its
`split` also has a branch for something closed: one learns that it is a function, not how it
is written.

- It interprets itself, to any height, whatever the program does: answer, go wrong, or never end.
- The six forms translate into it with the same answers.
- There is no order of evaluation left to choose, and the interpreter looks before it sends. So
  it never comes to a case the rules leave open, whatever program it is given; where the program
  does, it says `wrong`.
- So it is right about every program, on any machine that shares the rules. If it is also
  right about that machine, the machine's language is this one, bad programs included.

**Three places.** Sending again, without variables. Whatever runs has three places, *kept*,
*left* and *right*, and what is closed says what it keeps. There is no scope.

- It has its tower, and its interpreter settles as much, with less to share: no variables, so
  none can be unbound, and the rules leave one case open, when something is sent to data.
- Every program with variables translates into it: the same answers, wrong and endless alike.

**What the six forms promise.** The languages below give the same answers, but not the same
equalities. In the six forms no program can tell which of two functions was called first, or
whether one was called once or twice. Translated, what is around them can tell: a function is
handed whatever waits for its answer, and need not give it back.

**Which languages can read themselves.** Take any language whose programs can be put together from
calls, and which has data in pairs. One of its programs can read all the others exactly when
everything in it can be had, by calling, from data and a finite list of beginnings. Both Lisps
are cases of this, and so is tree calculus.

**The interface.** A companion, not a foundation: a few assumptions about any system (things show, and
things can be put together), what cannot be opened from a given place, and what it is for a thing to
be given only through its sides. The interpreter of the ten-form Lisp is written on it. The six forms
do not rest on it: they start from lambda calculus.

The statements, each with the name of its theorem, and what is assumed or not shown, are in
[`Kamea/README.md`](Kamea/README.md).

## Layout

| | |
|---|---|
| `Kamea/Interface/` | The assumptions, a system that reads its own description, and things given through their sides |
| `Kamea/Lisp/` | The ten-form Lisp, its interpreters, and what they settle |
| `Kamea/Small/` | The six forms, and the Lisp translated into them (`FromLisp.lean`) |
| `Kamea/Features/` | What a language needs to read itself |
| `Kamea/Ask/` | Sending, its interpreter and what that settles, and the six forms translated into it |
| `Kamea/Three/` | Sending without variables, and the translation that removes them |
| `Kamea/Returns.lean` | What is lost when the six forms are translated |
| `Kamea/Trees.lean` | Tree calculus, for comparison |
| `Kamea/Closed.lean` | From where a function can be opened, and from where not |
| `Kamea/KernelRfl.lean` | A tactic used by the proofs |

## Building

```bash
lake exe cache get   # the compiled mathematics library
lake build
```

Lean 4.28.0 and Mathlib v4.28.0. There is no `sorry`, and no axiom beyond Lean's usual three.

There is no program to run yet: no reader, no prompt, no compiler.

## Before this

- The first Kamea, a Lisp in a table of sixteen elements, is at the tag
  [`pre-trim-2026-07`](https://github.com/stefanopalmieri/Kamea/tree/pre-trim-2026-07).
- [finite-magma-independence](https://github.com/stefanopalmieri/finite-magma-independence)
  is the work in between, on finite tables. The files here began in its `Interface/` folder,
  at commit `34d1de1`.

## License

MIT.
