# The six forms

A language small enough to hold in the head, which can read its own programs. This page says
what it is, what has been proved about it, what is still taken for granted, what has not been
shown, and what is not ours. Every claim marked with a name is a theorem checked by Lean; the
names are listed at the end.

## The language

There are two kinds of thing.

- **Data** is nothing (`nil`), or a pair of two things. It is known by looking: anyone given it
  can take it apart.
- **Functions** are known by use. Anyone given one can call it, and no program can see how it
  is written.

Each kind has a way to make it and a way to use it. With variables, that is six forms:

| Form | Written | What it does |
|---|---|---|
| variable | `x` | what `x` stands for |
| function | `(lambda (x) body)` | makes a function, which remembers the variables around it |
| call | `(f a)` | works out `f` and `a`, then runs the function on the argument |
| nothing | `nil` | the empty data |
| pair | `(cons a b)` | makes a pair |
| look | `(split d n (x y) p)` | if `d` is nil, does `n`; if it is a pair, names its parts `x` and `y` and does `p` |

`lambda` and the call make and use functions; `nil`, `cons` and `split` make and use data. This is
lambda calculus with three forms for data.

There are no errors. A program can go wrong in three ways: it calls something that is not a
function, it splits a function, or it uses a variable nobody bound. Then nothing comes of it, as
nothing comes of a program that runs for ever.

What is usual in Lisp and missing here can be had. `car`, `cdr` and `pair?` are uses of `split`.
Data is quoted by writing it out with `nil` and `cons`. Named atoms, `if`, `eq?` and errors that
say what went wrong are in a larger Lisp, of ten forms after McCarthy's of 1960, and every program
of that translates into this.

## It reads itself

A program can be written down as data. Nil stands for itself, a variable for how many binders out
it is, and each other form for a number and its parts.

Here is an interpreter, whole. `t` is the text of a program and `e` is the list of what its
variables stand for. `_` is a part that is not used, and `nil` as the second part of a `split`
sometimes stands where nothing sensible could come.

```lisp
(lambda (self) (lambda (t) (lambda (e)
  (split t nil (label rest)
    (split label
      (split rest                                              ; a variable: walk down the list
        (split e nil (v more) v)
        (_ _) (split e nil (v more) (((self self) rest) more)))
      (_ l1) (split l1
        (lambda (x) (((self self) rest) (cons x e)))           ; lambda
      (_ l2) (split l2
        (split rest nil (f a)                                  ; call
          ((((self self) f) e) (((self self) a) e)))
      (_ l3) (split l3
        (split rest nil (a b)                                  ; cons
          (cons (((self self) a) e) (((self self) b) e)))
      (_ l4)
        (split rest nil (d r) (split r nil (n p)               ; split
          (split (((self self) d) e)
            (((self self) n) e)
            (x y) (((self self) p) (cons y (cons x e))))))))))))))
```

Its text is 629 pairs. Called on itself once, so that it can go on calling itself, it is an
interpreter. It can read itself reading a program, and so on to any height, and at every height a
program (one with no unbound variables) gives the same data as when it is run directly. This is
the test the design has to pass, and it does.

## What it promises

**Equals can be put for equals.** If two pieces of program always come to the same, one can take
the place of the other anywhere, and nothing can tell. Likewise for two functions that give the
same on every argument.

This has a price: no program can turn a function into its text, or say whether any two functions
are the same. Text has to be given as text. Tree calculus makes the other choice: there any
program can be taken apart, and no two different programs are equal.

**A call comes back to where it was made, at most once.** So nothing in the language can tell
which of the calls in `(cons (f nil) (g nil))` is made first, or whether a function was called
twice, or once and its answer used twice. The order in which the parts of a pair are worked out
is no part of the language, because no program can see it.

This promise is kept by leaving something out. Translate the six forms into a language where a
function is handed whatever waits for its answer, and all the answers stay the same, but both
pairs of programs can be told apart. Scheme's `call/cc` hands that to programs, so by our reading
it gives the promise away.

## It can say which language it is

Suppose a stranger has our interpreter and a machine that runs its text. Do they have our language?

With the interpreter above, not surely. It leaves calls to the machine. On a machine that works
out arguments only when they are needed, it describes a language that does that too, and says it
is right.

There is a longer one, of 2,426 pairs, that says what the short one leaves unsaid. It works out
every argument before the call; it sees that a thing is a function before calling it; and where a
program goes wrong it goes on for ever, so that nothing comes of it. It relies on the machine for
none of this. So it is right about every program on any machine that shares the rules, whatever
that puts off, in whatever order it works, and whatever it does when a program goes wrong. And if
on some machine every program does the same directly as when this interpreter reads it, that
machine's language is the six forms.

## Text and values

Take programs in two ways. As **text** they are data, and everything about them can be seen. As
**values** they are what they come to, and two that no program can tell apart count as one.

- From text to value there is a program: the interpreter. This holds when the value is a function
  too: what the interpreter gives cannot be told from the function itself.
- From value to text there is none. No program gives, for every value, some text of it.
- Text is the most general way to write values down. Any other way that some program can read goes
  over into text, by a program.

This is a well-known kind of pairing, an adjunction, in John Longley's setting for comparing worlds
of programs. We have proved the parts in Lean, not yet the statement in his terms. It says
what kind of thing a language that reads its own text is. It does not say which: the ten-form Lisp
has the same pairing, proved in the same way, though it has many atoms and errors. That the text is made of `nil` and pairs is what is Lisp about it.

What does a language need, to read itself? Suppose a call gives at most one answer, programs can be put
together from calls, and there is data in pairs that programs build and take apart. Then one
program can read all the others exactly when there are **finitely many beginnings**: everything
can be had, by calling, from data and some finite list. So a handful of forms is enough, and the
interpreter need not be assumed. This is true of many languages, not of Lisp alone. It does not
say why Lisp does it so briefly.

## What it pays

Reading itself has a price: some programs give no answer.

Suppose a program `U` reads all the others: given the text of one, and an input, it gives the answer
that one gives. Now write a program that takes a text, asks `U` what that text does when given
itself, and answers something else. Give it its own text. If it answered anything, `U` would have to say
the same, and it says otherwise. So it does not answer. If instead every program in some
language answers, then that language has no such `U`, or lacks this one program made from it.

In our language "gives no answer" can mean two things, going wrong or running for ever. For our own
interpreter we can say which: this program does not go wrong. It runs for ever.

Two more things follow in the same way.

- No program can say, of every program and input, whether an answer will come.
- There is a definite rule, one answer for every piece of data, that no program follows. So
  functions as Lisp has them are not all the functions there could be. A program must be
  finished being written, and there are more rules than texts.

This is Turing's (1936), by Cantor's argument, and nothing in it is special to Lisp: it holds for
nearly every programming language. Typed languages can escape by refusing to let that one program be
written.

## What is taken for granted

The stranger must still bring:

1. How the text is read as a program: which number is which form.
2. How a variable finds what it stands for: where the function was written, not where it is called.
3. What each form does when all goes well.

Some of the design is chosen, not discovered. The main choices: an argument is worked out before the call; a program
that goes wrong gives nothing, rather than an error; and there is one empty thing, not many atoms.

## What lies under it

Two smaller-seeming languages were made to see what the six forms rest on. Neither is smaller to
write in, and neither is meant as a better Lisp.

- **Sending** (`Kamea/Ask/`): nothing returns. A function is a `split` closed up, and calling it is
  sending it its argument together with whatever waits for the answer.
- **Three places** (`Kamea/Three/`): the same with no variables, only a place for what is kept and
  two for the parts of a pair.

Every program of the six forms runs in both, with the same answers. So order of evaluation, returning
and variables can all be done without. That does not show they are not basic: nearly anything can
be translated into nearly anything, and something was lost on the way, as said above.

## Where does Lisp come from?

Our reading, which is not a theorem: from having both kinds of thing, what is known by looking and
what is known by use, together with a program that takes the first to the second, text to
behaviour. With functions alone there is nothing to show: without `nil` no program gives any data.
With nothing closed, as in tree calculus, no two different programs are ever equal. Lisp has both.

## What is not shown

- That six is the fewest there can be. An interpreter written in this language needs five of
  them, all but perhaps `nil`, but another list of forms might be shorter.
- That either interpreter is the shortest.
- That the promise about calls is all that is lost in translation.
- That a program that goes wrong or never ends does the same once translated into sending.
- That these six forms are, together, some object mathematicians already study. We looked, and
  found the pairing above but not the whole.
- Whether programs should be able to ask if a thing is a function. Here they cannot: to `split` a
  function goes wrong. Nor can they in the ten-form Lisp: `pair?` says no of functions and of
  atoms alike, and any question that would part the two ends the program with an error.
- That anyone would come to this language from nothing.

And there is nothing to run. The language exists as definitions and proofs in Lean: there is no
reader, no prompt and no compiler.

## What is not ours

Most of the ideas, and we know of no single part here that is surely new.

- An interpreter for Lisp written in Lisp is McCarthy's (1960). Lambda calculus is Church's, and
  it has had interpreters written in itself for a long time.
- That an interpreter can take its order of evaluation from the machine below, and how to prevent
  it by passing on what waits for the answer, is Reynolds's (1972). Plotkin (1975) proved that
  order then makes no difference.
- That a function is something that takes apart a pair of its argument and what waits is in Curien
  and Herbelin (2000), and Curien and Munch-Maccagnoni (2010).
- That such translations lose equalities was shown by Meyer and Riecke (1988). We have read only
  the abstract.
- Calling two things the same when no program can tell them apart is standard since Morris (1968).
- Tree calculus is Barry Jay's.
- That reading itself costs programs without answers, and that some rules have no program, is
  Turing's (1936).
- What a language needs to read itself is close to a theorem of Faber and van Oosten (2014), who have
  numbers where we have data in pairs.

What we have not found elsewhere, after looking but not exhaustively, is the whole put together:
one small language with both kinds of thing, reading its own text to any height, fixing its own
meaning on any machine that shares the rules, and all of it checked by a proof assistant.

## Where to find it in Lean

| Claim | Theorem | File |
|---|---|---|
| The short interpreter is right, to any height | `self_interprets`, `tower_correct` | `Small/Basic.lean` |
| `car`, `cdr`, `pair?` from `split` | `car_is`, `cdr_is`, `pairp_is` | `Small/Basic.lean` |
| Equals for equals | `equals_for_equals`, `functions_alike` | `Small/Needed.lean` |
| No program turns a function into its text | `no_quoting` | `Small/Needed.lean` |
| Five forms are needed; without `nil` there is no data | `five_needed`, `nothing_to_show` | `Small/Needed.lean` |
| No program says whether any two functions are the same | `Small.no_comparing` | `Closed.lean` |
| In tree calculus no two different programs are equal | `only_itself` | `Trees.lean` |
| Calls cannot be counted or put in order | `order`, `once`, `cannot_tell` | `Returns.lean` |
| Translated, they can | `order_shows`, `once_shows` | `Returns.lean` |
| The short interpreter goes along with a lazy machine | `old_goes_along` | `Small/Settled.lean` |
| The long one is right on every machine, and settles the language | `interp_anyhow`, `settles`, `settles_applies` | `Small/Settled.lean` |
| The long one reads itself, to any height | `Settled.tower_correct` | `Small/Settled.lean` |
| The short interpreter is right about functions too | `interp_alike`, `tower_alike` | `Small/Values.lean` |
| A reader's own contrary program gives no answer | `price`, `all_answer` | `Small/Price.lean` |
| For our interpreter it runs for ever, and does not go wrong | `reader_reads`, `turned_endless` | `Small/Price.lean` |
| No program says whether an answer will come; a rule no program follows | `no_deciding`, `missing` | `Small/Price.lean` |
| Text to value, and not back; text is the most general way | `read_text`, `no_writing`, `most_general` | `Small/Values.lean` |
| The ten-form Lisp has the same pairing | the same names | `Lisp/Values.lean` |
| A language reads itself exactly when it has finitely many beginnings | `self_reading` | `Features/Basic.lean` |
| Both Lisps have what that takes | `small_has`, `lisp_has` | `Features/SmallForms.lean`, `Features/Lisp.lean` |
| No program of it answers whether a thing is a function | `no_function_test` | `Lisp/Values.lean` |
| The ten-form Lisp translates into the six | `same_answer`, `same_end` | `Small/FromLisp.lean` |
| The six translate into sending, and into three places | `same_answer`, `tower_down` | `Ask/FromSmall.lean`, `Three/FromAsk.lean` |

All files are under `Kamea/`. Nothing is left unproved in them, and they use no axioms beyond Lean's
usual three. [`Kamea/README.md`](Kamea/README.md) has the full list, with the older work it grew from.
