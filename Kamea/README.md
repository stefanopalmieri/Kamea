# The interface

This describes what any system has of its world, and nothing past that. "Any system"
includes a rock, a piston and a thermostat. The starting point is chosen, not proved:
we say where we stop, stay consistent, and see how far it goes.

## Assumed

1. **Showing.** A quale at a place, neither ever without the other. Each place has its own
   quales. Within a place, two quales are the same or different, and that is all that can
   be said of them there: a quale cannot be opened from its place.
2. **Uniting.** Showings are put into places of something new, which can itself be put
   into places. How they are united depends on the system as well as on what shows.

Only for systems that describe themselves:

3. **Again.** The system can use its own rule on a result.

**What this is for.** It is a companion to the Lisp, not its foundation. The ten-form Lisp below has its
interpreter written as a rule of the self-describing system. The six forms start from lambda
calculus: the language and its interpreters take nothing from this. Only the words "alike from
here" are borrowed, to say that their functions are closed.

## Words

- **Comparator**: brings what shows at several places to one place. "The same green" at two
  places means the same quale at that one.
- **Role**: a place inside something built.
- **Description**: something built that a system can act on as a rule.
- **Narrative**: wavelengths, neurons, where a system's bounds are, what something stands for. It does
  not mean wrong. It means built, by some system, on top of what shows. An account in these terms can
  show that the framework fits; it cannot prove the starting point, because it uses it.

Left out on purpose: time, a final "me", what lies behind the quales, and what is noticed first.

## What is proved of the assumptions

In `Interface/Base.lean`:

| Statement | Name |
|---|---|
| Nothing given relates the quales of two places | `nothing_across` |
| Finitely many quales, two or more, cannot do the work of uniting | `uniting_needed` |
| One rule can take the same dots two ways, according to what else is held | `held_matters` |
| One system reads every description, its own included | `reads`, `reads_itself` |
| Any system that reads every description uses its own rule again | `again_needed` |

`Interface/Forced.lean` has which abilities such a reader must have: of the seven, all but `keep`
(`forced_iff`).

## What cannot be opened from here

A *view* is what can be done from some place, and what comes of it. Two things are alike from
there when nothing that can be done there tells them apart, and a view hides whatever two such
things may still differ in. The definition is the usual one of observing, not a new idea; what
is ours is what it says of the systems here. `Interface/Here.lean` has the general part and
`Closed.lean` the languages.

| Statement | Name |
|---|---|
| What is hidden is exactly what cannot be had from what shows | `hidden_iff` |
| Built things show from a place as the quales of one place, nothing further hidden behind them | `face_gives`, `face_open`, `face_least` |
| An average hides its samples from whatever has only the average; the sensor hides nothing | `heater_closed`, `sensor_open` |
| The self-describing system hides nothing from its own rules | `system_open` |
| From inside the Lisp, and the six forms, how a function is written is hidden | `lisp_closed`, `forms_closed` |
| The same two functions are told apart one level down | `open_below` |
| In tree calculus nothing is hidden from a program, though it would be from a mere caller | `trees_open`, `trees_called` |
| No program of the Lisp, or of the six forms, can ask whether two functions are the same from there | `no_comparing` |
| Averages can be compared, and so can data | `heater_compares`, `data_compared` |

So closed is not a kind of thing but a matter of where one stands. The base allows such places
and does not call for them: its own system is open, as tree calculus is. That functions are
closed in the Lisp is a choice, made by leaving out a form that opens them. And a function is
not had quite as a quale is: quales at one place are the same or different, and that can be
asked of averages and of data, but never by a program of its functions.

## A thing given through its sides

Husserl says that a thing in space is only ever given from a side, that "a margin of determinable
indeterminacy always remains over, however far we go", and that its complete givenness is all the same
prescribed, as an Idea (*Ideas I*, §44 and §143, in Boyce Gibson's translation). `Interface/Sides.lean`
takes a kind of thing, places to look from, and the look a thing has from each. Things with all the same
looks are not told apart. A thing is *settled* if finitely many looks tell it from all the others.

Such a kind has a space, in the sense of topology: a thing is near another if it has the same looks from
many places. Three things that may hold of a kind are then well known ones:

| Of the things | Of their space | |
|---|---|---|
| A **margin** always remains: no thing is settled | no point is isolated | `margin_iff` |
| It is **full**: a system of looks is some thing's, if every finite part of it is | it is closed | `full_iff` |
| They can be **told**: listed, as they can if each has a finite description | it is countable | `told_iff` |

| Statement | Name |
|---|---|
| Not all three hold, if the places can be listed or each has finitely many looks (Baire) | `not_all_three`, `not_all_three_finite` |
| Otherwise all three can | `all_three` |
| Margin and told, where the places can be listed: the space is that of the rational numbers (Sierpiński) | `margin_told` |
| Margin and full, with finitely many looks at a place as well: that of endless rows of yes and no (Brouwer) | `margin_full` |
| Full and told: the settled things are dense, so that any other is a limit of them | `settled_dense` |
| Each pair occurs | `functions_margin`, `functions_told`; `streams_margin`, `streams_full`; `counts_full`, `counts_told` |
| If it is full, with finitely many looks at a place and endless variety, some thing is never settled | `one_unsettled` |
| It may be the only one, so that a margin always remains is a further assumption | `counts_settled`, `counts_unsettled` |
| A way of guessing that ends up right about every thing exists exactly when they can be told (looks and places that can be listed) | `guess_iff` |
| Functions of the six forms, called on data, make up the space of rational numbers | `functions_rationals` |
| So some system of answers that hangs together is no function's | `functions_not_full` |
| One question settles a datum | `data_settled` |
| Of flat things and their shadows: two settle a point, no finite number a disc | `point_settled`, `disc_unsettled` |
| A disc and an empty ring have the same shadow from everywhere | `hollow` |

That the functions make up the rational numbers does not single out Lisp: so do those of any language
with a margin and a text for each. And the look at a call is here all that comes of it, that nothing does
included, which a caller could never see; if only answers showed, the space would be another.

That Husserl's things are full is our reading of §§143-144. If they are, and a margin remains, it follows
that not each has a finite description *if* the places can be listed, or each has finitely many looks.
Places around a thing in space cannot be listed, so for his own case this is an assumption and not a
result. The mathematics is standard (Cantor, Baire, Brouwer 1910, Sierpiński 1920; Gold 1967 for
`guess_iff`); the theorems of Sierpiński and Brouwer are proved in `Interface/Spaces.lean`, as we did not
find them in Mathlib in that form. Not covered: time, movement, anticipation, and functions called on
functions. None of it shows that experience is so.

## A Lisp on this base

`Lisp/Basic.lean` is a small Lisp in the manner of McCarthy's of 1960, with its interpreter
written as one rule of the self-describing system. The only assumptions are the three above.

| Statement | Name |
|---|---|
| The system gives a program's result exactly when the language does, and the same one | `lisp_correct` |
| It gives nothing else | `lisp_only` |
| The general reader, given the interpreter's description, is the Lisp too | `read_lisp` |
| `equal` is a program, and right on everything made of atoms and pairs | `equal_right` |
| `eq?` of a pair with itself is an error | `eq_of_pair` |
| A function keeps the values it was made with | `keeps_its_own` |

A function is a body united with the values it holds. Underneath it can be opened like
anything built; the language has no form that does so. `if` accepts true and false and
nothing else: a question that does not apply is an error, here as in `eq?`. Choices, not
forced: the list of forms, the strict `if`, left before right, and variables written as
numbers.

### The tower

`Lisp/Tower.lean` writes the interpreter again, this time in the Lisp. It can then interpret
itself, interpreting itself, and so on to any height.

| Statement | Name |
|---|---|
| At every height, a closed program has the same value or the same error, whenever no function is in it | `tower_correct` |
| At every height, it runs for ever exactly when the program does | `tower_ends` |
| All of this holds on the seven-ability system | `tower_on_the_base` |

Values stand for themselves, so the interpreter needs no marks, and `if`, errors and the
order of evaluation are handed down to the level below. That makes it short, and means that
it does not explain them: a reader who took them otherwise would read it otherwise. A result
with a function in it is matched by one that stands for it, not by the same one. Forms are
named by eleven atoms.

### The interpreter that takes nothing from below

`Lisp/Explicit.lean` writes the interpreter a third time. This one marks every value, tests before
it acts, writes errors out, and keeps functions as data. It never comes to a case that the
core of the language does not cover.

The question is what it tells a stranger. The stranger has a *machine*: the core of the
language, and any behaviour at all where the core is silent (`car` of an atom, `if` on a
pair, a pair applied, `pair?` of a function, a variable with no binder, and so on).

| Statement | Name |
|---|---|
| On every such machine, it gives exactly our language's results, errors written out | `explicit_anywhere` |
| If it is right about the machine it runs on, that machine's language is ours | `explicit_settles` |
| It is right about a machine exactly when that machine's language is ours | `fits_iff` |
| It is right about ours | `ours_fits` |
| A machine whose `if` may take the first branch on some pair is found out | `loose_if_found` |

"Language" here means which function-free values each closed program has. An error and a run
without end are not told apart in that comparison, though the interpreter does write the
error out.

### The order of evaluation

In `Lisp/Order.lean` the stranger's machine may also put off any argument, or either part of a
pair, each time as it likes, and work it out only if it is needed.

| Statement | Name |
|---|---|
| Any program that has a value when everything is worked out first, meeting no silent case, has that value and no other on every such machine | `same_in_any_order` |
| On every such machine, the interpreter gives exactly our language's results, and nothing when the program runs for ever | `explicit_in_any_order` |
| It is right about a machine exactly when that machine's language is ours | `fits_order_iff` |
| It is right about ours | `ours_fits_order` |
| A machine that may put off an argument, or a part of a pair, that has no value is found out | `late_argument_found`, `late_first_found`, `late_second_found` |

The first is about every program. The second needs how this interpreter is written: it calls
itself only as the last thing it does, so nothing put off can hide an endless run.

### The conditional

In `Lisp/If.lean` the stranger's `if` may be another one too. On true it may take either branch,
and on false either; and it may have to work out the other branch as well, when it takes the
first, when it takes the second, or both. That is sixteen rules, of which one is ours.

| Statement | Name |
|---|---|
| If the interpreter is right about the machine it runs on, the rule is ours | `if_settled` |
| And so the machine's language is ours: the conditional, the order and the silent cases together | `explicit_settles_all` |
| It is right about ours | `ours_fits_all` |
| How the other fifteen are found out | `false_first`, `always_second`, `both_none`, `first_too` |

It is assumed that the rule is one rule and not a different one each time, and that on what
is neither true nor false `if` takes one of its branches or gives nothing; it does not make
up an answer of its own.

### What the stranger must still have

The other core rules, with variables bound where they are written, and with true and false as
the answers of `eq?` and `pair?`; and how programs are written as data. A machine sees the
case in hand, not the rest of the run. What is put off is worked out afresh each time; a
machine that remembers the answer is not covered.

### Which forms are needed

`Lisp/Needed.lean` asks of each of the ten forms whether the Lisp could do without it: `quote`,
variables, `lambda`, application, `if`, `car`, `cdr`, `pair?`, `cons` and `eq?`.

| Statement | Name |
|---|---|
| Any interpreter for the Lisp, written in the Lisp, uses every one of them | `all_needed` |
| There is one | `self_interprets` |
| No form can be translated away, piece by piece, with constants and application kept as they are | `no_way_round` |
| Without application every program ends | `always_ends` |
| Without `quote` the only atoms to be had are true and false | `only_true_false` |
| Leave a form out, and inputs that differ only in what it would have shown are treated the same | `same_look` |
| Some programs have answers deeper than themselves, by as much as you like | `deep_program` |

An interpreter here is given a closed program as data and gives the same function-free values.
The result is about this list of forms, and this way of writing programs as data: a form's name
is the first part of a pair, and a value stands for itself. It does not say that no other list
would do, or a shorter one with other forms in it.

### Why not fewer: tree calculus

Barry Jay's tree calculus has one node and five rules, and no quotation: every program can be
opened as it is. `Trees.lean` and `Lisp/Equals.lean` compare it with the Lisp on one point.

| | Statement | Name |
|---|---|---|
| Lisp | Programs with the same results can be exchanged anywhere, and no function-free answer changes | `equals_for_equals` |
| Lisp | Functions that give the same on every argument are the same to every program | `functions_alike` |
| Lisp | There are different functions of that kind | `written_otherwise` |
| Trees | Any two different programs are told apart by a program | `told_apart` |
| Trees | Nothing can be put for a program but itself | `only_itself` |
| Trees | That holds even of programs that give the same on every input | `same_but_told_apart` |

In the Lisp a program can be opened only if it was quoted, and a function never. This is one
difference, not a proof that it is why the Lisp has more forms.

### How small, with equals for equals

`Small/Basic.lean` and `Small/Needed.lean` ask it the other way round: start from lambda calculus and
add what it takes to interpret itself from its own text, with answers that are data. Three forms
do it, six in all: variables, `lambda`, application, `nil`, `cons`, and `split`, which asks
whether data is nil or a pair and if a pair gives its two parts.

| Statement | Name |
|---|---|
| It interprets itself from its own text, to any height | `self_interprets`, `tower_correct` |
| Equals may be put for equals; functions that behave the same are the same to every program | `equals_for_equals`, `functions_alike` |
| So no program turns a function into its text | `no_quoting` |
| An interpreter written in it uses every form but perhaps `nil` | `five_needed` |
| Without `nil`, a program by itself gives no data | `nothing_to_show` |
| `car`, `cdr` and `pair?` are uses of `split` | `car_is`, `cdr_is`, `pairp_is` |

Against the ten forms of the Lisp: `quote` is not needed as a form, since data can be written out
with `nil` and `cons`; `car`, `cdr`, `pair?` and `if` are one form; `eq?` goes because there is
one atom. There are no errors here: a program that goes wrong gives nothing, as one that never
ends does. Not shown: that six is the least there can be. The forms are needed given this list
of six, and another list might be shorter.

### The Lisp, translated into the six

`Small/FromLisp.lean` turns every program of the ten-form Lisp into a program of the six forms, piece by
piece: a program's translation is put together from those of its parts.

| Statement | Name |
|---|---|
| The same function-free results: values, and errors with the same thing at fault | `same_answer` |
| An unbound variable is the same error | `same_unbound` |
| It ends exactly when the program does | `same_end` |
| The six forms can interpret the translation, to any height | `tower_down` |

Atoms are numbered. The cost is marks: in the six forms a function can be asked nothing
without going wrong, but in the Lisp `pair?` answers no of it, and an error says what was at fault. So every value carries a mark of its
kind and every result a mark of whether it went well. Not shown: that equals in the Lisp stay
equal once translated, where a six-form program could hand them things that carry no marks.

### An interpreter that says what is left unsaid

The interpreter of `Small/Basic.lean` leaves calls to the machine below, and so leaves open when
an argument is worked out and what comes of a program that goes wrong. `Small/Settled.lean` has
another. It works out every argument first, sees that a thing is a function before calling it,
and goes on for ever where a program goes wrong, so that nothing comes of it. It leans on none of
this itself: whatever it hands over is already worked out.

A machine, here, shares the six rules, lexical scope, and how text is read as a program. It may
put off an argument or a part of a pair, each time as it likes; it may work out the parts of a
program in any order; and where a program goes wrong it may do anything.

| Statement | Name |
|---|---|
| Reading any program, it never needs an argument put off or worked out for it, and never goes wrong | `never_silent` |
| It is right about every program on every machine: the same answers, and an end only if there is one | `interp_anyhow` |
| If on some machine every program comes to the same directly and read, that machine's language is the six forms | `settles` |
| There is such a machine | `settles_applies`, `eager_agrees` |
| It interprets itself, to any height | `tower_correct` |
| On a lazy machine the short interpreter gives an answer to a program that has none, as that machine does | `old_goes_along` |

It is 2,426 pairs (`E_size`) against 629. That nothing comes of a program that goes wrong is our
choice; that the interpreter carries it to any machine is what is shown.

### Text and values

The theorems on the interpreter in `Small/Basic.lean` are about programs that give data.
`Small/Values.lean` has the rest: a program may give a function, and what the short interpreter
gives in its place is a function no program can tell from it. That makes two worlds with a passage
between them: programs as text, and values, where those no program can tell apart count as one.

| Statement | Name |
|---|---|
| What the interpreter gives, no program can tell from what the program gives; to any height | `interp_alike`, `tower_alike` |
| Like functions called on like values give like values | `app_alike` |
| Values have `K` and `S`, so they are a partial combinatory algebra | `has_k`, `has_s` |
| From any text of a value, a program gives the value | `read_text`, `read_only` |
| No program gives, for every value, some text of it | `no_writing` |
| A function that gives data on every value gives the same data on all | `all_the_same` |
| Data can be written down by a program | `data_written` |
| A text of a call is put together from texts of its parts | `text_call` |
| Any way of writing values as data that some program can read goes over into text, by a program | `most_general`, `text_read` |

In Longley's setting of partial combinatory algebras this is an adjunction, with the interpreter as
its counit. The table has what that comes to here; the adjunction itself is not stated in Lean.

It does not single out this language. `Lisp/Values.lean` has every statement of the table for the
ten-form Lisp, under the same names, with its many atoms and its errors: there what the
interpreter gives for an error is the same error, with something like at fault. Two things differ:

| Statement | Name |
|---|---|
| What gives data on the function that never answers gives the same on every function and every atom, but not on pairs | `Lisp.Values.all_the_same` |
| So no program answers whether a thing is a function; from outside it can be seen, by an error | `no_function_test`, `seen_outside` |

### What reading itself costs

`Small/Price.lean` has the classical diagonal argument (Cantor, Turing) for the six forms. A program
here takes one input. It gives no answer if it goes wrong or runs for ever, and the file says what
each means: going wrong is an unbound variable, a call of what is not a function, or a `split` of
one, in any part and in whatever order the parts are taken.

| Statement | Name |
|---|---|
| Whatever reads a set of programs, the program that asks it about itself and says otherwise gives no answer, if it is in the set | `price` |
| So if every program of a set answers, and the set has that program for each reader in it, none in it reads them all | `all_answer` |
| An example: the programs without `lambda` and calls all answer, and none of them reads them all | `without_functions` |
| The short interpreter reads every program with an input | `reader_reads` |
| It goes wrong only on programs that do | `wrong_back` |
| Turned on itself, it does not go wrong and gives no answer | `turned_endless` |
| A program like that waits on a call that is like that again, without end | `endless_goes_on` |
| No program says, of every program and input, whether an answer comes | `no_deciding` |
| One definite answer for each data, and no program gives them all | `missing` |

`missing` names what `functions_not_full` in `Interface/Sides.lean` only shows to exist. Typed
languages that answer always and still have interpreters of a kind (Brown and Palsberg, 2016)
leave out the program `price` needs, or mean something weaker by reading.

### Which languages can read themselves

`Features/` asks what it takes, of any language and not only these. A language there is what its
closed programs come to, and calling, with three things assumed (`Lang`): a call has at most one
result; programs can be put together from calls (`K` and `S`); and there is data, some of it in
pairs, which programs build and take apart. No text and no interpreter is assumed.

It has *finitely many beginnings* (`Finite`) if every value can be had, by calling, from data and
some finite list of values, as far as programs can tell.

| Statement | Name |
|---|---|
| Some program reads every value from data exactly when there are finitely many beginnings | `self_reading` |
| Exactly then there is a most general way of writing values as data | `self_reading` |
| Any two most general ways go over into each other, by programs | `Lang.MostGeneral.unique` |
| If functions that never answer look alike (`Opaque`), and each datum is recognised by some program (`Recognises`), no program writes every value down in a way that some program reads | `no_writing` |
| All of it together | `pairing` |
| The six forms have all three; so do the ten | `small_has`, `lisp_has` |
| Tree calculus has all but `Opaque`, and there a program writes every value down | `trees_has`, `trees_write` |
| Endlessly many trees at once have the rest, but not finitely many beginnings | `many_not_finite` |

For the six forms, `SmallForms.finite_by_forms` gives the beginnings from the forms, one for each and two for
variables, without the interpreter. For the ten they are had only from the interpreter that is there.
Likeness here is by the data programs give; for the ten forms it does not see errors.

This does not single out Lisp. Not shown: that each of the three things assumed is needed, or
`Recognises`; and why an interpreter for a Lisp is so short.

### Nothing returns

`Ask/` is a language with two things to do: look at something (`split`), or send something
finished to something closed (`send`), and that is the end of one's part. Expressions are
`nil`, `cons`, variables and `close`, and are only read off, never run. A function is a
`split` closed up: it is sent its argument together with whatever waits for the answer.

`split` has three branches: empty, a pair, or closed. The third is Scheme's `procedure?`, had as
a branch. Whoever asks gives two places to send to, `out` and `wrong`. The rules are silent in
two cases, something sent to data and a variable nobody bound, and there we say the program
goes wrong.

| Statement | Name |
|---|---|
| It interprets itself, to any height, with the same answers in data | `self_interprets`, `tower_correct` |
| It goes wrong, or runs for ever, exactly when the program does | `tower_wrong`, `tower_ends` |
| Given any program, the interpreter never comes to where the rules are silent | `never_silent` |
| Where the program goes wrong, it says so, by sending to `wrong` | `says_wrong` |
| It is right about every program on every machine that shares the rules, however long that puts things off and whatever it does where they are silent | `interp_anyhow`, `tower_anyhow` |
| If on such a machine every program comes to the same directly and read, the machine's language is this one | `settles` |
| There is such a machine, and there are others, with other languages | `settles_applies`, `otherwise` |
| Every program of the six forms has the same answers translated | `same_answer`, `tower_down` |

The machine shares: how text is read as a program, lexical scope, and what `split` and `send`
do when all is well. These the interpreter does not explain. That silence means `wrong` is our
choice; that the interpreter carries it to any machine is what is shown. A machine that does not
notice an unbound variable it was sent counts as doing as it likes where the rules are silent.
It is no smaller than the six forms: variables, three for data, and two for what is closed. Its
interpreter's text is longer, 1,456 pairs (`self_size`) against 629. The order in which the six
forms are worked out has not vanished; it is written out in the translation. Not shown: that a
program of the six forms which goes wrong or never ends does the same translated.

### Without variables

`Three/` is `Ask/` with three places instead of variables: *kept*, *left* and *right*. `split`
puts the parts of a pair left and right. `close e c` keeps `e`; when something is sent to it, `c`
runs with that kept, what was sent on the left, and nil on the right. Nothing reaches outward for
a name. The rules are silent in one case, when something is sent to data.

| Statement | Name |
|---|---|
| It interprets itself, to any height; it goes wrong, or runs for ever, exactly when the program does | `tower_correct`, `tower_wrong`, `tower_ends` |
| Given any program, the interpreter never comes to where the rules are silent, and says `wrong` where the program goes wrong | `never_silent`, `says_wrong` |
| It is right about every program on every machine that shares the rules | `interp_anyhow`, `tower_anyhow` |
| If on such a machine every program comes to the same directly and read, the machine's language is this one; and there is such a machine | `settles`, `settles_applies` |
| Every program of `Ask/` translates: the same answers in data, wrong and endless when it was | `same_answer`, `down_wrong`, `down_end` |
| So the six forms have the same answers without variables, through the tower at any height | `tower_down` |

So variables are not needed, and lexical scope is no longer among what a machine must share. It
must still share how text is read as a program, what the three places are, and what `split`,
`send` and `close` do when all is well. The price is length: the interpreter's text is 3,859
pairs (`self_size`), arranged by hand; a shorter one may exist. Nil on the right is our choice.
Not shown: that fewer than three places would not do.

### What the six forms promise

`Returns.lean` asks what is lost on the way down, with two pairs of programs: call `f` then `g`,
or `g` then `f`; call `f` twice, or once and use its answer twice.

| Statement | Name |
|---|---|
| In the six forms each pair can be exchanged anywhere | `order`, `once`, `cannot_tell` |
| Translated into sending, each pair is told apart by something put around it | `order_shows`, `once_shows` |
| And so without variables, and through the tower at any height | `shows_below` |
| Nothing that was itself translated from the six forms can tell them apart | `among_themselves` |

In the six forms a function that is called can do one thing with its answer: give it back where
it was called, once. Below, it is handed what waits, and may pass it by or keep it. The promise
is made by leaving that out of the language. Not shown: that this is all that is lost.

## What Lean's version chooses

These are choices made to write it down, not further claims about the world.

- It unites two things at a time. More can be had by uniting again.
- The self-description results are about one place, with seven of its quales used as marks,
  and seven abilities as the menu. "Needed" means needed relative to that menu.
- Rules are tried in an order (this, else that).
- In `uniting_needed` the quales are finitely many. With infinitely many it can fail.

## Open

Can something built show as a single quale at some place, so that it can no longer be opened
there? Nothing above depends on the answer, and it may differ from system to system. It will
matter for systems stacked in levels, where one passes a single signal to the next. If a
place has finitely many quales, two or more, then by `uniting_needed` some different built
things would have to show there as the same quale.

## Credits

The first assumption is inspired by Husserl, who would not accept all of it: he starts from
things, not quales, and from consciousness, not any system. *Role* is close to his
*syntactical form* (*Formale und transzendentale Logik*, 1929, Appendix I). That appendix is
about judgments; applying it to quales is our step.

`Ask/` is continuation-passing style. Reynolds (*Definitional Interpreters*, 1972) used it to
free an interpreter from the order of the language below; Plotkin (*Call-by-name, call-by-value
and the λ-calculus*, 1975) gave the translation and proved that order then makes no difference.
That a function takes apart a pair of its argument and what waits is in Curien and Herbelin
(*The duality of computation*, 2000), and Curien and Munch-Maccagnoni (2010).

That translations like `Ask/FromSmall.lean` do not keep all equalities is known since Meyer and
Riecke (*Continuations may be unreasonable*, 1988).

Comparing algebras of programs by translating one into the other is Longley's (*Realizability
Toposes and Language Semantics*, 1995); we have it from Faber and van Oosten (*More on geometric
morphisms between realizability toposes*, 2014). Their Theorem 3.5 is close to `self_reading`, with
numbers for data; we have not found it for data in pairs.

That an interpreter can take its order of evaluation from the language below, and how to stop it,
is Reynolds's (1972): it passes on what is to be done with an answer.

`Three/` hands what a function keeps to it as data, which is closure conversion. Doing without
variables is older: Schönfinkel's and Curry's combinators, and, closer to this, the categorical
abstract machine of Cousineau, Curien and Mauny (1985).

Tree calculus is Barry Jay's (*Reflective Programs in Tree Calculus*, 2021), with the rules
now used at treecalcul.us, suggested by Johannes Bader. That one program can compare any two is
his Theorems 11 and 12. Mitchell Wand (*The Theory of Fexprs is Trivial*, 1998) found the like
for a Lisp whose functions can see their arguments unevaluated.
