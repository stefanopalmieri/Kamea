-- The interface: what any system has of its world
import Kamea.Interface.Places
import Kamea.Interface.Comparator
import Kamea.Interface.SelfDescription
import Kamea.Interface.Forced
import Kamea.Interface.Unordered
import Kamea.Interface.Base
import Kamea.Interface.Here

-- The Lisp of ten forms, its interpreters, and what they settle
import Kamea.Lisp.Basic
import Kamea.Lisp.Tower
import Kamea.Lisp.TowerRuns
import Kamea.Lisp.TowerRunsNo
import Kamea.Lisp.Explicit
import Kamea.Lisp.Order
import Kamea.Lisp.If
import Kamea.Lisp.Needed
import Kamea.Lisp.Equals

-- The six forms, and the Lisp translated into them
import Kamea.Small.Basic
import Kamea.Small.Needed
import Kamea.Small.FromLisp
import Kamea.Small.Settled
import Kamea.Small.Values
import Kamea.Lisp.Values

-- Which languages can read themselves
import Kamea.Features.Basic
import Kamea.Features.Small
import Kamea.Features.SmallForms
import Kamea.Features.Lisp
import Kamea.Features.Trees

-- Sending, and able to ask what kind of thing it was handed
import Kamea.Ask.Basic
import Kamea.Ask.FromSmall
import Kamea.Ask.Settled

-- The same without variables: three places
import Kamea.Three.Basic
import Kamea.Three.Settled
import Kamea.Three.FromAsk

-- What the six forms promise, and the languages below do not
import Kamea.Returns

-- Tree calculus, for comparison
import Kamea.Trees

-- Which of them close a function to its own programs
import Kamea.Closed
