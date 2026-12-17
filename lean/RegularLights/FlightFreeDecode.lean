import RegularLights.FlightFreeCheck

/-!
# The flight game with every fraction: proof trees written as bytes

Lean reads a proof tree of `FlightFreeCheck.lean` slowly when it is written as
a term: about a minute and two gigabytes for a megabyte of source. The trees of
the landings on an entry that flips with a fraction strictly between `0` and
`1`, on a side whose entries all flip, have 450 000 nodes. They are written
as bytes, and the function `decode` builds a tree from them. Nothing is proved
about `decode`: the soundness theorem `FF.tree_sound` applies to whatever tree
it returns.

The bytes are a program for a machine with a stack of values and a table. An
instruction builds one value, from numbers that follow it and from values
taken off the stack. `store` copies the top of the stack into the table, and
`load` puts an entry of the table on the stack, so that a value used several
times is written once. `proof/flight_free_lean.py` writes the programs.

The machine is a loop, `exec`, meant to be compiled: the files that use it
run it with `native_decide`.
-/

namespace RegularLights

namespace FF

/-- The number `N` as `2 ^ d` bytes, the most significant first, in front of
`acc`. -/
def chunks : ℕ → ℕ → List ℕ → List ℕ
  | 0, N, acc => N :: acc
  | d + 1, N, acc =>
    chunks d (N >>> (2 ^ d * 8)) (chunks d (N &&& (2 ^ (2 ^ d * 8) - 1)) acc)

/-- The bytes of a list of numbers of `1024` bytes each. -/
def bytes (data : List ℕ) : List ℕ := data.foldr (fun N acc => chunks 10 N acc) []

/-- A value of the machine. -/
inductive Val
  | ts (l : List (ℕ × ℚ))
  | pc (c : PosCert)
  | ne (c : NeCert)
  | ge (c : GeCert)
  | bt (c : Btw)
  | sd (c : Side)
  | rg (c : Rng)
  | st (s : Step)
  | sts (l : List Step)
  | cl (c : Clash)
  | hw (h : How)
  | sp (s : Spec)
  | sps (l : List Spec)
  | tr (t : Tree)

namespace Val

def ts' : Val → List (ℕ × ℚ)
  | ts l => l
  | _ => []

def pc' : Val → PosCert
  | pc c => c
  | _ => ⟨0, []⟩

def ne' : Val → NeCert
  | ne c => c
  | _ => .pos ⟨0, []⟩

def ge' : Val → GeCert
  | ge c => c
  | _ => .zero

def bt' : Val → Btw
  | bt c => c
  | _ => .up .zero .zero

def sd' : Val → Side
  | sd c => c
  | _ => .apart (.pos ⟨0, []⟩)

def rg' : Val → Rng
  | rg c => c
  | _ => ⟨0, .zero, .zero⟩

def st' : Val → Step
  | st s => s
  | _ => .adv false (.pos ⟨0, []⟩)

def sts' : Val → List Step
  | sts l => l
  | _ => []

def cl' : Val → Clash
  | cl c => c
  | _ => .both

def hw' : Val → How
  | hw h => h
  | _ => .pure 0

def sp' : Val → Spec
  | sp s => s
  | _ => .pure []

def sps' : Val → List Spec
  | sps l => l
  | _ => []

def tr' : Val → Tree
  | tr t => t
  | _ => .contra 0 0 .both

end Val

/-- The table: a binary tree, an entry at the end of the path that the binary
digits of its index give. -/
inductive Tb
  | nil
  | node (l r : Tb)
  | val (v : Val)

/-- The entry `k` of a table of depth `d`. -/
def Tb.get : ℕ → Tb → ℕ → Val
  | 0, .val v, _ => v
  | d + 1, .node l r, k => if k % 2 = 0 then Tb.get d l (k / 2) else Tb.get d r (k / 2)
  | _, _, _ => .ts []

/-- The table with `v` as entry `k`. -/
def Tb.set : ℕ → Tb → ℕ → Val → Tb
  | 0, _, _, v => .val v
  | d + 1, .node l r, k, v =>
    if k % 2 = 0 then .node (Tb.set d l (k / 2) v) r else .node l (Tb.set d r (k / 2) v)
  | d + 1, _, k, v =>
    if k % 2 = 0 then .node (Tb.set d .nil (k / 2) v) .nil
    else .node .nil (Tb.set d .nil (k / 2) v)

/-- A number in base `128`, the least significant digit first; the digits but
the last have `128` added. With it, the bytes that follow. -/
def num : ℕ → List ℕ → ℕ × List ℕ
  | 0, ts => (0, ts)
  | _ + 1, [] => (0, [])
  | f + 1, t :: ts =>
    if t < 128 then (t, ts) else
      let r := num f ts
      (t - 128 + 128 * r.1, r.2)

/-- A rational: its numerator, even for `n / 2` and odd for `-(n + 1) / 2`,
then its denominator. -/
def rat (ts : List ℕ) : ℚ × List ℕ :=
  let a := num 5 ts
  let d := num 5 a.2
  let z : ℤ := if a.1 % 2 = 0 then Int.ofNat (a.1 / 2) else Int.negSucc (a.1 / 2)
  (if d.1 = 1 then Rat.ofInt z else mkRat z d.1, d.2)

/-- `k` terms: a variable and a coefficient each. -/
def terms : ℕ → List ℕ → List (ℕ × ℚ) × List ℕ
  | 0, ts => ([], ts)
  | k + 1, ts =>
    let i := num 5 ts
    let x := rat i.2
    let l := terms k x.2
    ((i.1, x.1) :: l.1, l.2)

/-- The `k` steps on top of the stack, the last one on top, in front of `acc`;
with them, the rest of the stack. -/
def popSteps : ℕ → List Val → List Step → List Step × List Val
  | 0, st, acc => (acc, st)
  | _ + 1, [], acc => (acc, [])
  | k + 1, v :: st, acc => popSteps k st (v.st' :: acc)

/-- The same for the values that a generic point avoids. -/
def popSpecs : ℕ → List Val → List Spec → List Spec × List Val
  | 0, st, acc => (acc, st)
  | _ + 1, [], acc => (acc, [])
  | k + 1, v :: st, acc => popSpecs k st (v.sp' :: acc)

/-- An instruction that builds a value: the bytes that follow it and the
stack, after it; `none` if it does not find its arguments on the stack, or is
not an instruction. The instructions `3` to `41` take their arguments off the
stack, the last one on top. -/
def build (op : ℕ) (ts : List ℕ) (st : List Val) : Option (List ℕ × List Val) :=
  match op with
  | 1 =>                                  -- a certificate: its constant, its terms
    let c0 := rat ts
    let m := num 5 c0.2
    let l := terms m.1 m.2
    some (l.2, .pc ⟨c0.1, l.1⟩ :: st)
  | 2 =>                                  -- a form
    let m := num 5 ts
    let l := terms m.1 m.2
    some (l.2, .ts l.1 :: st)
  | 17 =>                                 -- a path
    let m := num 5 ts
    let r := popSteps m.1 st []
    some (m.2, .sts r.1 :: r.2)
  | 32 =>                                 -- the values that a generic point avoids
    let m := num 5 ts
    let r := popSpecs m.1 st []
    some (m.2, .sps r.1 :: r.2)
  | 3 =>
    match st with
    | c :: st => some (ts, .ne (.pos c.pc') :: st)
    | _ => none
  | 4 =>
    match st with
    | c :: st => some (ts, .ne (.neg c.pc') :: st)
    | _ => none
  | 5 =>
    some (ts, .ge .zero :: st)
  | 6 =>
    match st with
    | c :: st => some (ts, .ge (.pos c.pc') :: st)
    | _ => none
  | 7 =>
    match st with
    | c2 :: c1 :: st => some (ts, .bt (.up c1.ge' c2.ge') :: st)
    | _ => none
  | 8 =>
    match st with
    | c2 :: c1 :: st => some (ts, .bt (.down c1.ge' c2.ge') :: st)
    | _ => none
  | 9 =>
    match st with
    | c :: st => some (ts, .sd (.apart c.ne') :: st)
    | _ => none
  | 10 =>
    match st with
    | c :: st => some (ts, .sd (.owes c.ne') :: st)
    | _ => none
  | 11 =>
    let sel := num 5 ts
    match st with
    | c2 :: c1 :: st => some (sel.2, .rg ⟨sel.1, c1.ge', c2.ge'⟩ :: st)
    | _ => none
  | 12 =>
    let i := num 5 ts
    match st with
    | s :: st => some (i.2, .st (.comp (decide (i.1 = 1)) s.sd') :: st)
    | _ => none
  | 13 =>
    let i := num 5 ts
    match st with
    | c :: st => some (i.2, .st (.adv (decide (i.1 = 1)) c.ne') :: st)
    | _ => none
  | 14 =>
    let i := num 5 ts
    match st with
    | c :: st => some (i.2, .st (.old (decide (i.1 = 1)) c.ne') :: st)
    | _ => none
  | 15 =>
    let i := num 5 ts
    match st with
    | c :: st => some (i.2, .st (.new (decide (i.1 = 1)) c.ne') :: st)
    | _ => none
  | 16 =>
    let i := num 5 ts
    match st with
    | c :: s :: b :: y :: st => some (i.2, .st (.path (decide (i.1 = 1)) y.ts' b.bt' s.sd' c.ne') :: st)
    | _ => none
  | 18 =>
    some (ts, .cl (.two none) :: st)
  | 19 =>
    match st with
    | c :: st => some (ts, .cl (.two (some c.ne')) :: st)
    | _ => none
  | 20 =>
    some (ts, .cl .both :: st)
  | 21 =>
    let up := num 5 ts
    match st with
    | g :: p :: st => some (up.2, .cl (.ray (decide (up.1 = 1)) p.pc' g.ge') :: st)
    | _ => none
  | 22 =>
    match st with
    | p :: st => some (ts, .cl (.pos p.pc') :: st)
    | _ => none
  | 23 =>
    match st with
    | p :: st => some (ts, .cl (.neg p.pc') :: st)
    | _ => none
  | 24 =>
    match st with
    | b :: st => some (ts, .cl (.seg none b.bt') :: st)
    | _ => none
  | 25 =>
    match st with
    | b :: c :: st => some (ts, .cl (.seg (some c.ne') b.bt') :: st)
    | _ => none
  | 26 =>
    match st with
    | b :: st => some (ts, .cl (.segboth b.bt') :: st)
    | _ => none
  | 27 =>
    match st with
    | b2 :: b1 :: c :: z :: st => some (ts, .cl (.segs z.ts' c.ne' b1.bt' b2.bt') :: st)
    | _ => none
  | 28 =>
    let i := num 5 ts
    some (i.2, .hw (.pure i.1) :: st)
  | 29 =>
    let i := num 5 ts
    let e := num 5 i.2
    match st with
    | c :: st => some (e.2, .hw (.disp i.1 e.1 c.ne') :: st)
    | _ => none
  | 30 =>
    match st with
    | v :: st => some (ts, .sp (.pure v.ts') :: st)
    | _ => none
  | 31 =>
    let col := num 5 ts
    match st with
    | v :: y :: st => some (col.2, .sp (.disp (decide (col.1 = 1)) y.ts' v.ts') :: st)
    | _ => none
  | 33 =>
    let col := num 5 ts
    match st with
    | t5 :: t4 :: t3 :: t2 :: t1 :: r :: c :: y :: st => some (col.2, .tr (.ask (decide (col.1 = 1)) y.ts' c.ne' r.rg' t1.tr' t2.tr' t3.tr' t4.tr' t5.tr') :: st)
    | _ => none
  | 34 =>
    let j := num 5 ts
    match st with
    | z :: ng :: p :: f :: st => some (j.2, .tr (.cut f.ts' j.1 p.tr' ng.tr' z.tr') :: st)
    | _ => none
  | 35 =>
    match st with
    | ng :: p :: h :: f :: st => some (ts, .tr (.cutA f.ts' h.hw' p.tr' ng.tr') :: st)
    | _ => none
  | 36 =>
    match st with
    | t :: av :: r2 :: r1 :: c :: yb :: ya :: st => some (ts, .tr (.gen ya.ts' yb.ts' c.ne' r1.rg' r2.rg' av.sps' t.tr') :: st)
    | _ => none
  | 37 =>
    let b := num 5 ts
    match st with
    | t :: r2 :: r1 :: c2 :: c1 :: p :: st => some (b.2, .tr (.fly p.sts' (decide (b.1 = 1)) c1.ne' c2.ne' r1.rg' r2.rg' t.tr') :: st)
    | _ => none
  | 38 =>
    match st with
    | c :: p :: st => some (ts, .tr (.idle p.sts' c.ne') :: st)
    | _ => none
  | 39 =>
    let a := num 5 ts
    let b := num 5 a.2
    match st with
    | c :: st => some (b.2, .tr (.contra a.1 b.1 c.cl') :: st)
    | _ => none
  | 40 =>
    match st with
    | t4 :: t3 :: t2 :: t1 :: st => some (ts, .tr (.witK t1.tr' t2.tr' t3.tr' t4.tr') :: st)
    | _ => none
  | 41 =>
    match st with
    | t4 :: t3 :: t2 :: t1 :: c1 :: cs :: st => some (ts, .tr (.witD cs.pc' c1.ne' t1.tr' t2.tr' t3.tr' t4.tr') :: st)
    | _ => none
  | _ => none

/-- The machine. `D` is the depth of the table, the first argument bounds the
number of instructions, `n` is the number of entries of the table. The
instruction `42` copies the top of the stack into the table, and `43` puts an
entry of the table on the stack. A byte that is not an instruction, or an
instruction without its arguments, stops the machine. -/
def exec (D : ℕ) : ℕ → List ℕ → List Val → Tb → ℕ → List Val
  | 0, _, st, _, _ => st
  | _ + 1, [], st, _, _ => st
  | fuel + 1, op :: ts, st, tb, n =>
    if op = 43 then
      let k := num 5 ts
      exec D fuel k.2 (Tb.get D tb k.1 :: st) tb n
    else if op = 42 then
      match st with
      | v :: _ => exec D fuel ts st (Tb.set D tb n v) (n + 1)
      | [] => st
    else
      match build op ts st with
      | some r => exec D fuel r.1 r.2 tb n
      | none => st

/-- The tree that a program builds: what it leaves on top of the stack. -/
def decode (D : ℕ) (data : List ℕ) : Tree :=
  match exec D (1024 * data.length) (bytes data) [] .nil 0 with
  | v :: _ => v.tr'
  | [] => .contra 0 0 .both

end FF

end RegularLights
