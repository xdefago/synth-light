import RegularLights.FlightGame

/-!
# The flight game with every fraction: a checker of proof trees

`FlightGameCheck.lean` checks proof trees for the three moves. Here an entry of
the table may move by any fraction of the way between `0` and `1`. An entry
`(colour, y)` is described by its *displacement* `d`, the fraction times `y`:
a robot that uses it moves by `d`. The displacement of each entry that a proof
meets is a new real variable, so every coordinate of the game is an affine form
in the start of the flight and in these variables, whatever the fractions.

The trees are found by `proof/flight_free.py`. This file defines them and a
function that checks them; `FlightFreeSound.lean` proves that a tree accepted
by the checker is a proof. Everything here is computable.

## Forms

A form (`Aff`) is a list of terms `(i, a)`, for `a` times the variable `i`;
the variable `0` is the constant `1`. A *region* is a list `Γ` of forms, all
of which are positive. The variables in use are those below a number `n`.

## Trees

* `ask`: case on one entry. It flips or keeps, and its displacement is `0`,
  `y`, or a new variable strictly between `0` and `y`.
* `cut`: case on the sign of a form. Where it vanishes, one variable is
  eliminated.
* `cutA`: the same, when the form cannot vanish because of a value that a
  generic point avoids.
* `gen`: a new variable for a point that the adversary chooses strictly
  between two coordinates, away from countably many values (`Avoid`).
* `fly`, `idle`, `contra`: as in `FlightGameCheck.lean`.
-/

namespace RegularLights

namespace FF

/-! ## Affine forms -/

/-- A form: the terms `(i, a)` stand for `a` times the variable `i`, and the
variable `0` is the constant `1`. -/
abbrev Aff := List (ℕ × ℚ)

namespace Aff

/-- Add the term `a` times the variable `i`. -/
def ins (i : ℕ) (a : ℚ) : Aff → Aff
  | [] => if a = 0 then [] else [(i, a)]
  | (j, b) :: l =>
    if i < j then (if a = 0 then (j, b) :: l else (i, a) :: (j, b) :: l)
    else if i = j then (if a + b = 0 then l else (i, a + b) :: l)
    else (j, b) :: ins i a l

def add (f g : Aff) : Aff := f.foldr (fun p r => ins p.1 p.2 r) g

def neg (f : Aff) : Aff := f.map (fun p => (p.1, -p.2))

def sub (f g : Aff) : Aff := add f (neg g)

/-- The product of a form by a rational. -/
def smul (c : ℚ) (f : Aff) : Aff := if c = 0 then [] else f.map (fun p => (p.1, c * p.2))

/-- A constant form. -/
def const (c : ℚ) : Aff := if c = 0 then [] else [(0, c)]

/-- The variable `k`. -/
def var (k : ℕ) : Aff := [(k, 1)]

/-- The coefficient of the variable `k`. -/
def coef (k : ℕ) (f : Aff) : ℚ := ((f.filter (fun p => p.1 = k)).map (fun p => p.2)).sum

/-- The form without the variable `k`. -/
def erase (k : ℕ) (f : Aff) : Aff := f.filter (fun p => p.1 ≠ k)

/-- Replace the variable `k` by the form `rep`. -/
def subst (k : ℕ) (rep f : Aff) : Aff := add (smul (coef k f) rep) (erase k f)

/-- Every variable of the form is below `n`. -/
def bdd (n : ℕ) (f : Aff) : Bool := f.all (fun p => decide (p.1 < n))

/-- The form is a constant. -/
def isConst (f : Aff) : Bool := f.all (fun p => decide (p.1 = 0))

end Aff

/-! ## Certificates of comparisons -/

/-- A certificate that a form is positive on the region: the form is `c0` plus
the combination `terms` of the forms of the region, with `c0 ≥ 0`, positive
multipliers, and `c0 > 0` if there is no term. -/
structure PosCert where
  c0 : ℚ
  terms : List (ℕ × ℚ)

/-- The combination of the forms of `Γ` with the given multipliers. -/
def combo (Γ : List Aff) : List (ℕ × ℚ) → Option Aff
  | [] => some []
  | (j, l) :: ts =>
    match Γ[j]?, combo Γ ts with
    | some g, some r => if 0 < l then some (Aff.add (Aff.smul l g) r) else none
    | _, _ => none

def PosCert.check (Γ : List Aff) (f : Aff) (c : PosCert) : Bool :=
  match combo Γ c.terms with
  | some r =>
    decide (0 ≤ c.c0) && (decide (0 < c.c0) || !c.terms.isEmpty) &&
      decide (Aff.add (Aff.const c.c0) r = f)
  | none => false

/-- A certificate that a form does not vanish: it is positive, or negative. -/
inductive NeCert
  | pos (c : PosCert)
  | neg (c : PosCert)

def NeCert.check (Γ : List Aff) (f : Aff) : NeCert → Bool
  | .pos c => c.check Γ f
  | .neg c => c.check Γ (Aff.neg f)

/-- The sign that the certificate gives. -/
def NeCert.isPos : NeCert → Bool
  | .pos _ => true
  | .neg _ => false

/-- A certificate that a form is nonnegative: it is zero, or positive. -/
inductive GeCert
  | zero
  | pos (c : PosCert)

def GeCert.check (Γ : List Aff) (f : Aff) : GeCert → Bool
  | .zero => decide (f = [])
  | .pos c => c.check Γ f

/-- A certificate that `p` lies between `a` and `b`. -/
inductive Btw
  | up (c1 c2 : GeCert)
  | down (c1 c2 : GeCert)

def Btw.check (Γ : List Aff) (a p b : Aff) : Btw → Bool
  | .up c1 c2 => c1.check Γ (Aff.sub p a) && c2.check Γ (Aff.sub b p)
  | .down c1 c2 => c1.check Γ (Aff.sub a p) && c2.check Γ (Aff.sub p b)

/-- Why a configuration is not gathered: the two robots stand apart, or the
other robot owes a move. -/
inductive Side
  | apart (c : NeCert)
  | owes (c : NeCert)

def Side.check (Γ : List Aff) (f1 f2 : Aff) (owes : Bool) : Side → Bool
  | .apart c => c.check Γ f1
  | .owes c => owes && c.check Γ f2

/-! ## Entries, facts -/

/-- Facts about the table. Colours are relative to the colour of the flight:
`false` is that colour. Coordinates are in the unit `t`. -/
inductive Fact
  /-- the entry flips, or keeps, and its displacement is `d` -/
  | ent (col : Bool) (y : Aff) (flip : Bool) (d : Aff)
  /-- the colour flips at every coordinate `θ h`, `0 < θ ≤ 1` -/
  | ray (col : Bool) (h : Aff)
  /-- the colour flips in place at every nonzero coordinate between `s` and `t` -/
  | seg (col : Bool) (s t : Aff)
  /-- the colour flips at every positive coordinate -/
  | pos (col : Bool)
  /-- the colour flips at every negative coordinate -/
  | neg (col : Bool)

def Fact.subst (k : ℕ) (rep : Aff) : Fact → Fact
  | .ent col y fl d => .ent col (Aff.subst k rep y) fl (Aff.subst k rep d)
  | .ray col h => .ray col (Aff.subst k rep h)
  | .seg col s t => .seg col (Aff.subst k rep s) (Aff.subst k rep t)
  | .pos col => .pos col
  | .neg col => .neg col

def Fact.bdd (n : ℕ) : Fact → Bool
  | .ent _ y _ d => y.bdd n && d.bdd n
  | .ray _ h => h.bdd n
  | .seg _ s t => s.bdd n && t.bdd n
  | .pos _ => true
  | .neg _ => true

/-- The entry `(col, yy)`, according to the most recent fact about it. -/
def lookup : List Fact → Bool → Aff → Option (Bool × Aff)
  | [], _, _ => none
  | .ent c y fl d :: Φ, col, yy => if c = col ∧ y = yy then some (fl, d) else lookup Φ col yy
  | _ :: Φ, col, yy => lookup Φ col yy

/-- A value that a generic point avoids. -/
inductive Avoid
  /-- the variable `k` is not `v` -/
  | pure (k : ℕ) (v : Aff)
  /-- the displacement of the entry `(col, y)` is not `v`, unless `v` is `0` -/
  | disp (col : Bool) (y v : Aff)

def Avoid.subst (j : ℕ) (rep : Aff) : Avoid → Avoid
  | .pure k v => .pure k (Aff.subst j rep v)
  | .disp col y v => .disp col (Aff.subst j rep y) (Aff.subst j rep v)

def Avoid.bdd (n : ℕ) : Avoid → Bool
  | .pure k v => decide (k < n) && v.bdd n
  | .disp _ y v => y.bdd n && v.bdd n

/-! ## The model: states and steps -/

/-- Idle; has Looked and not left; in flight. -/
inductive Ph
  | I | P | M
  deriving DecidableEq

/-- A robot: its place, its colour, the colour it is taking, its destination. -/
structure SRob where
  pos : Aff
  col : Bool
  ncol : Bool
  dest : Aff
  ph : Ph

/-- The robot `x` was idle at the start, and `z` in flight. `dx`, `dz`: the
robot has completed a cycle. -/
structure St where
  x : SRob
  z : SRob
  dx : Bool
  dz : Bool

def St.get (σ : St) (b : Bool) : SRob := if b then σ.z else σ.x

def St.set (σ : St) (b : Bool) (r : SRob) : St :=
  if b then { σ with z := r } else { σ with x := r }

def St.done (σ : St) (b : Bool) : St :=
  if b then { σ with dz := true } else { σ with dx := true }

def SRob.complete (r : SRob) : SRob := ⟨r.dest, r.ncol, r.ncol, r.dest, .I⟩

/-- The steps of a path. In all of them `true` is the robot `z`. -/
inductive Step
  /-- the robot completes its cycle -/
  | comp (i : Bool) (s : Side)
  /-- the robot, which has Looked, takes off -/
  | adv (j : Bool) (c : NeCert)
  /-- the robot Looks and reads the other one at its place, with its old colour -/
  | old (i : Bool) (c : NeCert)
  /-- the same with the colour that the other robot is taking -/
  | new (i : Bool) (c : NeCert)
  /-- the robot Looks and reads the other one in flight, at the coordinate `y` -/
  | path (i : Bool) (y : Aff) (bt : Btw) (s : Side) (c : NeCert)

/-- Robot `i` Looks at the place `p`: it uses the entry that the facts give. -/
def look (Φ : List Fact) (σ : St) (i : Bool) (p : Aff) : Option St :=
  let me := σ.get i
  let yy := if i then Aff.sub me.pos p else Aff.sub p me.pos
  match lookup Φ me.col yy with
  | some (fl, d) =>
    some (σ.set i ⟨me.pos, me.col, xor me.col fl,
      if i then Aff.sub me.pos d else Aff.add me.pos d, .P⟩)
  | none => none

def step (Γ : List Aff) (Φ : List Fact) (σ : St) : Step → Option St
  | .comp i s =>
    let me := σ.get i
    let ot := σ.get (!i)
    if me.ph ≠ .I ∧
        s.check Γ (Aff.sub me.dest ot.pos) (Aff.sub ot.dest ot.pos) (decide (ot.ph ≠ .I)) = true then
      some ((σ.set i me.complete).done i)
    else none
  | .adv j c =>
    let r := σ.get j
    if r.ph = .P ∧ c.check Γ (Aff.sub r.dest r.pos) = true then
      some (σ.set j ⟨r.pos, r.ncol, r.ncol, r.dest, .M⟩)
    else none
  | .old i c =>
    let me := σ.get i
    let ot := σ.get (!i)
    if me.ph = .I ∧ ot.ph ≠ .M ∧ ot.col = me.col ∧ c.check Γ (Aff.sub ot.pos me.pos) = true then
      look Φ σ i ot.pos
    else none
  | .new i c =>
    let me := σ.get i
    let ot := σ.get (!i)
    if me.ph = .I ∧ ot.ph = .P ∧ ot.ncol = me.col ∧ c.check Γ (Aff.sub ot.pos me.pos) = true then
      look Φ σ i ot.pos
    else none
  | .path i y bt s c =>
    let me := σ.get i
    let ot := σ.get (!i)
    let p := if i then Aff.sub me.pos y else Aff.add me.pos y
    if me.ph = .I ∧ ot.ph = .M ∧ ot.col = me.col ∧ bt.check Γ ot.pos p ot.dest = true ∧
        s.check Γ (Aff.sub me.pos ot.pos) (Aff.sub ot.dest ot.pos) true = true ∧
        c.check Γ (Aff.sub p me.pos) = true then
      look Φ σ i p
    else none

def run (Γ : List Aff) (Φ : List Fact) : St → List Step → Option St
  | σ, [] => some σ
  | σ, s :: ss =>
    match step Γ Φ σ s with
    | some σ' => run Γ Φ σ' ss
    | none => none

/-- The flight `⟨κ; s → 1⟩`: `x` idle at `0`, `z` in flight from `s` to `1`. -/
def start (S : Aff) : St :=
  ⟨⟨[], false, false, [], .I⟩, ⟨S, false, false, Aff.const 1, .M⟩, false, false⟩

/-! ## Trees -/

/-- The five forms that bound the coordinates of the game: `1`, `s`, `-s`,
`s - 1`, `1 - s`. -/
def rangeForm (S : Aff) : ℕ → Aff
  | 0 => Aff.const 1
  | 1 => S
  | 2 => Aff.neg S
  | 3 => Aff.sub S (Aff.const 1)
  | _ => Aff.sub (Aff.const 1) S

/-- A certificate that `|y|` is at most one of these forms. -/
structure Rng where
  sel : ℕ
  c1 : GeCert
  c2 : GeCert

def Rng.check (Γ : List Aff) (S y : Aff) (r : Rng) : Bool :=
  r.c1.check Γ (Aff.sub (rangeForm S r.sel) y) && r.c2.check Γ (Aff.add (rangeForm S r.sel) y)

/-- Why two facts contradict each other. -/
inductive Clash
  /-- one entry: it flips and keeps, or it has two displacements -/
  | two (c : Option NeCert)
  /-- both colours flip in place at one coordinate -/
  | both
  /-- an entry keeps where its colour flips -/
  | ray (up : Bool) (c1 : PosCert) (c2 : GeCert)
  | pos (c : PosCert)
  | neg (c : PosCert)
  /-- an entry keeps, or moves, where its colour flips in place -/
  | seg (c : Option NeCert) (b : Btw)
  /-- an entry flips in place where the other colour does -/
  | segboth (b : Btw)
  /-- the two colours flip in place at `z` -/
  | segs (z : Aff) (c : NeCert) (b1 b2 : Btw)

def clash (Γ : List Aff) : Fact → Fact → Clash → Bool
  | .ent c1 y1 f1 d1, .ent c2 y2 f2 d2, .two cc =>
    decide (c1 = c2 ∧ y1 = y2) &&
      (match cc with
       | none => decide (f1 ≠ f2)
       | some c => c.check Γ (Aff.sub d1 d2))
  | .ent c1 y1 f1 d1, .ent c2 y2 f2 d2, .both =>
    decide (c1 ≠ c2 ∧ y1 = y2 ∧ f1 = true ∧ f2 = true ∧ d1 = [] ∧ d2 = [])
  | .ent c1 y fl _, .ray c2 h, .ray up p g =>
    decide (c1 = c2) && !fl &&
      (if up then p.check Γ y && g.check Γ (Aff.sub h y)
       else p.check Γ (Aff.neg y) && g.check Γ (Aff.sub y h))
  | .ent c1 y fl _, .pos c2, .pos p => decide (c1 = c2) && !fl && p.check Γ y
  | .ent c1 y fl _, .neg c2, .neg p => decide (c1 = c2) && !fl && p.check Γ (Aff.neg y)
  | .ent c1 y fl d, .seg c2 s t, .seg cc bt =>
    decide (c1 = c2) && bt.check Γ s y t &&
      (match cc with
       | none => !fl
       | some c => c.check Γ d)
  | .ent c1 y fl d, .seg c2 s t, .segboth bt =>
    decide (c1 ≠ c2 ∧ fl = true ∧ d = []) && bt.check Γ s y t
  | .seg c1 s1 t1, .seg c2 s2 t2, .segs z c b1 b2 =>
    decide (c1 ≠ c2) && c.check Γ z && b1.check Γ s1 z t1 && b2.check Γ s2 z t2
  | _, _, _ => false

/-- Why a form cannot vanish. -/
inductive How
  /-- it would give a generic point the value of the avoidance `i` -/
  | pure (i : ℕ)
  /-- it would give the displacement of the fact `e`, a variable that does not
  vanish, the value of the avoidance `i` -/
  | disp (i e : ℕ) (c : NeCert)

/-- A value that the generic point of a `gen` node avoids. -/
inductive Spec
  | pure (v : Aff)
  | disp (col : Bool) (y v : Aff)

def Spec.ok (n : ℕ) : Spec → Bool
  | .pure v => v.bdd n
  | .disp _ y v => v.bdd n && y.bdd (n + 1) && decide (Aff.coef n y ≠ 0)

def Spec.avoid (n : ℕ) : Spec → Avoid
  | .pure v => .pure n v
  | .disp col y v => .disp col y v

inductive Tree
  | ask (col : Bool) (y : Aff) (c : NeCert) (r : Rng) (f fs fo k ko : Tree)
  | cut (f : Aff) (j : ℕ) (p n z : Tree)
  | cutA (f : Aff) (h : How) (p n : Tree)
  | gen (ya yb : Aff) (c : NeCert) (r1 r2 : Rng) (av : List Spec) (child : Tree)
  | fly (path : List Step) (b : Bool) (c1 c2 : NeCert) (r1 r2 : Rng) (child : Tree)
  | idle (path : List Step) (c : NeCert)
  | contra (a b : ℕ) (c : Clash)
  /-- The positive side has no trap, there is a bad pair at `1`, and both
  colours reach at `1/2`: some colour keeps at a coordinate `c` with
  `0 < c < 1/2`, a new variable. Subtrees: the colour of the flight keeps with
  a new displacement, or keeps and reaches; the same for the other colour. -/
  | witK (wk wko bk bko : Tree)
  /-- A trap at `1`, on a side where both colours always flip, and the start
  `S` is positive. The flight is not doomed: its colour does not flip in place
  at `S`, or at a new variable `c` strictly between `S` and `1`. Subtrees: at
  `S` it flips with a new displacement, or flips and reaches; the same at
  `c`. -/
  | witD (cs : PosCert) (c1 : NeCert) (sf sfo cf cfo : Tree)

/-- The facts that make the flight `⟨col; s → t⟩` doomed, the most recent first. -/
def flyFacts (col : Bool) (s t : Aff) : List Fact :=
  let h := Aff.smul (1 / 2) t
  [.seg col s t, .ray (!col) h, .ray col h, .ent (!col) h true h, .ent col h true h,
   .ent (!col) t true h, .ent col t true []]

/-- An entry that keeps, or that reaches. -/
def launch (Φ : List Fact) (col : Bool) (y : Aff) : Bool :=
  match lookup Φ col y with
  | some (fl, d) => !fl || decide (d = y)
  | none => false

/-- Both robots are idle at an entry from which a flight starts: it keeps, or
reaches, or it flips in place and the entry of the other colour keeps or
reaches. -/
def idleGood (Φ : List Fact) (col : Bool) (y : Aff) : Bool :=
  launch Φ col y ||
    (match lookup Φ col y with
     | some (fl, d) => fl && decide (d = []) && launch Φ (!col) y
     | none => false)

def nonConst (Γ : List Aff) : List Aff := Γ.filter (fun g => !g.isConst)

/-- The two forms that put the variable `k` strictly between `a` and `b`. -/
def strictly (up : Bool) (k : ℕ) (a b : Aff) : List Aff :=
  if up then [Aff.sub (Aff.var k) a, Aff.sub b (Aff.var k)]
  else [Aff.sub a (Aff.var k), Aff.sub (Aff.var k) b]

def howOK (Γ : List Aff) (Φ : List Fact) (Ψ : List Avoid) (f : Aff) : How → Bool
  | .pure i =>
    match Ψ[i]? with
    | some (.pure k v) =>
      decide (Aff.coef k f ≠ 0) &&
        decide (f = Aff.smul (Aff.coef k f) (Aff.sub (Aff.var k) v))
    | _ => false
  | .disp i q c =>
    match Ψ[i]?, Φ[q]? with
    | some (.disp col y v), some (.ent col' y' _ [(m, a)]) =>
      decide (col = col' ∧ y = y' ∧ a = 1 ∧ Aff.coef m f ≠ 0) &&
        decide (f = Aff.smul (Aff.coef m f) (Aff.sub (Aff.var m) v)) &&
        c.check Γ (Aff.var m)
    | _, _ => false

/-- The four entries of a trap at `1` whose toggling colour is that of the
flight. -/
def trapEnts (Φ : List Fact) : Bool :=
  decide (lookup Φ false (Aff.const 1) = some (true, [])) &&
    decide (lookup Φ true (Aff.const 1) = some (true, Aff.const (1 / 2))) &&
    decide (lookup Φ false (Aff.const (1 / 2)) = some (true, Aff.const (1 / 2))) &&
    decide (lookup Φ true (Aff.const (1 / 2)) = some (true, Aff.const (1 / 2)))

/-- The facts say that the colour flips at every positive coordinate. -/
def hasPos (col : Bool) : List Fact → Bool
  | [] => false
  | .pos c :: Φ => decide (c = col) || hasPos col Φ
  | _ :: Φ => hasPos col Φ

/-- `nt`: for the positive and for the negative coordinates, that side has no
trap, so a flight that lands there is not doomed. `n`: the variables in use are
those below `n`. `S`: the start of the flight. -/
def checkTree (nt : Bool × Bool) :
    ℕ → Aff → List Aff → List Fact → List Avoid → Tree → Bool
  | n, S, Γ, Φ, Ψ, .ask col y c r tf tfs tfo tk tko =>
    decide (0 < n) && y.bdd n && c.check Γ y && r.check Γ S y &&
      checkTree nt (n + 1) S (Γ ++ strictly c.isPos n [] y) (.ent col y true (Aff.var n) :: Φ) Ψ tf &&
      checkTree nt n S Γ (.ent col y true [] :: Φ) Ψ tfs &&
      checkTree nt n S Γ (.ent col y true y :: Φ) Ψ tfo &&
      checkTree nt (n + 1) S (Γ ++ strictly c.isPos n [] y) (.ent col y false (Aff.var n) :: Φ) Ψ tk &&
      checkTree nt n S Γ (.ent col y false y :: Φ) Ψ tko
  | n, S, Γ, Φ, Ψ, .cut f j p ng z =>
    f.bdd n && decide (Aff.coef j f ≠ 0) &&
      checkTree nt n S (Γ ++ [f]) Φ Ψ p && checkTree nt n S (Γ ++ [Aff.neg f]) Φ Ψ ng &&
      (let rep := Aff.smul (-1 / Aff.coef j f) (Aff.erase j f)
       checkTree nt n (Aff.subst j rep S) (nonConst (Γ.map (Aff.subst j rep)))
         (Φ.map (Fact.subst j rep)) (Ψ.map (Avoid.subst j rep)) z)
  | n, S, Γ, Φ, Ψ, .cutA f h p ng =>
    f.bdd n && howOK Γ Φ Ψ f h &&
      checkTree nt n S (Γ ++ [f]) Φ Ψ p && checkTree nt n S (Γ ++ [Aff.neg f]) Φ Ψ ng
  | n, S, Γ, Φ, Ψ, .gen ya yb c r1 r2 av child =>
    decide (0 < n) && ya.bdd n && yb.bdd n && c.check Γ (Aff.sub yb ya) &&
      r1.check Γ S ya && r2.check Γ S yb && av.all (Spec.ok n) &&
      checkTree nt (n + 1) S (Γ ++ strictly c.isPos n ya yb) Φ (Ψ ++ av.map (Spec.avoid n)) child
  | n, S, Γ, Φ, Ψ, .fly path b c1 c2 r1 r2 child =>
    match run Γ Φ (start S) path with
    | none => false
    | some σ =>
      let rb := σ.get b
      let ra := σ.get (!b)
      let s := if b then Aff.sub rb.pos ra.pos else Aff.sub ra.pos rb.pos
      let t := if b then Aff.sub rb.dest ra.pos else Aff.sub ra.pos rb.dest
      decide (ra.ph = .I) && decide (rb.ph = .M) && decide (ra.col = rb.col) && σ.dz &&
        (!b || σ.dx) && c1.check Γ t && c2.check Γ (Aff.sub s t) && r1.check Γ S s &&
        r2.check Γ S t && s.bdd n && t.bdd n &&
        ((if c1.isPos then nt.1 else nt.2) ||
          checkTree nt n S Γ (flyFacts ra.col s t ++ Φ) Ψ child)
  | _, S, Γ, Φ, _, .idle path c =>
    match run Γ Φ (start S) path with
    | none => false
    | some σ =>
      decide (σ.x.ph = .I) && decide (σ.z.ph = .I) && decide (σ.x.col = σ.z.col) && σ.dz &&
        c.check Γ (Aff.sub σ.z.pos σ.x.pos) && idleGood Φ σ.x.col (Aff.sub σ.z.pos σ.x.pos)
  | _, _, Γ, Φ, _, .contra a b c =>
    match Φ[a]?, Φ[b]? with
    | some fa, some fb => clash Γ fa fb c
    | _, _ => false
  | n, S, Γ, Φ, Ψ, .witK wk wko bk bko =>
    decide (0 < n) && nt.1 && trapEnts Φ &&
      checkTree nt (n + 2) S
        (Γ ++ strictly true n [] (Aff.const (1 / 2)) ++ strictly true (n + 1) [] (Aff.var n))
        (.ent false (Aff.var n) false (Aff.var (n + 1)) :: Φ) Ψ wk &&
      checkTree nt (n + 1) S (Γ ++ strictly true n [] (Aff.const (1 / 2)))
        (.ent false (Aff.var n) false (Aff.var n) :: Φ) Ψ wko &&
      checkTree nt (n + 2) S
        (Γ ++ strictly true n [] (Aff.const (1 / 2)) ++ strictly true (n + 1) [] (Aff.var n))
        (.ent true (Aff.var n) false (Aff.var (n + 1)) :: Φ) Ψ bk &&
      checkTree nt (n + 1) S (Γ ++ strictly true n [] (Aff.const (1 / 2)))
        (.ent true (Aff.var n) false (Aff.var n) :: Φ) Ψ bko
  | n, S, Γ, Φ, Ψ, .witD cs c1 sf sfo cf cfo =>
    decide (0 < n) && S.bdd n && trapEnts Φ && hasPos false Φ && hasPos true Φ &&
      cs.check Γ S && c1.check Γ (Aff.sub (Aff.const 1) S) &&
      checkTree nt (n + 1) S (Γ ++ strictly true n [] S) (.ent false S true (Aff.var n) :: Φ) Ψ sf &&
      checkTree nt n S Γ (.ent false S true S :: Φ) Ψ sfo &&
      checkTree nt (n + 2) S
        (Γ ++ strictly c1.isPos n S (Aff.const 1) ++ strictly true (n + 1) [] (Aff.var n))
        (.ent false (Aff.var n) true (Aff.var (n + 1)) :: Φ) Ψ cf &&
      checkTree nt (n + 1) S (Γ ++ strictly c1.isPos n S (Aff.const 1))
        (.ent false (Aff.var n) true (Aff.var n) :: Φ) Ψ cfo

/-- The variables of the start, of the region, of the facts and of the
avoidances are below `n`. -/
def ctxBdd (n : ℕ) (S : Aff) (Γ : List Aff) (Φ : List Fact) (Ψ : List Avoid) : Bool :=
  S.bdd n && Γ.all (Aff.bdd n) && Φ.all (Fact.bdd n) && Ψ.all (Avoid.bdd n)

end FF

end RegularLights
