import RegularLights.FlightGame

/-!
# The flight game: a checker of proof trees

The statement of `FlightGame.lean` is proved by a case analysis that a script,
`proof/flight_cert.py`, finds and writes down as *proof trees*. This file
defines the trees and a function that checks them; `FlightGameSound.lean`
proves that a tree accepted by the checker is a proof.

Everything here is computable, so that the checker can be run by the kernel.

## Coordinates

The flight starts from `⟨κ; s → t⟩`. Coordinates are taken in the unit `t`,
and the start of the flight is then a real parameter `s / t`; some hypotheses
bring a second parameter. A coordinate that arises in the game is an affine
form `k + a u₁ + b u₂` in two free variables with rational coefficients
(`Aff`). A *region* is a list `Γ` of forms, all of which are positive.

## Comparisons

The checker never decides a comparison by itself. Each comparison it needs
comes with a certificate: `f > 0` is certified by nonnegative multipliers that
write `f` as a constant plus a combination of the forms of `Γ` (`PosCert`).

## Trees

A proof tree (`Tree`) establishes that the adversary wins against every table
that satisfies a list of *facts* (`Fact`).

* `ask`: case on the kind of one entry.
* `fly`: a path of the adversary leads to a flight. Either that flight is not
  doomed, and the adversary has won; or it is, which adds seven facts.
* `idle`: a path leads to both robots idle at an entry from which a flight
  starts.
* `contra`: two facts contradict each other.

A path is a list of `Step`s of the model of `FlightGame.lean`. A `Cover` cuts
the region along the zero set of a form, until a tree applies.
-/

namespace RegularLights

namespace FG

/-! ## Affine forms -/

/-- The affine form `k + a u₁ + b u₂`. -/
structure Aff where
  k : ℚ
  a : ℚ
  b : ℚ
  deriving DecidableEq

namespace Aff

instance : Add Aff := ⟨fun f g => ⟨f.k + g.k, f.a + g.a, f.b + g.b⟩⟩
instance : Sub Aff := ⟨fun f g => ⟨f.k - g.k, f.a - g.a, f.b - g.b⟩⟩
instance : Neg Aff := ⟨fun f => ⟨-f.k, -f.a, -f.b⟩⟩

/-- The product of a form by a rational. -/
def smul (c : ℚ) (f : Aff) : Aff := ⟨c * f.k, c * f.a, c * f.b⟩

/-- A constant form. -/
def const (c : ℚ) : Aff := ⟨c, 0, 0⟩

/-- Replace `u₂` by the form `rep`, which does not contain it. -/
def substB (rep f : Aff) : Aff := ⟨f.k + f.b * rep.k, f.a + f.b * rep.a, 0⟩

/-- Replace `u₁` by the form `rep`, which does not contain it. -/
def substA (rep f : Aff) : Aff := ⟨f.k + f.a * rep.k, 0, f.b + f.a * rep.b⟩

/-- The form is a constant. -/
def isConst (f : Aff) : Bool := decide (f.a = 0 ∧ f.b = 0)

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
  | [] => some (Aff.const 0)
  | (j, l) :: ts =>
    match Γ[j]?, combo Γ ts with
    | some g, some r => if 0 < l then some (Aff.smul l g + r) else none
    | _, _ => none

def PosCert.check (Γ : List Aff) (f : Aff) (c : PosCert) : Bool :=
  match combo Γ c.terms with
  | some r =>
    decide (0 ≤ c.c0) && (decide (0 < c.c0) || !c.terms.isEmpty) && decide (Aff.const c.c0 + r = f)
  | none => false

/-- A certificate that a form does not vanish: it is positive, or negative. -/
inductive NeCert
  | pos (c : PosCert)
  | neg (c : PosCert)

def NeCert.check (Γ : List Aff) (f : Aff) : NeCert → Bool
  | .pos c => c.check Γ f
  | .neg c => c.check Γ (-f)

/-- A certificate that a form is nonnegative: it is zero, or positive. -/
inductive GeCert
  | zero
  | pos (c : PosCert)

def GeCert.check (Γ : List Aff) (f : Aff) : GeCert → Bool
  | .zero => decide (f = Aff.const 0)
  | .pos c => c.check Γ f

/-- A certificate that `p` lies between `a` and `b`. -/
inductive Btw
  | up (c1 c2 : GeCert)
  | down (c1 c2 : GeCert)

def Btw.check (Γ : List Aff) (a p b : Aff) : Btw → Bool
  | .up c1 c2 => c1.check Γ (p - a) && c2.check Γ (b - p)
  | .down c1 c2 => c1.check Γ (a - p) && c2.check Γ (p - b)

/-- Why a configuration is not gathered: the two robots stand apart, or the
other robot owes a move. -/
inductive Side
  | apart (c : NeCert)
  | owes (c : NeCert)

def Side.check (Γ : List Aff) (f1 f2 : Aff) (owes : Bool) : Side → Bool
  | .apart c => c.check Γ f1
  | .owes c => owes && c.check Γ f2

/-! ## Entries, facts -/

/-- The five kinds of entries: keep and halve, keep and reach, flip and stay,
flip and halve, flip and reach. -/
inductive Kind
  | KH | KO | FS | FH | FO
  deriving DecidableEq

def Kind.flips : Kind → Bool
  | .KH => false
  | .KO => false
  | _ => true

def Kind.lamQ : Kind → ℚ
  | .KH => 1 / 2
  | .KO => 1
  | .FS => 0
  | .FH => 1 / 2
  | .FO => 1

/-- The entries from which a flight starts when both robots are idle. -/
def Kind.good : Kind → Bool
  | .KH => true
  | .KO => true
  | .FO => true
  | _ => false

/-- Facts about the table. Colours are relative to the colour of the flight:
`false` is that colour. Coordinates are in the unit `t`. -/
inductive Fact
  /-- the entry is of this kind -/
  | ent (col : Bool) (y : Aff) (k : Kind)
  /-- the entry is not of this kind -/
  | nt (col : Bool) (y : Aff) (k : Kind)
  /-- the colour flips at every coordinate `θ h`, `0 < θ ≤ 1` -/
  | ray (col : Bool) (h : Aff)
  /-- the colour flips in place at every nonzero coordinate between `s` and `t` -/
  | seg (col : Bool) (s t : Aff)
  /-- the colour flips at every positive coordinate -/
  | pos (col : Bool)

/-- The kind of an entry, according to the most recent fact about it. -/
def lookup : List Fact → Bool → Aff → Option Kind
  | [], _, _ => none
  | .ent c y k :: Φ, col, yy => if c = col ∧ y = yy then some k else lookup Φ col yy
  | _ :: Φ, col, yy => lookup Φ col yy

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
  let yy := if i then me.pos - p else p - me.pos
  match lookup Φ me.col yy with
  | some k =>
    some (σ.set i ⟨me.pos, me.col, xor me.col k.flips, me.pos + Aff.smul k.lamQ (p - me.pos), .P⟩)
  | none => none

def step (Γ : List Aff) (Φ : List Fact) (σ : St) : Step → Option St
  | .comp i s =>
    let me := σ.get i
    let ot := σ.get (!i)
    if me.ph ≠ .I ∧
        s.check Γ (me.dest - ot.pos) (ot.dest - ot.pos) (decide (ot.ph ≠ .I)) = true then
      some ((σ.set i me.complete).done i)
    else none
  | .adv j c =>
    let r := σ.get j
    if r.ph = .P ∧ c.check Γ (r.dest - r.pos) = true then
      some (σ.set j ⟨r.pos, r.ncol, r.ncol, r.dest, .M⟩)
    else none
  | .old i c =>
    let me := σ.get i
    let ot := σ.get (!i)
    if me.ph = .I ∧ ot.ph ≠ .M ∧ ot.col = me.col ∧ c.check Γ (ot.pos - me.pos) = true then
      look Φ σ i ot.pos
    else none
  | .new i c =>
    let me := σ.get i
    let ot := σ.get (!i)
    if me.ph = .I ∧ ot.ph = .P ∧ ot.ncol = me.col ∧ c.check Γ (ot.pos - me.pos) = true then
      look Φ σ i ot.pos
    else none
  | .path i y bt s c =>
    let me := σ.get i
    let ot := σ.get (!i)
    let p := if i then me.pos - y else me.pos + y
    if me.ph = .I ∧ ot.ph = .M ∧ ot.col = me.col ∧ bt.check Γ ot.pos p ot.dest = true ∧
        s.check Γ (me.pos - ot.pos) (ot.dest - ot.pos) true = true ∧
        c.check Γ (p - me.pos) = true then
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
  ⟨⟨Aff.const 0, false, false, Aff.const 0, .I⟩, ⟨S, false, false, Aff.const 1, .M⟩, false, false⟩

/-! ## Trees -/

/-- The five forms that bound the coordinates of the game: `1`, `s`, `-s`,
`s - 1`, `1 - s`. -/
def rangeForm (S : Aff) : ℕ → Aff
  | 0 => Aff.const 1
  | 1 => S
  | 2 => -S
  | 3 => S - Aff.const 1
  | _ => Aff.const 1 - S

/-- A certificate that `|y|` is at most one of these forms. -/
structure Rng where
  sel : ℕ
  c1 : GeCert
  c2 : GeCert

def Rng.check (Γ : List Aff) (S y : Aff) (r : Rng) : Bool :=
  r.c1.check Γ (rangeForm S r.sel - y) && r.c2.check Γ (rangeForm S r.sel + y)

/-- Why two facts contradict each other. -/
inductive Clash
  /-- one entry, two kinds -/
  | two
  /-- both colours flip in place at one coordinate -/
  | both
  /-- an entry is and is not of a kind -/
  | nt
  /-- an entry keeps where its colour flips -/
  | ray (up : Bool) (c1 : PosCert) (c2 : GeCert)
  | pos (c : PosCert)
  /-- an entry does not flip in place where its colour does -/
  | seg (b : Btw)
  /-- an entry flips in place where the other colour does -/
  | segboth (b : Btw)
  | notseg (b : Btw)
  /-- the two colours flip in place at `z` -/
  | segs (z : Aff) (c : NeCert) (b1 b2 : Btw)

def clash (Γ : List Aff) : Fact → Fact → Clash → Bool
  | .ent c1 y1 k1, .ent c2 y2 k2, .two => decide (c1 = c2 ∧ y1 = y2 ∧ k1 ≠ k2)
  | .ent c1 y1 k1, .ent c2 y2 k2, .both =>
    decide (c1 ≠ c2 ∧ y1 = y2 ∧ k1 = .FS ∧ k2 = .FS)
  | .ent c1 y1 k1, .nt c2 y2 k2, .nt => decide (c1 = c2 ∧ y1 = y2 ∧ k1 = k2)
  | .ent c1 y k, .ray c2 h, .ray up p g =>
    decide (c1 = c2) && !k.flips &&
      (if up then p.check Γ y && g.check Γ (h - y) else p.check Γ (-y) && g.check Γ (y - h))
  | .ent c1 y k, .pos c2, .pos p => decide (c1 = c2) && !k.flips && p.check Γ y
  | .ent c1 y k, .seg c2 s t, .seg bt => decide (c1 = c2 ∧ k ≠ .FS) && bt.check Γ s y t
  | .ent c1 y k, .seg c2 s t, .segboth bt => decide (c1 ≠ c2 ∧ k = .FS) && bt.check Γ s y t
  | .nt c1 y k, .seg c2 s t, .notseg bt => decide (c1 = c2 ∧ k = .FS) && bt.check Γ s y t
  | .seg c1 s1 t1, .seg c2 s2 t2, .segs z c b1 b2 =>
    decide (c1 ≠ c2) && c.check Γ z && b1.check Γ s1 z t1 && b2.check Γ s2 z t2
  | _, _, _ => false

inductive Tree
  | ask (col : Bool) (y : Aff) (c : NeCert) (r : Rng) (kh ko fs fh fo : Tree)
  | fly (path : List Step) (b : Bool) (c1 c2 : NeCert) (r1 r2 : Rng) (child : Tree)
  | idle (path : List Step) (c : NeCert)
  | contra (a b : ℕ) (c : Clash)

/-- The facts that make the flight `⟨col; s → t⟩` doomed, the most recent first. -/
def flyFacts (col : Bool) (s t : Aff) : List Fact :=
  [.seg col s t, .ray (!col) (Aff.smul (1 / 2) t), .ray col (Aff.smul (1 / 2) t),
   .ent (!col) (Aff.smul (1 / 2) t) .FO, .ent col (Aff.smul (1 / 2) t) .FO,
   .ent (!col) t .FH, .ent col t .FS]

/-- Both robots are idle at an entry from which a flight starts. -/
def idleGood (Φ : List Fact) (col : Bool) (y : Aff) : Bool :=
  match lookup Φ col y with
  | some k =>
    k.good || (decide (k = .FS) &&
      (match lookup Φ (!col) y with
       | some k' => k'.good
       | none => false))
  | none => false

def checkTree (Γ : List Aff) (S : Aff) : List Fact → Tree → Bool
  | Φ, .ask col y c r kh ko fs fh fo =>
    c.check Γ y && r.check Γ S y &&
      checkTree Γ S (.ent col y .KH :: Φ) kh && checkTree Γ S (.ent col y .KO :: Φ) ko &&
      checkTree Γ S (.ent col y .FS :: Φ) fs && checkTree Γ S (.ent col y .FH :: Φ) fh &&
      checkTree Γ S (.ent col y .FO :: Φ) fo
  | Φ, .fly path b c1 c2 r1 r2 child =>
    match run Γ Φ (start S) path with
    | none => false
    | some σ =>
      let rb := σ.get b
      let ra := σ.get (!b)
      let s := if b then rb.pos - ra.pos else ra.pos - rb.pos
      let t := if b then rb.dest - ra.pos else ra.pos - rb.dest
      decide (ra.ph = .I) && decide (rb.ph = .M) && decide (ra.col = rb.col) && σ.dz &&
        (!b || σ.dx) && c1.check Γ t && c2.check Γ (s - t) && r1.check Γ S s &&
        r2.check Γ S t && checkTree Γ S (flyFacts ra.col s t ++ Φ) child
  | Φ, .idle path c =>
    match run Γ Φ (start S) path with
    | none => false
    | some σ =>
      decide (σ.x.ph = .I) && decide (σ.z.ph = .I) && decide (σ.x.col = σ.z.col) && σ.dz &&
        c.check Γ (σ.z.pos - σ.x.pos) && idleGood Φ σ.x.col (σ.z.pos - σ.x.pos)
  | Φ, .contra a b c =>
    match Φ[a]?, Φ[b]? with
    | some fa, some fb => clash Γ fa fb c
    | _, _ => false

/-! ## Families of hypotheses, covers -/

/-- The hypotheses on the table, for the eight families of starts. `S` is the
start of the flight and `C` the coordinate that some hypotheses name. -/
def facts (fam : ℕ) (C : Aff) : List Fact :=
  let one := Aff.const 1
  let half := Aff.const (1 / 2)
  let bad : List Fact := [.ent true one .FH, .ent false one .FS]
  let reach : List Fact := [.ent true half .FO, .ent false half .FO]
  match fam with
  | 0 => [.nt false one .FH, .nt false one .FS]
  | 1 => [.nt true one .FH, .nt true one .FS, .ent false one .FS]
  | 2 => [.ent false one .FH]
  | 3 => .nt false half .FO :: bad
  | 4 => .nt true half .FO :: .ent false half .FO :: bad
  | 5 => [.nt false C .FO, .nt false C .FH, .nt false C .FS] ++ reach ++ bad
  | 6 => [.nt true C .FO, .nt true C .FH, .nt true C .FS] ++ reach ++ bad
  | _ => [.nt false C .FS, .pos true, .pos false] ++ reach ++ bad

/-- A cover of a region: a tree, or a cut along the zero set of a form, with a
cover of the part where the form is positive, of the part where it vanishes,
and of the part where it is negative. -/
inductive Cover
  | leaf (t : Tree)
  | cut (f : Aff) (p z n : Cover)

def nonConst (Γ : List Aff) : List Aff := Γ.filter (fun g => !g.isConst)

def checkCover (fam : ℕ) : Aff → Aff → List Aff → Cover → Bool
  | S, C, Γ, .leaf t => checkTree Γ S (facts fam C) t
  | S, C, Γ, .cut f p z n =>
    checkCover fam S C (Γ ++ [f]) p && checkCover fam S C (Γ ++ [-f]) n &&
      (if f.b ≠ 0 then
        let rep : Aff := ⟨-f.k / f.b, -f.a / f.b, 0⟩
        checkCover fam (Aff.substB rep S) (Aff.substB rep C)
          (nonConst (Γ.map (Aff.substB rep))) z
      else if f.a ≠ 0 then
        let rep : Aff := ⟨-f.k / f.a, 0, 0⟩
        checkCover fam (Aff.substA rep S) (Aff.substA rep C)
          (nonConst (Γ.map (Aff.substA rep))) z
      else false)

end FG

end RegularLights
