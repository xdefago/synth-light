import Mathlib

/-!
# The model

Two robots on the real line, two colours, regular lights, ASYNC scheduling.
This file transcribes Section 2 of `paper/two-colour-impossibility.tex`, with
one change: the algorithm is **arbitrary** instead of a table of
`Stay`/`ToHalf`/`ToOther` rules.

## Algorithms

A robot that Looks observes the other robot's position and colour, and knows
its own position and colour. Robots are disoriented: positions are expressed in
a local frame `z ↦ s * z + t` (with `s ≠ 0`, so any unit and either
orientation) that the adversary chooses afresh at every Look. An algorithm is
*any* function from what the robot sees in its frame — its own colour, the
colour it reads, its own coordinate and the other's coordinate — to its next
colour and its destination, again in that frame. No continuity, computability
or symmetry is assumed. In particular the algorithm can tell whether the two
robots are co-located, and when they are, it can move anywhere.

## Events

Each robot repeats `Look`, `BeginWrite`, `EndWrite`, `BeginMove`, `EndMove`.
A Look fixes the next colour and the destination. Between `BeginWrite` and
`EndWrite` the light is being written: a Look taken then may read either the
old or the new colour (regular lights). `EndWrite` publishes the colour, before
the robot moves. Between `BeginMove` and `EndMove` the robot is in flight, and
a Look may see it anywhere on its path. `BeginMove` fixes where the robot will
land: anywhere on the segment towards its destination, at distance at least
`min δ (distance to the destination)` (non-rigid motion with parameter `δ`).
-/

namespace RegularLights

noncomputable section

/-- The two colours. -/
abbrev Colour := Bool

/-- The event a robot will perform next. `look` means idle. -/
inductive Phase
  | look | bw | ew | bm | em
  deriving DecidableEq, Repr

/-- A robot state, as in Definition 1 of the note. -/
structure Robot where
  pos : ℝ
  col : Colour
  phase : Phase
  ncol : Colour
  dest : ℝ
  land : ℝ

/-- A configuration: the states of robots `0` and `1`. -/
abbrev Config := Fin 2 → Robot

/-- The other robot. -/
def other (i : Fin 2) : Fin 2 := 1 - i

/-- An arbitrary two-colour algorithm. Its arguments are the robot's own colour,
the colour it reads off the other robot, its own coordinate and the other
robot's coordinate in its local frame. It returns the next colour and the
destination in the same local frame. -/
def Algorithm := Colour → Colour → ℝ → ℝ → Colour × ℝ

/-- Regular lights: the colours a Look may read off robot `o`. Inside the write
window (`o` has performed `BeginWrite` but not `EndWrite`) either the old or the
new colour; otherwise the current colour. -/
def ReadableCol (o : Robot) (γ : Colour) : Prop :=
  γ = o.col ∨ (o.phase = .ew ∧ γ = o.ncol)

/-- The positions at which a Look may see robot `o`: its position, or, while it
is in flight (between `BeginMove` and `EndMove`), any point of its path. -/
def ReadablePos (o : Robot) (p : ℝ) : Prop :=
  p = o.pos ∨ (o.phase = .em ∧ min o.pos o.land ≤ p ∧ p ≤ max o.pos o.land)

/-- Events, with the choices the adversary makes in them. In `look γ p s t` the
robot reads colour `γ` and position `p`, and its local frame is
`z ↦ s * z + t`. In `bm ℓ` the robot will land at `ℓ`. -/
inductive Event
  | look (γ : Colour) (p s t : ℝ)
  | bw
  | ew
  | bm (ℓ : ℝ)
  | em

/-- When robot `i` may perform event `e` in configuration `c`. -/
def Enabled (δ : ℝ) (c : Config) (i : Fin 2) : Event → Prop
  | .look γ p s _ =>
      (c i).phase = .look ∧ ReadableCol (c (other i)) γ ∧
        ReadablePos (c (other i)) p ∧ s ≠ 0
  | .bw => (c i).phase = .bw
  | .ew => (c i).phase = .ew
  | .bm ℓ =>
      (c i).phase = .bm ∧ min (c i).pos (c i).dest ≤ ℓ ∧ ℓ ≤ max (c i).pos (c i).dest ∧
        min δ |(c i).dest - (c i).pos| ≤ |ℓ - (c i).pos|
  | .em => (c i).phase = .em

/-- The effect of an event on the robot performing it. At a Look the snapshot
is translated into the local frame, the algorithm is applied, and the
destination it returns is translated back. -/
def Robot.after (A : Algorithm) (r : Robot) : Event → Robot
  | .look γ p s t =>
      { r with
        ncol := (A r.col γ ((r.pos - t) / s) ((p - t) / s)).1
        dest := s * (A r.col γ ((r.pos - t) / s) ((p - t) / s)).2 + t
        phase := .bw }
  | .bw => { r with phase := .ew }
  | .ew => { r with col := r.ncol, phase := .bm }
  | .bm ℓ => { r with land := ℓ, phase := .em }
  | .em => { r with pos := r.land, phase := .look }

/-- The configuration after robot `i` performs `e`. -/
def exec (A : Algorithm) (c : Config) (i : Fin 2) (e : Event) : Config :=
  Function.update c i ((c i).after A e)

/-- The transition relation. -/
def Step (δ : ℝ) (A : Algorithm) (c : Config) (i : Fin 2) (e : Event) (c' : Config) : Prop :=
  Enabled δ c i e ∧ c' = exec A c i e

/-- Robot `r` owes no move away from `p`: it is idle, or its pending
destination (its landing point once in flight) is `p`. -/
def Settled (r : Robot) (p : ℝ) : Prop :=
  match r.phase with
  | .look => True
  | .em => r.land = p
  | _ => r.dest = p

/-- Rendezvous: both robots at one point, and neither owes a move away from it.
Robots that pass through each other, or stand together while one still owes a
move, are not gathered. -/
def Gathered (c : Config) : Prop :=
  (c 0).pos = (c 1).pos ∧ Settled (c 0) (c 0).pos ∧ Settled (c 1) (c 0).pos

/-- Initial configurations: both robots idle at distinct points, with no
pending write or move. The colours are arbitrary. -/
def Initial (c : Config) : Prop :=
  (∀ i, (c i).phase = .look ∧ (c i).ncol = (c i).col ∧ (c i).dest = (c i).pos ∧
      (c i).land = (c i).pos) ∧
    (c 0).pos ≠ (c 1).pos

/-- An infinite execution. -/
structure Execution (δ : ℝ) (A : Algorithm) where
  cfg : ℕ → Config
  rob : ℕ → Fin 2
  ev : ℕ → Event
  step : ∀ n, Step δ A (cfg n) (rob n) (ev n) (cfg (n + 1))

/-- Fairness: each robot performs infinitely many `EndMove` events, i.e.
completes infinitely many cycles. -/
def Execution.Fair {δ : ℝ} {A : Algorithm} (E : Execution δ A) : Prop :=
  ∀ i N, ∃ n ≥ N, E.rob n = i ∧ E.ev n = .em

/-- `A` solves rendezvous: every fair execution from an initial configuration
reaches a gathered configuration. -/
def SolvesRendezvous (δ : ℝ) (A : Algorithm) : Prop :=
  ∀ E : Execution δ A, Initial (E.cfg 0) → E.Fair → ∃ n, Gathered (E.cfg n)

end

end RegularLights
