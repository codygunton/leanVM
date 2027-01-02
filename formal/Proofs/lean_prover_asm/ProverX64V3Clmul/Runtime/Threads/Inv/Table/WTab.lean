import ProverX64V3Clmul.Runtime.Threads.Inv.Cls
import ProverX64V3Clmul.Runtime.Way

/-!
# The workers' loop as decided tables (`Classified.ev` over `W`, the trial of the review's cut)

`Inv/Cls.lean` reads a place of the loop through `lk` (its kind) and `PlaceFact`. Here the rest of what
`Classified.ev` needs at each directive of the loop is a table, checked by `decide +kernel`:

- `ux`: the place facts `PlaceFact` lacks (`Atom`): U4's (RSI the array's length at 70 and 96, CF at 71 and 97,
  RAX or RCX the array's pointer at 73-75 and 99-102, RDX or RSI the slot's offset `[rsp+56]` at 75 and 102), the
  flags every pick of a phase by a branch reads (ZF is `R12 = R13` at 53, 65, 105, 193, 209) and CF, ZF clear at 82
  (`CURRENT` above 2). `ux_steady`: a directive of no step reads as the next one, as `lk_steady`.
- `Fl`, `LK.regs`, `LK.fls`, `Atom.regs`, `Atom.fls`: the registers and flags a place's facts, phase and remembered
  generation read (their footprint).
- `known`, `evalB`: the flags a place's facts fix, and a branch's condition under them.
- `keepOk J`: the directive `J` is register-only (the symbolic executor steps it from `init []`, no memory), each exit
  goes to a place of the loop whose facts are those of `J` or weaker (`LK.weak`) and whose footprint the step keeps,
  or is ruled out by a flag the facts of `J` fix.
- `ruleOkU ux J` (**the U4 rule**): every branch from a place at a phase to a place at none is ruled out by a flag
  the facts of `J` fix. `rule_ok` checks it at every directive of the loop; the two `example`s show it fails when a
  fact is missing.
- `wSpec`: the directives at a phase that are not `keepOk`, each with its kind (`Why`): `special_ok` checks that the
  list is exactly those.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.DispKit

/-- **A place fact that `PlaceFact` lacks**, of a state of the loop (`Atom.holds`). -/
inductive Atom where
  /-- ZF is `R12 = R13` (after `cmp %r13, %r12`). -/
  | zfEq
  /-- RSI is the array's length (after its load). -/
  | rsiLen
  /-- CF set: the worker's number is below the length (after `cmp %rsi, 8(%rsp)`). -/
  | cf
  /-- RAX is the array's pointer. -/
  | raxWp
  /-- RCX is the array's pointer. -/
  | rcxWp
  /-- RDX is the frame word `[rsp+56]` (three times the worker's number). -/
  | rdxF56
  /-- RSI is the frame word `[rsp+56]`. -/
  | rsiF56
  /-- RAX is the frame word `[rsp+16]` (`CURRENT`'s address). -/
  | raxF16
  /-- CF and ZF clear (after `cmp $2, %r12`, `CURRENT` above 2). -/
  | above
  deriving DecidableEq

/-- **The place facts a directive of the loop adds to `PlaceFact`.** -/
def ux (j : Nat) : List Atom :=
  if j = 53 ∨ j = 65 ∨ j = 105 ∨ j = 193 ∨ j = 209 then [.zfEq]
  else if j = 70 ∨ j = 96 then [.rsiLen] else if j = 71 ∨ j = 97 then [.cf]
  else if j = 73 ∨ j = 74 then [.raxWp] else if j = 75 then [.raxWp, .rdxF56]
  else if j = 99 ∨ j = 100 ∨ j = 101 then [.rcxWp] else if j = 102 then [.rcxWp, .rsiF56]
  else if j = 80 then [.raxF16] else if j = 82 then [.above] else []

/-- **A directive of the loop with no step has the place facts of the next.** -/
theorem ux_steady : ∀ j < wCode.length, instrAt wCode j = false → ux j = ux (j + 1) := by
  decide +kernel

/-- The flags the facts read. -/
inductive Fl where
  | cf | zf | sf
  deriving DecidableEq

/-- A flag's symbol in `init`. -/
def Fl.sym : Fl → SBool
  | .cf => .flagCF | .zf => .flagZF | .sf => .flagSF

/-- A flag of a symbolic state. -/
def Fl.of (S : SState) : Fl → Option SBool
  | .cf => S.flags.cf | .zf => S.flags.zf | .sf => S.flags.sf

/-- The registers a place of kind `k` reads: `LoopOk`'s, R12 and R13 (the phase, the remembered generation) and
those of its `PlaceFact` (the park's futex arguments from the stage that sets each). -/
def LK.regs (k : LK) : List Reg64 :=
  [.r12, .r13, .r14, .r15, .rbx, .rbp, .rsp] ++ match k with
    | .park n => (if 4 ≤ n then [.r8] else []) ++ (if 7 ≤ n then [.rdi] else []) ++
        (if 8 ≤ n then [.rsi] else []) ++ (if 9 ≤ n then [.rdx] else [])
    | .gatedS | .gatedA | .gatedJ => [.rax, .rcx]
    | _ => []

/-- The flags a place of kind `k` reads. -/
def LK.fls : LK → List Fl
  | .park k => if k = 3 ∨ k = 4 then [.zf] else []
  | .idleZ | .idleRZ | .gatedT => [.zf]
  | .gatedS => [.sf]
  | _ => []

/-- The registers an atom reads. -/
def Atom.regs : Atom → List Reg64
  | .zfEq => [.r12, .r13] | .rsiLen => [.rsi] | .cf | .above => [] | .raxWp => [.rax] | .rcxWp => [.rcx]
  | .rdxF56 => [.rdx, .rsp] | .rsiF56 => [.rsi, .rsp] | .raxF16 => [.rax, .rsp]

/-- The flags an atom reads. -/
def Atom.fls : Atom → List Fl
  | .zfEq => [.zf] | .cf => [.cf] | .above => [.cf, .zf] | _ => []

/-- The kinds read through their facts. -/
def LK.isF : LK → Bool
  | .start | .none | .stopIS => false
  | _ => true

/-- **The place facts of `k` give those of `k'`**, the same phase and remembered generation (`facts_weak`). -/
def LK.weak : LK → LK → Bool
  | .idleRZ, .idleR => true
  | .idleH, .park b => b == 0
  | .park a, .park b => b ≤ a && b ≤ 2
  | _, _ => false

/-- The flags the facts of a place fix. -/
def known (k : LK) (as : List Atom) : Fl → Option Bool
  | .cf => if .cf ∈ as then some true else if .above ∈ as then some false else none
  | .zf => if .above ∈ as then some false else match k with
    | .idleZ | .idleRZ => some false
    | .park 3 | .park 4 => some true
    | _ => none
  | .sf => none

/-- A branch's condition under the known flags (`fuel` bounds the depth). -/
def evalB (kn : Fl → Option Bool) : Nat → SBool → Option Bool
  | 0, _ => none
  | _ + 1, .lit b => some b
  | n + 1, .not b => (evalB kn n b).map (!·)
  | n + 1, .or a b => match evalB kn n a, evalB kn n b with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | n + 1, .and a b => match evalB kn n a, evalB kn n b with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | _ + 1, .flagCF => kn .cf
  | _ + 1, .flagZF => kn .zf
  | _ + 1, .flagSF => kn .sf
  | _, _ => none

/-- The condition `c` at directive `J`, under the flags its facts fix. -/
def condAt (J : Nat) (c : SBool) : Option Bool := evalB (known (lk J) (ux J)) 4 c

/-- The directive of the loop's label `l`. -/
def labelIdx (l : Label) : Option Nat := wCode.findIdx? fun
  | .label l' => l' == l
  | _ => false

/-- **A branch on ZF picks the phase** (`z` the value of ZF on the edge): after a load of the generation `R12 = R13`
(ZF, `zfEq`) keeps the worker idle and `R12 ≠ R13` makes it gated; after the join's `lock cmpxchg` ZF is the join. -/
def LK.weakZ : LK → LK → Bool → Bool
  | .idleG, .idle, true | .idleGR, .idleR, true | .idleG, .gated, false | .idleGR, .gated, false => true
  | .gatedT, .take, true | .gatedT, .gated, false => true
  | _, _, _ => false

/-- The value of ZF on the edge where the branch's condition `c` is `b`. -/
def zfOn (c : SBool) (b : Bool) : Option Bool :=
  match c with
  | .flagZF => some b
  | .not .flagZF => some !b
  | _ => none

/-- **An edge from `J` to `J'` keeps the facts**: `J'` is in the loop, of the same kind as `J`, a weaker one, or the
kind a branch on ZF picks (ZF `z` on the edge, read by the facts of `J`). -/
def edgeOk (J J' : Nat) (z : Option Bool) : Bool :=
  decide (J' < wCode.length) && (lk J' == lk J || LK.weak (lk J) (lk J') || match z with
    | some v => LK.weakZ (lk J) (lk J') v && (lk J == .gatedT || .zfEq ∈ ux J)
    | none => false)

/-- **The step `S'` sets the atom** (after `cmp %r13, %r12`, ZF is `R12 = R13`). -/
def estab (S' : SState) : Atom → Bool
  | .zfEq => S'.flags.zf == some (.cmp .eq .W64 (.reg .r12) (.reg .r13)) && S'.reg .r12 == some (.reg .r12) &&
      S'.reg .r13 == some (.reg .r13)
  | _ => false

/-- **The step `S'` from `J` keeps the footprint of the place `J'`**: no memory written, the registers and flags
its facts read as they were, each atom of `J'` one of `J`'s whose footprint it keeps or one it sets. -/
def keepS (J : Nat) (S' : SState) (J' : Nat) : Bool :=
  S'.mem.isEmpty && (lk J').regs.all (fun r ↦ S'.reg r == some (.reg r)) &&
    (lk J').fls.all (fun f ↦ f.of S' == some f.sym) &&
    (ux J').all fun a ↦ (a ∈ ux J && a.regs.all (fun r ↦ S'.reg r == some (.reg r)) &&
      a.fls.all (fun f ↦ f.of S' == some f.sym)) || estab S' a

/-- One exit of `J` to `J'` keeps. -/
def exitOk (J : Nat) (S' : SState) (J' : Nat) (z : Option Bool) : Bool := edgeOk J J' z && keepS J S' J'

/-- **The directive `J` of the loop keeps its place's facts**: register-only, each exit to a place of no more facts
(or the one a branch on ZF picks) whose footprint it keeps, or ruled out by the flags the facts of `J` fix. -/
def keepOk (J : Nat) : Bool :=
  (lk J).isF && match opAt wCode J (init []) with
    | some (S', .fall) => exitOk J S' (J + 1) none
    | some (S', .jump l) => match labelIdx l with
      | some J' => exitOk J S' J' none
      | none => false
    | some (S', .cond c l) => match labelIdx l with
      | some J' => (condAt J c == some false || exitOk J S' J' (zfOn c true)) &&
          (condAt J c == some true || exitOk J S' (J + 1) (zfOn c false))
      | none => false
    | _ => false

/-- A place at a phase: not in the start (the start ghost's) and not at none (no obligation). -/
def LK.ph : LK → Bool
  | .start | .none => false
  | _ => true

/-- **The U4 rule** at `J`, the atoms `u`: a branch from a place at a phase to a place at none is ruled out by a
flag the facts of `J` fix. -/
def ruleOkU (u : Nat → List Atom) (J : Nat) : Bool :=
  !(lk J).ph || match wCode[J]? with
    | some (.instr (.regular .W64 _ (.jcc cc l))) => match labelIdx l, condSym cc (init []).flags with
      | some J', some c =>
        let v := evalB (known (lk J) (u J)) 4 c
        ((lk J').ph || v == some false) && ((lk (J + 1)).ph || v == some true)
      | _, _ => false
    | _ => true

/-- **Every branch of the loop from a phase to none is ruled out by a named place fact.** -/
theorem rule_ok : ∀ J < wCode.length, ruleOkU ux J = true := by decide +kernel

/-- Without a fact the rule fails: U4's CF at 71 (the `jae` to the bounds' panic), `above` at 82 (the `jbe` to
`Thread::new`'s path). -/
example : ruleOkU (fun j ↦ if j = 71 then [] else ux j) 71 = false := by decide +kernel
example : ruleOkU (fun j ↦ if j = 82 then [] else ux j) 82 = false := by decide +kernel

/-- Why a directive at a phase is not `keepOk`: it establishes a fact (`est`), picks the phase by a branch (`pick`),
loads or stores memory, is a locked or exchanging step, a call, or has no step (`ud2`). -/
inductive Why where
  | est | pick | load | store | lock | xchg | call | ud2
  deriving DecidableEq

/-- **The special cases**, by directive. -/
def wSpec : List (Nat × Why) :=
  [(57, .store), (63, .load), (69, .load), (70, .load), (72, .load), (74, .load), (75, .xchg), (76, .load),
   (79, .load), (80, .load), (81, .est), (83, .lock), (84, .pick), (85, .est), (86, .lock), (89, .lock), (90, .load),
   (95, .load), (96, .load), (98, .load), (101, .load), (102, .xchg), (103, .load), (148, .est), (154, .lock),
   (157, .store), (160, .load), (163, .load), (164, .est), (165, .est), (166, .store), (167, .est), (168, .est),
   (169, .est), (173, .call), (176, .call), (177, .load), (190, .est), (191, .load), (195, .load), (198, .est),
   (199, .pick), (200, .est), (201, .lock), (204, .call), (205, .lock), (206, .est), (207, .load), (283, .ud2)]

/-- **The special cases are exactly the directives at a phase that do not keep.** -/
theorem special_ok : ∀ J < wCode.length, instrAt wCode J = true → (lk J).ph = true →
    (keepOk J = true ↔ (wSpec.lookup J).isNone) := by
  decide +kernel

end ProverAsm.Threads.Inv
