module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import Elf.X64.Sym.Cfg.Call2

/-!
# The merge's edges in `segments::run` (x86-64): the ghosts of an edge, guessed

An edge's check (`edgeOk2`, `callOk2`) takes the ghosts `σ` of its target cut over the source's
environment. `autoσ B S p` guesses them from the leaf's state `S`: a target register or vector
lane that is a cut's own ghost (from `45` on) is the leaf's value there; the base of a region new
at the edge (from `p` on) is its alias's value, less the alias's offset. The guess is only a
helper to write the literal `σ` of each check; the check decides whether it is right.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge.Edge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `s` with each ghost `j` replaced by `sv σ j`. -/
def substG (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => sv σ j
  | .bin op w a b => .bin op w (substG σ a) (substG σ b)
  | .un op w a => .un op w (substG σ a)
  | s => s

/-- The target's own register ghosts, as the leaf has the registers. -/
def regSigma (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.regs.filterMap fun q => match q.2, S.reg q.1 with
    | .var j, some e => if 45 ≤ j then some (j, e) else none
    | _, _ => none

/-- The target's own vector lane ghosts, as the leaf has the vector registers. -/
def vregSigma (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.vregs.flatMap fun q => match S.vreg q.1 with
    | some ls' => (List.range q.2.length).filterMap fun i => match q.2.getD i (.lit 0) with
      | .var j => if 45 ≤ j then some (j, vlaneAt ls' i) else none
      | _ => none
    | none => []

/-- The target's own word ghosts, as the leaf has the words (the same region index, offset and
size: the regions below `p` are the source's). -/
def wordSigma (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.words.filterMap fun w => match w.v with
    | .var j => if 45 ≤ j then
        ((S.mem ++ S.known).find? fun w' => w'.r == w.r && w'.off == w.off && w'.n == w.n).map
          fun w' => (j, w'.v)
      else none
    | _ => none

/-- The bases of the target's regions from `p` on, from their aliases. -/
def baseSigma (σ : List (Nat × Sym)) (B : Cut2) (p : Nat) : List (Nat × Sym) :=
  (List.range B.rs.length).filterMap fun r => if r < p then none else
    match B.rs[r]?, B.aliases.find? (·.2.1 == r) with
    | some (v, _), some (s, _, o) =>
      let s' := substG σ s
      some (v, if o = 0 then s' else if 0 < o then .bin .sub .W64 s' (.lit o.toNat)
        else .bin .add .W64 s' (.lit (-o).toNat))
    | _, _ => none

/-- The guessed ghosts of an edge to `B` from a leaf `S`, regions from `p` new. -/
def autoσ (B : Cut2) (S : SState) (p : Nat) : List (Nat × Sym) :=
  let σ := wordSigma B S ++ regSigma B S ++ vregSigma B S
  σ ++ baseSigma σ B p

/-- The ranges a leaf writes: the writable regions, and whole each window (from `13`) it writes. -/
def autoLim (A : Cut2) (S : SState) : List (Nat × Nat × Nat) :=
  Serial.writable ++ ((List.range A.rs.length).filter fun r =>
    decide (13 ≤ r) && S.mem.any (·.r == r)).map fun r => (r, 0, sizeAt A.toCut r)

/-- Which parts of `edgeOk2 σ A B p S lim` fail, for a failed check's repair. -/
def diag (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : String :=
  let regs := B.regs.filter fun q => !regOk σ [] A.toCut B.toCut S q
  let vregs := B.vregs.filter fun q => !vregOk σ [] A.toCut B.toCut S q
  let words := B.words.filter fun w => !wordOk σ [] A.toCut B.toCut S w
  s!"σ := {reprStr σ}\n  lim := {reprStr lim}\n  bad regs {reprStr (regs.map fun q =>
    (q.1, q.2, S.reg q.1, tsub σ [] A.toCut B.toCut q.2))}\n  bad vregs {reprStr (vregs.map (·.1))}\n" ++
  s!"  bad words {reprStr (words.map fun w => (w.r, w.off, w.n))}\n" ++
  s!"  inherits {inherits σ [] A.toCut B.toCut p} roOk {roOk σ [] A.toCut B.toCut p} " ++
  s!"within {writesWithin S lim} born {bornOk σ [] A B p} labels {labelsOk σ [] A B} " ++
  s!"edgeOk2 {edgeOk2 σ A B p S lim} covered {(A.dirty ++ lim).all (covered σ [] A B)}"

/-- `diag` for a call leaf: `callOk2`'s parts. -/
def diagCall (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2) (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat)) : String :=
  let ex := exOf res resM
  let regs := B.regs.filter fun q => !cregOk2 σ res ex A.toCut B.toCut S q
  let words := B.words.filter fun w => !cwordOk2 σ res resM A.toCut B.toCut S clim [] p w
  s!"σ := {reprStr σ}\n  bad regs {reprStr (regs.map fun q => (q.1, q.2, S.reg q.1))}\n" ++
  s!"  bad words {reprStr (words.map fun w => (w.r, w.off, w.n))}\n" ++
  s!"  inherits {inherits σ ex A.toCut B.toCut p} roOk {roOk σ ex A.toCut B.toCut p} " ++
  s!"within {writesWithin S lim} born {bornOk σ ex A B p} labels {labelsOk σ ex A B} " ++
  s!"newDirty {newDirty B p} newRw {newRw B p} callOk2 {callOk2 σ res resM A B p S lim clim []}"

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge.Edge
