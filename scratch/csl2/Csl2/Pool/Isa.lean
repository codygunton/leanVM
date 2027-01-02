import Csl2.Run

/-!
# CSL trial 2, step 2: one opening of the pool on OUR machine

An instance of our `Arch` (`Run.lean`, verbatim): a small x86-like instruction set whose entries are the x86
instance's `Ent` with `Ent.Pass`, verbatim (plain and streaming stores, `sfence` markers), the locked instructions
(`lock xadd`, `lock cmpxchg`, `lock or`) draining (`direct`). The program is one site's opening against ONE worker:

- thread 0, the dispatcher (`dprog`): the opening's three plain stores (counter `0`, `exited` `0`, the entry word `0`,
  open with no join), `lock inc` of the generation, `lock xadd` of the counter (the claim, if it gets `0`), the
  claim's code, `lock or` of the entry word's closed bit (the joins `j` in R1), a spin on `exited` until it is `j`,
  `out`;
- thread 1, the worker (`wprog`): a spin on the entry word until it is open, the join by `lock cmpxchg` (joins plus
  one), `lock xadd` of the counter (the claim, if it gets `0`), the claim's code, `lock inc` of `exited`, gone.

The claim is GIVEN: its steps (`Site.step`, at the places `c0 ≤ pc < c1`) read only its bytes `rd ∪ wr` and write
only `wr` (`Site.Ok`), and its sequential run, on a memory with `Pre`, ends in `Post` (`Triple`). Its entries may be
streaming stores, unfenced.
-/

namespace Csl2.Pool

open ProverAsm.Threads

abbrev Addr := BitVec 64
abbrev Mem := Addr → Option UInt8

/-- The x86 instance's entry (`X64.Ent`), verbatim. -/
structure Ent where
  bytes : List (Addr × Option UInt8)
  nt : Bool
  fence : Bool
  deriving DecidableEq

/-- `X64.Ent.Pass`, verbatim. -/
def Ent.Pass (a e : Ent) : Prop :=
  a.fence = false ∧ (e.fence = false ∨ e.nt = true) ∧ (a.nt = true ∨ e.nt = true) ∧
    ∀ x ∈ a.bytes, ∀ y ∈ e.bytes, x.1 ≠ y.1

def put (m : Mem) (x : Addr × Option UInt8) : Mem := fun q => if q = x.1 then x.2 else m q

/-- `X64.Ent.apply`, on a memory that is a function. -/
def Ent.apply (m : Mem) (e : Ent) : Mem := e.bytes.foldl put m

/-- The byte at `a` (`0` where there is none). -/
def get (m : Mem) (a : Addr) : UInt8 := (m a).getD 0

abbrev Regs := Nat → UInt8

def setR (r : Regs) (k : Nat) (v : UInt8) : Regs := fun j => if j = k then v else r j

inductive Instr where
  /-- a plain one-byte store of `v` -/
  | st (a : Addr) (v : UInt8)
  | ld (k : Nat) (a : Addr)
  /-- `lock xadd`: Rk the old byte, the byte plus `v` -/
  | lxadd (k : Nat) (a : Addr) (v : UInt8)
  /-- `lock cmpxchg`: where the byte is Re it takes Rn and Rz is 1; else Re takes the byte and Rz is 0 -/
  | lcas (a : Addr) (e n z : Nat)
  /-- `lock or`: Rk the old byte, the byte or `v` -/
  | lor (k : Nat) (a : Addr) (v : UInt8)
  | op (k : Nat) (f : Regs → UInt8)
  | br (c : Regs → Bool) (t : Nat)
  /-- a step of the claim -/
  | cl
  | halt

/-- A thread: which program (`true`: the worker's), its place, its registers. -/
structure TL where
  w : Bool
  pc : Nat
  r : Regs

/-- **One site**: the pool's four words, the claim's places `[c0, c1)`, its bytes `rd` (read) and `wr` (written),
its steps, its pre- and postcondition. -/
structure Site where
  ctr : Addr
  exi : Addr
  ent : Addr
  gen : Addr
  c0 : Nat
  c1 : Nat
  rd : Addr → Prop
  wr : Addr → Prop
  step : Nat → Regs → Mem → Nat × Regs × List Ent
  Pre : Mem → Prop
  Post : Mem → Prop

variable (S : Site)

/-- The claim's bytes. -/
def Site.X (a : Addr) : Prop := S.rd a ∨ S.wr a

/-- **The dispatcher's places below 20**: the opening's tail, the claim, the close and the wait; `out` is place 9. -/
def dlo : Nat → Instr
  | 0 => .st S.ctr 0
  | 1 => .st S.exi 0
  | 2 => .st S.ent 0
  | 3 => .lxadd 7 S.gen 1
  | 4 => .lxadd 0 S.ctr 1
  | 5 => .br (fun r => r 0 == 0) S.c0
  | 6 => .lor 1 S.ent 0x80
  | 7 => .ld 2 S.exi
  | 8 => .br (fun r => r 2 != (r 1 &&& 0x7f)) 7
  | _ => .halt

/-- The dispatcher's program, the claim's code at its places. -/
def dprog (pc : Nat) : Instr :=
  if S.c0 ≤ pc ∧ pc < S.c1 then .cl else if pc = S.c1 then .br (fun _ => true) 6 else dlo S pc

/-- **The worker's places below 20**: the spin on the entry word, the join, the claim, the exit; gone at place 8. -/
def wlo : Nat → Instr
  | 0 => .ld 0 S.ent
  | 1 => .br (fun r => (r 0 &&& 0x80) != 0) 0
  | 2 => .op 1 (fun r => r 0 + 1)
  | 3 => .lcas S.ent 0 1 2
  | 4 => .br (fun r => r 2 == 0) 0
  | 5 => .lxadd 3 S.ctr 1
  | 6 => .br (fun r => r 3 == 0) S.c0
  | 7 => .lxadd 4 S.exi 1
  | _ => .halt

/-- The worker's program, the claim's code at its places. -/
def wprog (pc : Nat) : Instr :=
  if S.c0 ≤ pc ∧ pc < S.c1 then .cl else if pc = S.c1 then .br (fun _ => true) 7 else wlo S pc

def prog (w : Bool) : Nat → Instr := if w then wprog S else dprog S

/-- One thread step: its next state and the entries it writes, in order. -/
def next (l : TL) (m : Mem) : TL × List Ent :=
  match prog S l.w l.pc with
  | .st a v => (⟨l.w, l.pc + 1, l.r⟩, [⟨[(a, some v)], false, false⟩])
  | .ld k a => (⟨l.w, l.pc + 1, setR l.r k (get m a)⟩, [])
  | .lxadd k a v => (⟨l.w, l.pc + 1, setR l.r k (get m a)⟩, [⟨[(a, some (get m a + v))], false, false⟩])
  | .lcas a e n z =>
      if get m a = l.r e then (⟨l.w, l.pc + 1, setR l.r z 1⟩, [⟨[(a, some (l.r n))], false, false⟩])
      else (⟨l.w, l.pc + 1, setR (setR l.r e (get m a)) z 0⟩, [])
  | .lor k a v => (⟨l.w, l.pc + 1, setR l.r k (get m a)⟩, [⟨[(a, some (get m a ||| v))], false, false⟩])
  | .op k f => (⟨l.w, l.pc + 1, setR l.r k (f l.r)⟩, [])
  | .br c t => (⟨l.w, if c l.r then t else l.pc + 1, l.r⟩, [])
  | .cl => let x := S.step l.pc l.r m; (⟨l.w, x.1, x.2.1⟩, x.2.2)
  | .halt => (l, [])

def Instr.locked : Instr → Bool
  | .lxadd .. | .lcas .. | .lor .. => true
  | _ => false

def Instr.isHalt : Instr → Bool
  | .halt => true
  | _ => false

/-- **The machine**: our `Arch`, with x86's entries and `pass`; the locked instructions drain. -/
def arch : Arch TL Mem Ent Unit where
  apply := Ent.apply
  pass := Ent.Pass
  step _ g s P := (prog S s.1.w s.1.pc).isHalt = false ∧ P g (next S s.1 s.2)
  ready _ _ := True
  direct l := (prog S l.w l.pc).locked = true
  wait _ := none
  wake _ := none
  word _ _ := 0
  spawn _ _ _ _ _ _ := False
  now _ _ _ := false
  gives _ _ _ := False

/-! ## The claim, given -/

/-- `m` and `m'` agree on the bytes `X`. -/
def Agree (X : Addr → Prop) (m m' : Mem) : Prop := ∀ a, X a → m a = m' a

/-- The claim's sequential run from `x` to `y`, its writes reaching memory at once. -/
inductive SeqRun : Nat × Regs × Mem → Nat × Regs × Mem → Prop
  | refl (x : Nat × Regs × Mem) : SeqRun x x
  | step {pc : Nat} {r : Regs} {m : Mem} {y : Nat × Regs × Mem} : S.c0 ≤ pc → pc < S.c1 →
      SeqRun (let x := S.step pc r m; (x.1, x.2.1, x.2.2.foldl Ent.apply m)) y → SeqRun (pc, r, m) y

/-- **The claim's triple** (the given): its sequential run from its entry, on a memory with `Pre`, ends, when it
reaches `c1`, in `Post`. -/
def Triple : Prop := ∀ r m, S.Pre m → ∀ r' m', SeqRun S (S.c0, r, m) (S.c1, r', m') → S.Post m'

/-- Two entries name no common byte. -/
def Disj (e e' : Ent) : Prop := ∀ x ∈ e.bytes, ∀ y ∈ e'.bytes, x.1 ≠ y.1

/-- **What the site gives**: the places and the words apart; the claim confined (reads only `X`, writes only `wr`,
its entries of one step on distinct bytes, it stays in its places) and its triple; `Pre` and `Post` are of `X`. -/
structure Site.Ok : Prop where
  c0 : 20 ≤ S.c0
  c01 : S.c0 < S.c1
  ce : S.ctr ≠ S.exi
  cn : S.ctr ≠ S.ent
  en : S.exi ≠ S.ent
  gc : S.gen ≠ S.ctr
  ge : S.gen ≠ S.exi
  gn : S.gen ≠ S.ent
  apart : ∀ a, S.X a → a ≠ S.ctr ∧ a ≠ S.exi ∧ a ≠ S.ent ∧ a ≠ S.gen
  reads : ∀ pc r m m', Agree S.X m m' → S.step pc r m = S.step pc r m'
  writes : ∀ pc r m, ∀ e ∈ (S.step pc r m).2.2, ∀ x ∈ e.bytes, S.wr x.1
  disj : ∀ pc r m, (S.step pc r m).2.2.Pairwise Disj
  stays : ∀ pc r m, S.c0 ≤ pc → pc < S.c1 → S.c0 ≤ (S.step pc r m).1 ∧ (S.step pc r m).1 ≤ S.c1
  preX : ∀ m m', Agree S.X m m' → S.Pre m → S.Pre m'
  postX : ∀ m m', Agree S.X m m' → S.Post m → S.Post m'
  triple : Triple S

/-! ## The statement -/

/-- A streaming store not yet fenced (not marked `fence`). -/
def Unf (a : Ent) : Prop := a.nt = true ∧ a.fence = false

/-- An `sfence` marker: nothing passes it, it passes nothing (`Ent.Pass`). -/
def Marker (f : Ent) : Prop := f.fence = true ∧ f.nt = false

/-- Some group holds a marker. -/
def HasMarker (s : List (List Ent)) : Prop := ∃ g ∈ s, ∃ f ∈ g, Marker f

/-- **Every streaming store of the buffer is fenced**: each group holding one not marked `fence` has a marker in a
later group (the code's `sfence` after its streaming stores). -/
def Fenced : List (List Ent) → Prop
  | [] => True
  | g :: s => ((∃ a ∈ g, Unf a) → HasMarker s) ∧ Fenced s

/-- **The site's start**: thread 0 at the opening, thread 1 at its spin, no other thread; the worker's buffer empty;
thread 0's buffer holding entries on the claim's bytes only (what it stored before the opening), every streaming
store among them fenced (`Fenced`: the `sfence` before the publication), the entries of one step on distinct bytes;
the entry word closed in memory (the last dispatch is over); `Pre` of thread 0's view. -/
structure Start (S0 : Sys TL Mem Ent Unit) : Prop where
  t0 : ∃ r, S0.thr 0 = some ⟨⟨false, 0, r⟩, 0, .run⟩
  t1 : ∃ r, S0.thr 1 = some ⟨⟨true, 0, r⟩, 0, .run⟩
  none : ∀ j, 2 ≤ j → S0.thr j = none
  b1 : S0.buf 1 = []
  bj : ∀ j, 2 ≤ j → S0.buf j = []
  b0 : ∀ e ∈ (S0.buf 0).flatten, ∀ x ∈ e.bytes, S.X x.1
  fenced : Fenced (S0.buf 0)
  b0d : ∀ g ∈ S0.buf 0, g.Pairwise Disj
  closed : get S0.mem S.ent &&& 0x80 ≠ 0
  pre : S.Pre (S0.view (arch S) 0)

/-- **The worker is quiet**: gone (place 8), or spinning without a join it can still make: the entry word closed,
and at the `lock cmpxchg` its expected value not the word's, after it a failed one. -/
def Quiet (St : Sys TL Mem Ent Unit) : Prop :=
  ∀ t, St.thr 1 = some t → t.st.pc = 8 ∨
    (get St.mem S.ent &&& 0x80 ≠ 0 ∧ (t.st.pc ≤ 2 ∨ (t.st.pc = 3 ∧ t.st.r 0 ≠ get St.mem S.ent) ∨
      (t.st.pc = 4 ∧ t.st.r 2 = 0)))

/-- The pool's words. -/
def Site.W (q : Addr) : Prop := q = S.ctr ∨ q = S.exi ∨ q = S.ent ∨ q = S.gen

/-- **At `out` the dispatcher owns all again**, from a start whose thread 0 saw `V`: `Post` of its view; the
worker's buffer empty and the worker quiet; thread 0's own buffer empty (its close is locked: it drained its claim's
streaming stores too, so the next opening's `Fenced` holds); no byte changed outside the claim's bytes and the
pool's words. -/
def Out (V : Mem) (St : Sys TL Mem Ent Unit) : Prop :=
  S.Post (St.view (arch S) 0) ∧ St.buf 1 = [] ∧ Quiet S St ∧ St.buf 0 = [] ∧
    ∀ q, ¬ S.X q → ¬ S.W q → St.view (arch S) 0 q = V q

end Csl2.Pool
