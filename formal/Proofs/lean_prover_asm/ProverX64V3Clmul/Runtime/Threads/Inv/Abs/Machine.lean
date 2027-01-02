import ProverX64V3Clmul.Runtime.Threads.Design.Run

/-!
# The pool on an abstract machine, general: T workers, many claims, thread 0's drain, starts, the futex

An instance of our `Arch` (`Design/Run.lean`) whose entries are x86's `Ent` in form (bytes, `nt`, `fence`) and whose
`pass` is `Ent.Pass` verbatim, as the CSL trial's (`scratch/csl2` on branch `csl-trial2`), now with:

- `T` threads: thread 0 the dispatcher (`dprog`), threads `1 .. T-1` workers (`wprog`), each worker starting at its
  start (`wStart`, plain stores to its own bytes) or in its loop;
- the futex: `fwait a k` (sleeps while the word at `a` holds Rk: `Arch.wait`) and `fwake a` (`Arch.wake`), both
  draining, so `Step.sleep`, `Step.wake` (with its off-queue sleepers `R`), `Step.spurious` and `Step.resume` are
  taken;
- the pool's protocol as the pin's: the opening's three plain stores, `lock inc` of the generation and a wake; each
  joiner's drain loop (`lock xadd` of the counter, the claim of index Rc if it is below `n`, again); the workers'
  loop (the generation compared with the remembered one, the entry word read, the join by `lock cmpxchg`, drain,
  `lock inc exited`, back to the generation: a second join of one dispatch is possible, as in the pin); thread 0's
  close (`lock or` of the closed bit) and wait on `exited`;
- `n` claims, claim `v` given by a triple: its steps read the shared input `rd` and its output `wr v`, write only
  `wr v` (`wr` disjoint across claims), keep the claim's index, and its sequential run from `Pre` ends in `Post v`.
-/

namespace ProverAsm.Threads.Inv.Abs

open ProverAsm.Threads

abbrev Addr := BitVec 64
abbrev Mem := Addr → Option UInt8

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
def Ent.apply (m : Mem) (e : Ent) : Mem := e.bytes.foldl put m
def get (m : Mem) (a : Addr) : UInt8 := (m a).getD 0

abbrev Regs := Nat → UInt8
def setR (r : Regs) (k : Nat) (v : UInt8) : Regs := fun j => if j = k then v else r j

inductive Instr where
  | st (a : Addr) (k : Nat)
  | sto (a : Addr) (ki k : Nat)
  | ld (k : Nat) (a : Addr)
  | lxadd (k : Nat) (a : Addr) (v : UInt8)
  | lcas (a : Addr) (e n z : Nat)
  | lor (k : Nat) (a : Addr) (v : UInt8)
  | op (k : Nat) (f : Regs → UInt8)
  | br (c : Regs → Bool) (t : Nat)
  | fwait (a : Addr) (k : Nat)
  | fwake (a : Addr)
  | cl
  | halt

/-- A thread: dispatcher (`false`) or worker, its place, its registers. -/
structure TL where
  w : Bool
  pc : Nat
  r : Regs

/-- **The pool's site**: the words, `n` claims of the claim code at `[c0, c1)` (index in R5), the shared input `rd`,
each claim's output `wr v`, the claim's step, pre and posts; each worker's start writes its own bytes `own j`. -/
structure Site where
  ctr : Addr
  exi : Addr
  ent : Addr
  gen : Addr
  own : Addr
  n : Nat
  c0 : Nat
  c1 : Nat
  rd : Addr → Prop
  wr : Nat → Addr → Prop
  /-- The claim's step, a relation (the x86 claims' steps, library calls included, are not a function of the
  abstract state): from the place, the registers and the thread's view, the next place, registers and entries. -/
  cstep : Nat → Regs → Mem → Nat × Regs × List Ent → Prop
  Pre : Mem → Prop
  Post : Nat → Mem → Prop

variable (S : Site)

/-- The dispatcher's places below 20: the opening (0-4), the drain loop (5-7, claim at `c0`, back at `c1`), the close
(8), the wait (9-10), `out` (11). -/
def dlo : Nat → Instr
  | 0 => .st S.ctr 0
  | 1 => .st S.exi 0
  | 2 => .st S.ent 0
  | 3 => .lxadd 7 S.gen 1
  | 4 => .fwake S.gen
  | 5 => .lxadd 5 S.ctr 1
  | 6 => .br (fun r => (r 5).toNat < S.n) S.c0
  | 7 => .br (fun _ => true) 8
  | 8 => .lor 1 S.ent 0x80
  | 9 => .ld 2 S.exi
  | 10 => .br (fun r => r 2 != (r 1 &&& 0x7f)) 9
  | _ => .halt

/-- The worker's places below 30: the loop (0: the generation, 1: moved?, 2: park, 3: remember, 4: the entry word,
5: closed?, 6-8: the join, 9-11: the drain loop, 12: the exit, 13: back), and its start (20-21: a plain store to its own byte `own + R15`, R15 its number). R13 holds the remembered
generation, R0 the entry word read. -/
def wlo : Nat → Instr
  | 0 => .ld 12 S.gen
  | 1 => .br (fun r => r 12 != r 13) 3
  | 2 => .fwait S.gen 13
  | 3 => .op 13 (fun r => r 12)
  | 4 => .ld 0 S.ent
  | 5 => .br (fun r => (r 0 &&& 0x80) != 0) 0
  | 6 => .op 1 (fun r => r 0 + 1)
  | 7 => .lcas S.ent 0 1 2
  | 8 => .br (fun r => r 2 == 0) 4
  | 9 => .lxadd 5 S.ctr 1
  | 10 => .br (fun r => (r 5).toNat < S.n) S.c0
  | 11 => .br (fun _ => true) 12
  | 12 => .lxadd 4 S.exi 1
  | 13 => .br (fun _ => true) 0
  | 20 => .sto S.own 15 14
  | 21 => .br (fun _ => true) 0
  | _ => .halt

/-- The programs, the claim's code at its places; after the claim, back to the drain loop's `lock xadd`. -/
def prog (w : Bool) (pc : Nat) : Instr :=
  if S.c0 ≤ pc ∧ pc < S.c1 then .cl else if pc = S.c1 then .br (fun _ => true) (if w then 9 else 5)
  else if w then wlo S pc else dlo S pc

def next (l : TL) (m : Mem) : TL × List Ent :=
  match prog S l.w l.pc with
  | .st a k => (⟨l.w, l.pc + 1, l.r⟩, [⟨[(a, some (l.r k))], false, false⟩])
  | .sto a ki k => (⟨l.w, l.pc + 1, l.r⟩, [⟨[(a + (l.r ki).toBitVec.setWidth 64, some (l.r k))], false, false⟩])
  | .ld k a => (⟨l.w, l.pc + 1, setR l.r k (get m a)⟩, [])
  | .lxadd k a v => (⟨l.w, l.pc + 1, setR l.r k (get m a)⟩, [⟨[(a, some (get m a + v))], false, false⟩])
  | .lcas a e n z =>
      if get m a = l.r e then (⟨l.w, l.pc + 1, setR l.r z 1⟩, [⟨[(a, some (l.r n))], false, false⟩])
      else (⟨l.w, l.pc + 1, setR (setR l.r e (get m a)) z 0⟩, [])
  | .lor k a v => (⟨l.w, l.pc + 1, setR l.r k (get m a)⟩, [⟨[(a, some (get m a ||| v))], false, false⟩])
  | .op k f => (⟨l.w, l.pc + 1, setR l.r k (f l.r)⟩, [])
  | .br c t => (⟨l.w, if c l.r then t else l.pc + 1, l.r⟩, [])
  | .fwait _ _ => (⟨l.w, l.pc + 1, l.r⟩, [])
  | .fwake _ => (⟨l.w, l.pc + 1, l.r⟩, [])
  | .cl => (l, [])
  | .halt => (l, [])

def Instr.direct : Instr → Bool
  | .lxadd .. | .lcas .. | .lor .. | .fwait .. | .fwake _ => true
  | _ => false

def Instr.isCl : Instr → Bool
  | .cl => true
  | _ => false

def Instr.isHalt : Instr → Bool
  | .halt => true
  | _ => false

/-- **The machine**: our `Arch`; the locked instructions and the futex calls drain; `fwait a k` is a wait on the byte
at `a` holding Rk, `fwake a` a wake of the sleepers on it, of count `1` (conservative: the pool's dispatch wake's real
count is the one to use if this is to mirror it). -/
def arch : Arch TL Mem Ent Unit where
  apply := Ent.apply
  pass := Ent.Pass
  step _ g s P := (prog S s.1.w s.1.pc).isHalt = false ∧
    if (prog S s.1.w s.1.pc).isCl then ∀ x, S.cstep s.1.pc s.1.r s.2 x → P g (⟨s.1.w, x.1, x.2.1⟩, x.2.2)
    else P g (next S s.1 s.2)
  ready _ _ := True
  direct l := (prog S l.w l.pc).direct = true
  wait l := match prog S l.w l.pc with
    | .fwait a k => some (a, (l.r k).toNat)
    | _ => none
  wake l := match prog S l.w l.pc with
    | .fwake a => some (a, 1)
    | _ => none
  word m a := (get m a).toNat
  spawn _ _ _ _ _ _ := False
  now _ _ _ := false
  gives _ _ _ := False

end ProverAsm.Threads.Inv.Abs
