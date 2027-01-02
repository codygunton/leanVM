import ProverX64V3Clmul.Runtime.Threads.Inv.Top
import ProverX64V3Clmul.Runtime.PoolTrace

/-!
# The x86 classification (`Gen.Cls`): the workers' loop

The invariant reads a thread's state through a `Gen.Cls`. This file defines x86's, `x64Cls`. At the workers' loop's
places it is concrete, and it is the table `PHASES.W` that `scripts/phase-edges.py` checks against `Gen.Ev`'s arms
(`Inv/EDGES.md`). Its bytes fields are definitional. What it reads at the other places (`drain`, thread 0's dispatch,
the start's code outside the loop, a claim's) is the parameter `O`.

- `loopIdx`: the loop's directive at a place (the first directive placed there; labels and alignment share the next
  instruction's address). `loopIdx_at`: at an instruction's address it is that instruction or a directive of no step
  just before it. `lk_steady`: such a directive reads as the instruction after it, so `ph_at` reads the loop's table
  at the instruction.
- `LK`, `lk`: the table. `loopPh`, `loopRem`: the phase and the remembered generation there. After a load of the
  generation (`idleG`) R12 ≠ R13 puts the worker in `gated` with R12, and R12 = R13 keeps it `idle` with R13. After
  the join's `lock cmpxchg` (`gatedT`) ZF puts it in `take`. At the `ud2` of an `Arc` count's overflow (`stopIS`)
  R15 = `rsp + 32` (the idle loop's, set at 47) reads `idle`, and otherwise `start` (the start's path at 28). On the
  join path and in `drain` the remembered generation is R12; 190 and 206 read `idle` with R12, just before
  `mov %r12, %r13`. From the frame store at 57 on, the spin and the park keep the remembered generation in the frame
  word `[rsp+64]` too (`FrR`, a fact of those places, `idleR`); the park's futex path (147-179, and 88-90 on the way
  back) puts the parker word's address in R13 (148) and reads it back from the frame at 90, so there the remembered
  generation is the frame word (`idleF`).
- `LoopOk`: the facts a worker at an idle, gated, take or exit place of the loop keeps, which rule out the edges
  `Inv/EDGES.md` lists as infeasible there: R14 the pool, R15 = `rsp + 32`, the worker's number `[rsp+8]` below the
  array's length, and `CURRENT` (through `[rsp+16]`) above 2. A state at such a place without them is at no phase.
- `x64Cls`: `own`, `pv` the layout's (`x64Own`, `x64Pv`), `sm` the state's own memory, `rv` the memory `m0` at the
  site's `S0`. `roF` is the array's pointer and length and the threads' read-only words (`ThreadRo`). `ro` adds the
  job and the image's read-only data `Rx`. `rq` is a worker's slot's handle, guarded by the slot's `Once` word, which
  reads complete at `0` (`rd`). Its owner is the slot's worker.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverX64V3Clmul.DispKit (instrAt addrOf_later)
open Gen (Ph)

/-- The workers' loop. -/
abbrev wCode : List Directive := ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code

section
variable [Host]

/-- **The loop's directive at the place `pc`**, the loop placed at `k`: the first one whose address it is. -/
def loopIdx (k : Nat) (pc : Int64) : Option Nat :=
  (List.range wCode.length).find? fun j ↦ Host.addrOf (k + j) == pc

/-- **At an instruction's address the loop's directive is it, or one of no step just before it.** -/
theorem loopIdx_at {k J : Nat} (hp : Placed wCode k) (hJ : J < wCode.length) :
    ∃ j0, loopIdx k (Host.addrOf (k + J)) = some j0 ∧ j0 ≤ J ∧
      ∀ j, j0 ≤ j → j < J → instrAt wCode j = false := by
  have hmem : J ∈ List.range wCode.length := List.mem_range.mpr hJ
  obtain ⟨j0, hf⟩ : ∃ j0, loopIdx k (Host.addrOf (k + J)) = some j0 := by
    cases h : loopIdx k (Host.addrOf (k + J)) with
    | some j0 => exact ⟨j0, rfl⟩
    | none =>
      rw [loopIdx, List.find?_eq_none] at h
      exact absurd (by simp) (h J hmem)
  obtain ⟨he, i, hi', hj0, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
  simp only [List.getElem_range] at hj0
  subst hj0
  have hle : i ≤ J := Nat.le_of_not_lt fun h ↦ by
    have := hmin J h
    simp at this
  refine ⟨i, hf, hle, fun j hij hjJ ↦ ?_⟩
  cases hij' : instrAt wCode j
  · rfl
  · exfalso
    have hea : Host.addrOf (k + i) = Host.addrOf (k + J) := by simpa using he
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact addrOf_later hp hij' hjJ hea.symm
    · -- the addresses from `i` to `J` are one, so no instruction lies between them
      unfold instrAt at hij'
      split at hij'
      swap
      · cases hij'
      next ins hins =>
      obtain ⟨hl, hins⟩ := List.getElem?_eq_some_iff.1 hins
      have hins' : Host.prog[k + j]? = some (.instr ins) := hins ▸ List.isInfixAt_iff_getElem?.1 hp.1 j hl
      have hz := Sym.instr_size_pos hins'
      have hc : Host.exe.program[k + j]? = some {directive := .instr ins, size := Host.layout.size (k + j)} := by
        rw [Host.exe_getElem?, hins']; rfl
      have h1 : Host.exe.sizeBefore (k + i) = Host.exe.sizeBefore (k + J) := Host.sizeBefore_eq_of_addrOf_eq hea
      have h2 : Host.exe.sizeBefore (k + i) ≤ Host.exe.sizeBefore (k + j) :=
        Host.exe.sizeBefore_mono (show k + i ≤ k + j by omega)
      have h3 : Host.exe.sizeBefore (k + j + 1) ≤ Host.exe.sizeBefore (k + J) :=
        Host.exe.sizeBefore_mono (show k + j + 1 ≤ k + J by omega)
      have h4 : Host.exe.sizeBefore (k + j) ≤ Host.exe.sizeBefore (k + j + 1) :=
        Host.exe.sizeBefore_mono (show k + j ≤ k + j + 1 by omega)
      have h5 : Host.exe.sizeBefore (k + j + 1) = Host.exe.sizeBefore (k + j) := by omega
      grind

end

/-- **How the classification reads a place of the workers' loop** (`Inv/EDGES.md`'s `W`). -/
inductive LK where
  | start | idle | idleR | idleG | idleGR | idleL | idleCF | idleA | idleAX | idleB | idleBX | idleC | idleC2 | idleH
  | park (k : Nat) | idleZ | idleRZ | idle12 | gated | gatedS | gatedA | gatedJ | gatedT | take | exit | stopIS | none
  deriving DecidableEq

/-- **The loop's table**, by directive: a directive of no step reads as the instruction after it. The park's futex
path is `park k`, `k` the stage of its facts (`ParkFact`). -/
def lk (j : Nat) : LK :=
  if j ≤ 51 then .start else if j ≤ 53 then .idleG else if j ≤ 57 then .idle else if j ≤ 63 then .idleR
  else if j ≤ 65 then .idleGR else if j ≤ 69 then .idleR else if j = 70 then .idleL else if j = 71 then .idleCF
  else if j = 72 then .idleR else if j ≤ 74 then .idleA else if j = 75 then .idleAX
  else if j ≤ 80 then .idleR else if j ≤ 83 then .idleC else if j ≤ 85 then .idleC2
  else if j ≤ 87 then .idleH else if j ≤ 89 then .park 0 else if j = 90 then .idleZ else if j = 91 then .idleRZ
  else if j ≤ 93 then .none else if j ≤ 95 then .idleR else if j = 96 then .idleL else if j = 97 then .idleCF
  else if j = 98 then .idleR else if j ≤ 101 then .idleB else if j = 102 then .idleBX else if j ≤ 103 then .idleR
  else if j ≤ 105 then .idleGR else if j = 106 then .gated else if j ≤ 146 then .none
  else if j ≤ 148 then .park 0 else if j ≤ 157 then .park 1 else if j ≤ 163 then .park 2 else if j = 164 then .park 3
  else if j = 165 then .park 4 else if j = 166 then .park 5 else if j = 167 then .park 6 else if j = 168 then .park 7
  else if j = 169 then .park 8 else if j ≤ 173 then .park 9 else if j ≤ 179 then .park 2
  else if j ≤ 187 then .none else if j ≤ 190 then .idle12 else if j = 191 then .idle
  else if j ≤ 193 then .idleG else if j ≤ 198 then .gated else if j = 199 then .gatedS else if j = 200 then .gatedA
  else if j = 201 then .gatedJ else if j = 202 then .gatedT else if j ≤ 204 then .take
  else if j = 205 then .exit else if j = 206 then .idle12 else if j = 207 then .idle else if j ≤ 209 then .idleG
  else if j = 210 then .gated else if j ≤ 239 then .none else if j ≤ 251 then .start else if j ≤ 281 then .none
  else if j ≤ 283 then .stopIS else .none

/-- **A directive of the loop with no step reads as the directive after it.** -/
theorem lk_steady : ∀ j < wCode.length, instrAt wCode j = false → lk j = lk (j + 1) := by
  decide +kernel

/-- The record of the worker whose number the loop frame holds (`[rsp+8]`): its `Thread`'s `ArcInner`. -/
def recOf (L : PoolLayout) (l : MachineState) : BitVec 64 :=
  L.record (wordOf l.data.dmem (rspOf l.data + 8#64) 8)

/-- **The facts a worker keeps at the loop's idle, gated, take and exit places**, the pool at `L`, the array's
length read in `m0` (`rv`): R14 the pool; R15 = `rsp + 32`; RBX and RBP the GOT's `syscall` and `__errno_location`
(loaded at 48, 49); the 72-byte frame mapped; its number `[rsp+8]` below the array's length; `CURRENT`, read through
`[rsp+16]`, its record's `+16` (above 2). All read in the state's own memory: its private bytes, `Cls.sm`. -/
def LoopOk [Host] (L : PoolLayout) (m0 : DataMem) (l : MachineState) : Prop :=
  reg l.data .r14 = L.p ∧ reg l.data .r15 = rspOf l.data + 32#64 ∧ reg l.data .rbx = (Kraken.label! "syscall").toBitVec ∧
    reg l.data .rbp = (Kraken.label! "__errno_location").toBitVec ∧ Mapped l.data.dmem (rspOf l.data) 72 ∧
    (∃ n len, WordAt l.data.dmem (rspOf l.data + 8#64) 8 n ∧
      WordAt m0 (L.p + BitVec.ofNat 64 poolWorkers + 8#64) 8 len ∧ n < len) ∧
    ∃ a, WordAt l.data.dmem (rspOf l.data + 16#64) 8 a ∧
      WordAt l.data.dmem (BitVec.ofNat 64 a) 8 (recOf L l + 16#64).toNat ∧ 2 < (recOf L l + 16#64).toNat

/-- **The `Thread`'s strong count lies in `[lo, hi)`** (its first word, in the state's own memory: a private word). -/
def CntIn (L : PoolLayout) (lo hi : Nat) (l : MachineState) : Prop :=
  ∃ c, WordAt l.data.dmem (recOf L l) 8 c ∧ lo ≤ c ∧ c < hi

/-- The places of the loop between the count's `lock inc` (83) and its `lock dec` (89), where the worker holds one
reference more. -/
def LK.inc : LK → Bool
  | .idleC2 | .idleH | .park _ => true
  | _ => false

/-- A bound on the `Thread`'s strong count far below `isize::MAX`. -/
def cntCap : Nat := 2 ^ 62

/-- **The count's facts at a place of the loop**: at least the reference `CURRENT` holds, and one more between the
`lock inc` and the `lock dec`; below `cntCap`, so the `lock inc`'s overflow check (84, `jle` to `ud2`) never fires. -/
def CntFact (L : PoolLayout) (k : LK) (l : MachineState) : Prop :=
  if k.inc then CntIn L 2 (cntCap + 1) l else CntIn L 1 cntCap l

/-- **What the park's futex path knows at its stage `k`**: R12 the record (85); R13 its parker word (148); the frame
word `[rsp+24]` zero (157), so R8 stays `0` (ZF from the `cmp` at 163 through the `cmovnz` at 165); the futex
arguments as 164-169 set them (the seventh, the 4 bytes at RSP, all ones: 166): `FutexWaitPre` at `syscall`'s entry. -/
def ParkFact (L : PoolLayout) (k : Nat) (l : MachineState) : Prop :=
  reg l.data .r12 = recOf L l ∧ (1 ≤ k → reg l.data .r13 = recOf L l + 40#64) ∧
    (2 ≤ k → WordAt l.data.dmem (rspOf l.data + 24#64) 8 0) ∧ (k = 3 ∨ k = 4 → l.data.status.zf = true) ∧
    (4 ≤ k → reg l.data .r8 = 0#64) ∧
    (6 ≤ k → ∀ j < 4, l.data.dmem.get? (rspOf l.data + BitVec.ofNat 64 j) = some 0xff) ∧
    (7 ≤ k → reg l.data .rdi = 202#64) ∧ (8 ≤ k → reg l.data .rsi = reg l.data .r13) ∧
    (9 ≤ k → reg l.data .rdx = 137#64)

/-- The frame word `[rsp+64]` of a loop state: where the spin and the park keep the remembered generation. -/
def frRem (l : MachineState) : Nat := wordOf l.data.dmem (rspOf l.data + 64#64) 8

/-- **The frame word `[rsp+64]` holds R13** (stored at 57, read back at 90). -/
def FrR (l : MachineState) : Prop := WordAt l.data.dmem (rspOf l.data + 64#64) 8 (reg l.data .r13).toNat

/-- **What a place of the loop knows of its registers**: in the spin and the park the frame word holds R13 (`FrR`;
after a load of the generation, if it stays `idle`); at the array's bound check (70, 96) RSI the array's length (read
in `m0`: `RoAg`), and after it (71, 97) CF set, the worker's number being below it (`LoopOk`), so the `jae` to the
overflow panic is not taken; on the way to the slot's `xchgb` RAX (73-75) or RCX (99-102) the array's pointer
`L.wp`, and at the `xchgb` RDX (75) or RSI (102) the frame word `[rsp+56]` (three times the number: `LoopTh`);
R12 `CURRENT` (80), then its record (85); ZF clear after the
count's `lock dec` (89: the count stays positive), so 92-93 (`drop_slow`) are at no phase; the park's stages
(`ParkFact`); after the entry word's `test` (199) SF is its sign bit; past the `js` (200) it is not closed; at the
`lock cmpxchg` (201) RCX is one more. -/
def PlaceFact (L : PoolLayout) (m0 : DataMem) : LK → MachineState → Prop
  | .idleR, l => FrR l
  | .idleL, l => FrR l ∧ WordAt m0 (L.p + BitVec.ofNat 64 poolWorkers + 8#64) 8 (reg l.data .rsi).toNat
  | .idleCF, l => FrR l ∧ l.data.status.cf = true
  | .idleA, l => FrR l ∧ reg l.data .rax = L.wp
  | .idleAX, l => FrR l ∧ reg l.data .rax = L.wp ∧
      WordAt l.data.dmem (rspOf l.data + 56#64) 8 (reg l.data .rdx).toNat
  | .idleB, l => FrR l ∧ reg l.data .rcx = L.wp
  | .idleBX, l => FrR l ∧ reg l.data .rcx = L.wp ∧
      WordAt l.data.dmem (rspOf l.data + 56#64) 8 (reg l.data .rsi).toNat
  | .idleGR, l => reg l.data .r12 = reg l.data .r13 → FrR l
  | .idleC, l | .idleC2, l => FrR l ∧ reg l.data .r12 = recOf L l + 16#64
  | .idleH, l => FrR l ∧ reg l.data .r12 = recOf L l
  | .park k, l => ParkFact L k l
  | .idleZ, l => l.data.status.zf = false
  | .idleRZ, l => FrR l ∧ l.data.status.zf = false
  | .gatedS, l => l.data.status.sf = (reg l.data .rax).msb
  | .gatedA, l => (reg l.data .rax).toNat < Gen.closedBit
  | .gatedJ, l => (reg l.data .rax).toNat < Gen.closedBit ∧ reg l.data .rcx = reg l.data .rax + 1#64
  | _, _ => True

/-- The phase a place of the loop read as `k` gives the state `l`, when it has the place's facts. -/
def phOf : LK → MachineState → Option Ph
  | .idle, _ | .idleR, _ | .idleL, _ | .idleCF, _ | .idleA, _ | .idleAX, _ | .idleB, _ | .idleBX, _ | .idleC, _
  | .idleC2, _ | .idleH, _ | .park _, _ | .idleZ, _ | .idleRZ, _ | .idle12, _ => some .idle
  | .idleG, l | .idleGR, l => some (if reg l.data .r12 = reg l.data .r13 then .idle else .gated)
  | .gated, _ | .gatedS, _ | .gatedA, _ | .gatedJ, _ => some .gated
  | .gatedT, l => some (if l.data.status.zf then .take else .gated)
  | .take, _ => some .take
  | .exit, _ => some .exit
  | _, _ => none

/-- The places read through their facts: all but the start's, `none` and the `ud2` of an overflow. -/
def LK.factual (k : LK) : Prop := k ≠ .start ∧ k ≠ .none ∧ k ≠ .stopIS

open Classical in
/-- The phase at a place of the loop read as `k`, of the state `l`. -/
noncomputable def loopPh [Host] (L : PoolLayout) (m0 : DataMem) : LK → MachineState → Option Ph
  | .start, _ => some .start
  | .none, _ => none
  | .stopIS, l => if reg l.data .r15 = rspOf l.data + 32#64 then
      (if LoopOk L m0 l then some .idle else none) else some .start
  | k, l => if LoopOk L m0 l ∧ CntFact L k l ∧ PlaceFact L m0 k l then phOf k l else none

/-- **A place read through its facts has them if it reads a phase.** -/
theorem facts_of_loopPh [Host] {L : PoolLayout} {m0 : DataMem} {k : LK} {l : MachineState} {p : Ph}
    (hk : k.factual) (h : loopPh L m0 k l = some p) : LoopOk L m0 l ∧ CntFact L k l ∧ PlaceFact L m0 k l := by
  obtain ⟨h1, h2, h3⟩ := hk
  refine Classical.byContradiction fun hc ↦ ?_
  cases k <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl |
    (simp only [loopPh, hc, ↓reduceIte, reduceCtorEq] at h)

/-- **A place read through its facts reads `phOf` when it has them.** -/
theorem loopPh_of [Host] {L : PoolLayout} {m0 : DataMem} {k : LK} {l : MachineState} (hk : k.factual)
    (hf : LoopOk L m0 l ∧ CntFact L k l ∧ PlaceFact L m0 k l) : loopPh L m0 k l = phOf k l := by
  obtain ⟨h1, h2, h3⟩ := hk
  cases k <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
    (simp only [loopPh, hf, and_self, ↓reduceIte])

/-- The generation remembered at a place of the loop read as `k`: R13 in the spin and the park, the frame word on
the park's futex path, R12 on the join path and in `drain` (which saves it), and on the way from one to the other
(190, 206). -/
def loopRem : LK → MachineState → Nat
  | .idle, l | .idleR, l | .idleL, l | .idleCF, l | .idleA, l | .idleAX, l | .idleB, l | .idleBX, l | .idleC, l
  | .idleC2, l | .idleH, l | .idleRZ, l | .stopIS, l => (reg l.data .r13).toNat
  | .park _, l | .idleZ, l => frRem l
  | .idleG, l | .idleGR, l =>
    (if reg l.data .r12 = reg l.data .r13 then reg l.data .r13 else reg l.data .r12).toNat
  | .idle12, l | .gated, l | .gatedS, l | .gatedA, l | .gatedJ, l | .gatedT, l | .take, l | .exit, l =>
    (reg l.data .r12).toNat
  | _, _ => 0

/-- **A state at a place of the loop is thread `tb`'s**: its loop frame (72 bytes at RSP) is in the stack of the
layout's thread whose pointer is `tb`, and the word `[rsp+16]` points into its thread-locals (`CURRENT`). So the
frame and `CURRENT` are its private bytes, which the view it reads agrees on (`SmAg`). That thread is the worker
whose number the frame holds (`[rsp+8]`, set at 35), a worker (not thread 0), and `[rsp+56]` is three times it (18:
its slot's offset in words, which the park path's `xchgb` at 75 and 102 indexes). -/
def LoopTh (L : PoolLayout) (tb : BitVec 64) (l : MachineState) : Prop :=
  ∃ i, 0 < i ∧ i < L.T ∧ L.tb i = tb ∧ (∀ q, InRange (rspOf l.data) 72 q → InRange (L.stack i).1 (L.stack i).2 q) ∧
    (∀ a, WordAt l.data.dmem (rspOf l.data + 16#64) 8 a → ∀ q, InRange (BitVec.ofNat 64 a) 8 q →
      InRange (L.tls i).1 (L.tls i).2 q) ∧
    WordAt l.data.dmem (rspOf l.data + 8#64) 8 i ∧ WordAt l.data.dmem (rspOf l.data + 56#64) 8 (3 * i)

/-- A worker's slot in the array: the bytes of slot `i`'s handle. -/
def SlotH (L : PoolLayout) (i : Nat) (x : BitVec 64) : Prop :=
  0 < i ∧ i < L.T ∧ InRange (L.wp + BitVec.ofNat 64 (workerBytes * i)) 8 x

/-- **The x86 classification**: at the workers' loop (placed at `k`) its table, elsewhere `O`'s; the bytes fields
definitional, of the layout `L`, the memory `m0` at the site's `S0` and the image's read-only data the dispatch and
`drain` read (`Rx`: `TOPOLOGY`, `POOL`, the job's vtable). -/
noncomputable def x64Cls [Host] (L : PoolLayout) (k : Nat) (m0 : DataMem) (Rx : BitVec 64 → Prop) (O : Gen.Cls MachineState) :
    Gen.Cls MachineState where
  ph l := match loopIdx k l.pc with
    | some j => loopPh L m0 (lk j) l
    | none => O.ph l
  rem l := match loopIdx k l.pc with
    | some j => loopRem (lk j) l
    | none => O.rem l
  wk l := match loopIdx k l.pc with
    | some _ => true
    | none => O.wk l
  own := x64Own L
  pv := x64Pv L
  ro x := (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 x ∨ ThreadRo x) ∨
    InRange (L.p + BitVec.ofNat 64 poolJob) 24 x ∨ Rx x
  nul := O.nul
  pw := O.pw
  sm l q := l.data.dmem.get? q
  rv q := m0.get? q
  roF x := InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 x ∨ ThreadRo x
  rq x := ∃ i, SlotH L i x
  rgb x y := ∃ i, SlotH L i x ∧ InRange (onceAddr L.wp i) 4 y
  rd f x := ∃ i, SlotH L i x ∧ ∀ j < 4, f (onceAddr L.wp i + BitVec.ofNat 64 j) = some 0
  rqo x := L.tb ((x - L.wp).toNat / workerBytes)
  th tb l := (∀ j, loopIdx k l.pc = some j → lk j ≠ .start → lk j ≠ .none → LoopTh L tb l) ∧ O.th tb l

/-- **At an instruction of the loop the classification reads the loop's table there.** -/
theorem ph_at [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
    (hp : Placed wCode k) {J : Nat} (hJ : J < wCode.length) {l : MachineState}
    (hpc : l.pc = Host.addrOf (k + J)) :
    (x64Cls L k m0 Rx O).ph l = loopPh L m0 (lk J) l ∧ (x64Cls L k m0 Rx O).rem l = loopRem (lk J) l ∧
      (x64Cls L k m0 Rx O).wk l = true := by
  obtain ⟨j0, hf, hle, hno⟩ := loopIdx_at hp hJ
  have hlk : lk j0 = lk J := by
    suffices ∀ d, j0 + d ≤ J → lk j0 = lk (j0 + d) by simpa [Nat.add_sub_cancel' hle] using this (J - j0) (by omega)
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [ih (by omega), lk_steady (j0 + d) (by omega) (hno _ (by omega) (by omega))]
      rfl
  simp only [x64Cls, hpc, hf, hlk, and_self]

end ProverAsm.Threads.Inv
