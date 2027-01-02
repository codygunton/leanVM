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
  `mov %r12, %r13`.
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
  | start | idle | idleG | idle12 | gated | gatedS | gatedA | gatedJ | gatedT | take | exit | stopIS | none
  deriving DecidableEq

/-- **The loop's table**, by directive: a directive of no step reads as the instruction after it. -/
def lk (j : Nat) : LK :=
  if j ≤ 51 then .start else if j ≤ 53 then .idleG else if j ≤ 63 then .idle else if j ≤ 65 then .idleG
  else if j ≤ 103 then .idle else if j ≤ 105 then .idleG else if j = 106 then .gated else if j ≤ 146 then .none
  else if j ≤ 179 then .idle else if j ≤ 187 then .none else if j ≤ 190 then .idle12 else if j = 191 then .idle
  else if j ≤ 193 then .idleG else if j ≤ 198 then .gated else if j = 199 then .gatedS else if j = 200 then .gatedA
  else if j = 201 then .gatedJ else if j = 202 then .gatedT else if j ≤ 204 then .take
  else if j = 205 then .exit else if j = 206 then .idle12 else if j = 207 then .idle else if j ≤ 209 then .idleG
  else if j = 210 then .gated else if j ≤ 239 then .none else if j ≤ 251 then .start else if j ≤ 281 then .none
  else if j ≤ 283 then .stopIS else .none

/-- **A directive of the loop with no step reads as the directive after it.** -/
theorem lk_steady : ∀ j < wCode.length, instrAt wCode j = false → lk j = lk (j + 1) := by
  decide +kernel

/-- **The facts a worker keeps at the loop's idle, gated, take and exit places**, the pool at `L`, the array's
length read in `m0` (`rv`): R14 the pool; R15 = `rsp + 32`; its number `[rsp+8]` below the array's length; `CURRENT`
above 2, read through `[rsp+16]` (the state's own memory: its private bytes, `Cls.sm`). -/
def LoopOk (L : PoolLayout) (m0 : DataMem) (l : MachineState) : Prop :=
  reg l.data .r14 = L.p ∧ reg l.data .r15 = rspOf l.data + 32#64 ∧
    (∃ n len, WordAt l.data.dmem (rspOf l.data + 8#64) 8 n ∧
      WordAt m0 (L.p + BitVec.ofNat 64 poolWorkers + 8#64) 8 len ∧ n < len) ∧
    ∃ a c, WordAt l.data.dmem (rspOf l.data + 16#64) 8 a ∧ WordAt l.data.dmem (BitVec.ofNat 64 a) 8 c ∧ 2 < c

/-- **What a place of the join path knows of its registers**: after the entry word's `test` (199) SF is its sign bit;
past the `js` (200) it is not closed; at the `lock cmpxchg` (201) RCX is one more. -/
def JoinFact : LK → MachineState → Prop
  | .gatedS, l => l.data.status.sf = (reg l.data .rax).msb
  | .gatedA, l => (reg l.data .rax).toNat < Gen.closedBit
  | .gatedJ, l => (reg l.data .rax).toNat < Gen.closedBit ∧ reg l.data .rcx = reg l.data .rax + 1#64
  | _, _ => True

open Classical in
/-- The phase at a place of the loop read as `k`, of the state `l`. -/
noncomputable def loopPh (L : PoolLayout) (m0 : DataMem) : LK → MachineState → Option Ph
  | .start, _ => some .start
  | .none, _ => none
  | .stopIS, l => if reg l.data .r15 = rspOf l.data + 32#64 then
      (if LoopOk L m0 l then some .idle else none) else some .start
  | k, l => if LoopOk L m0 l ∧ JoinFact k l then
      match k with
      | .idle | .idle12 => some .idle
      | .idleG => some (if reg l.data .r12 = reg l.data .r13 then .idle else .gated)
      | .gated | .gatedS | .gatedA | .gatedJ => some .gated
      | .gatedT => some (if l.data.status.zf then .take else .gated)
      | .take => some .take
      | .exit => some .exit
      | _ => none
    else none

/-- The generation remembered at a place of the loop read as `k`: R13 in the spin and the park, R12 on the join path
and in `drain` (which saves it), and on the way from one to the other (190, 206). -/
def loopRem : LK → MachineState → Nat
  | .idle, l | .stopIS, l => (reg l.data .r13).toNat
  | .idleG, l => (if reg l.data .r12 = reg l.data .r13 then reg l.data .r13 else reg l.data .r12).toNat
  | .idle12, l | .gated, l | .gatedS, l | .gatedA, l | .gatedJ, l | .gatedT, l | .take, l | .exit, l =>
    (reg l.data .r12).toNat
  | _, _ => 0

/-- **A state at a place of the loop is thread `tb`'s**: its loop frame (72 bytes at RSP) is in the stack of the
layout's thread whose pointer is `tb`, and the word `[rsp+16]` points into its thread-locals (`CURRENT`). So the
frame and `CURRENT` are its private bytes, which the view it reads agrees on (`SmAg`). That thread is the worker
whose number the frame holds (`[rsp+8]`, set at 35), and `[rsp+56]` is three times it (18: its slot's offset in words,
which the park path's `xchgb` at 75 and 102 indexes). -/
def LoopTh (L : PoolLayout) (tb : BitVec 64) (l : MachineState) : Prop :=
  ∃ i < L.T, L.tb i = tb ∧ (∀ q, InRange (rspOf l.data) 72 q → InRange (L.stack i).1 (L.stack i).2 q) ∧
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
