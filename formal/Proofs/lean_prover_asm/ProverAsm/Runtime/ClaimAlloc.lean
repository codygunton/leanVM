module

public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.Runtime.SegAlloc
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A dispatch whose claims allocate and free blocks

The claims write only their own bytes and their worker's slot, and call the allocator and `__tls_get_addr`. A claim may leave blocks
in the slot, which later claims of the worker use (`Slots`).

- `AllocGo`: the confined walk of such a claim, a segment for each call (`AllocCall`). A segment reads the claim's own bytes (`AllocRd`:
  its `R` and `W`, its stack, the runtime's GOT slots and the blocks `bs` it holds) and writes `AllocWr`. While a call runs, other
  claims run too: after it the walk goes on from every state that agrees on the claim's own bytes (`CallBack`), so a job states no
  invariant for the time between, and says nothing of the runtime's state.
- `AllocGo.seg`: such a walk is one segment of the machine, and the rest of the walk at its next boundary.
- `ClaimBytes`: what the proof asks of the job's bytes; a dispatch of the pool gives it (`JobOk.bytes`). `SlotUse`: what it asks of the slots.
- `ClaimRunSlots.slotJob`: a job of such claims is a `SlotJob`. `ClaimRunSlots.dispatch`: what its dispatch leaves (`SlotReal`).
- `ClaimRunAlloc`: the case with no slot, in which each claim's bytes hold its effect. `ClaimRunAlloc.localJob` is the `LocalJob`, for a dispatch
  of the pool and for a claim that runs alone (`U`); `ClaimRunAlloc.dispatch` is as `ClaimRunIn.dispatch`, with the same result.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The byte `q` is in a GOT slot of the runtime that a claim may read: not in `__tls_get_addr`'s. -/
def HeapGot [Host] (q : BitVec 64) : Prop := ∃ l ∈ runtimeSyms, l ≠ "__tls_get_addr" ∧ InRange (gotAddr l) 8 q

/-- The bytes that the claim entered at `m` reads while it holds the blocks `bs`. No other claim changes one of them, and the runtime
owns none. -/
def AllocRd [Host] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  R q ∨ W q ∨ scratchRet m S q ∨ HeapGot q ∨ InWords bs q

/-- The bytes that it writes. -/
def AllocWr (S : Nat) (W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  W q ∨ scratchRet m S q ∨ InWords bs q

/-- A segment of the claim, from memory `d` to `d'`: it wrote only `AllocWr`, and no byte was unmapped. -/
def Ran (S : Nat) (W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop :=
  SameOutside d d' (AllocWr S W m bs) ∧ Kept d d'

/-- **The claim is at a call into the allocator** at `st`, with `S'` bytes of its stack for the callee. The runtime's part of the callee's
precondition is not the claim's to prove. -/
structure HeapCall (rt : Runtime) (S S' : Nat) (m : MachineData) (st : MachineState) : Prop where
  budget : rt.budget ≤ S'
  stack : StackOk st.data S'
  sub : ∀ q, scratchRet st.data S' q → scratchRet m S q
  df : CallRule st.data

/-- **What the claim knows when the call at `st` has returned** to `st'`: its own bytes, with the blocks `bs`, are as they were, off the
callee's stack and the bytes `X` that the callee writes for it. -/
structure CallBack [Host] (S S' : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat))
    (X : BitVec 64 → Prop) (st st' : MachineState) : Prop where
  pc : st'.pc = retOf st.data
  rsp : rspOf st'.data = rspOf st.data + 8#64
  regs : ∀ g, calleeSaved g = true → st'.data.regs.get64 g = st.data.regs.get64 g
  df : st'.data.df = false
  mem : ∀ q, AllocRd S R W m bs q → ¬ scratch st.data S' q → ¬ X q → st'.data.dmem.get? q = st.data.dmem.get? q
  mapped : ∀ q, AllocRd S R W m bs q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome

/-- **A block of `n` bytes at `p`** that a claim with the blocks `bs` was handed: data memory in `d`, off the claim's own bytes,
the hole and the runtime's GOT slots. -/
structure NewBlock [Host] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat)) (d : DataMem)
    (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  pos : 0 < n
  mapped : Mapped d p n
  noWrap : NoWrap p n
  top : p.toNat + n < 2 ^ 64
  off : ∀ q, InRange p n q → ¬ AllocRd S R W m bs q
  size : n < 2 ^ 56
  hole : ∀ q, InRange p n q → ¬ InHole q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange p n (gotAddr l + BitVec.ofNat 64 i)

/-- **`calloc` has returned**: it failed (RAX is `0`), or gave a block of zeros; `bs'` are the blocks that the claim then holds. -/
def CallocBack [Host] (S S' : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs bs' : List (BitVec 64 × Nat))
    (st st' : MachineState) : Prop :=
  let n := (reg st.data .rdi).toNat * (reg st.data .rsi).toNat
  CallBack S S' R W m bs (fun _ ↦ False) st st' ∧
    ((reg st'.data .rax = 0 ∧ bs' = bs ∧ Host.refuses) ∨
      (NewBlock S R W m bs st'.data.dmem (reg st'.data .rax) n ∧ MallocAligned n (reg st'.data .rax) ∧
        BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0) ∧ bs' = (reg st'.data .rax, n) :: bs))

/-- **The end of a segment** at `st` of a claim that holds the blocks `bs`, on the thread whose block of thread-local storage is at `tb`: a
call at its entry, each of whose returns reaches `G` with the blocks that the claim then holds; or no call (`pause`), after which other claims
may have run all the same. -/
inductive AllocCall [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData)
    (bs : List (BitVec 64 × Nat)) (st : MachineState) (G : List (BitVec 64 × Nat) → MachineState → Prop) : Prop where
  | pause (h : ∀ d', (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) → G bs ⟨{ st.data with dmem := d' }, st.pc⟩)
  | tls {S' : Nat} (h : HeapCall rt S S' m st) (pc : st.pc = Kraken.label! "__tls_get_addr@PLT")
      (idx : ∀ q, InRange (reg st.data .rdi) 16 q → R q) (noWrap : NoWrap (reg st.data .rdi) 16)
      (back : ∀ st', CallBack S S' R W m bs (fun _ ↦ False) st st' →
        reg st'.data .rax = tb + BitVec.ofNat 64 (wordOf st.data.dmem (reg st.data .rdi + 8#64) 8) → G bs st')
  | malloc {S' : Nat} (h : HeapCall rt S S' m st) (pc : st.pc = Kraken.label! "malloc") (pos : 0 < (reg st.data .rdi).toNat)
      (back : ∀ st' bs', CallBack S S' R W m bs (fun _ ↦ False) st st' →
        (reg st'.data .rax = 0 ∧ bs' = bs ∧ Host.refuses ∨
          NewBlock S R W m bs st'.data.dmem (reg st'.data .rax) (reg st.data .rdi).toNat ∧
            MallocAligned (reg st.data .rdi).toNat (reg st'.data .rax) ∧
            bs' = (reg st'.data .rax, (reg st.data .rdi).toNat) :: bs) → G bs' st')
  | calloc {S' : Nat} (h : HeapCall rt S S' m st) (pc : st.pc = Kraken.label! "calloc")
      (pos : 0 < (reg st.data .rdi).toNat * (reg st.data .rsi).toNat)
      (back : ∀ st' bs', CallocBack S S' R W m bs bs' st st' → G bs' st')
  | memalign {S' : Nat} (h : HeapCall rt S S' m st) (pc : st.pc = Kraken.label! "posix_memalign")
      (align : ∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k) (pos : 0 < (reg st.data .rdx).toNat) (noWrap : NoWrap (reg st.data .rdi) 8)
      (out : ∀ q, InRange (reg st.data .rdi) 8 q → AllocWr S W m bs q ∧ ¬ scratchRet st.data S' q)
      (back : ∀ st' bs', CallBack S S' R W m bs (InRange (reg st.data .rdi) 8) st st' →
        ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ bs' = bs ∧ Host.refuses ∨
          (reg st'.data .rax).setWidth 32 = 0 ∧ ∃ p : BitVec 64, WordAt st'.data.dmem (reg st.data .rdi) 8 p.toNat ∧
            NewBlock S R W m bs st'.data.dmem p (reg st.data .rdx).toNat ∧ p.toNat % (reg st.data .rsi).toNat = 0 ∧
            bs' = (p, (reg st.data .rdx).toNat) :: bs) → G bs' st')
  | free {S' : Nat} (h : HeapCall rt S S' m st) (pc : st.pc = Kraken.label! "free") {b : BitVec 64 × Nat} (mem : b ∈ bs)
      (arg : reg st.data .rdi = b.1) (back : ∀ st', CallBack S S' R W m (bs.erase b) (fun _ ↦ False) st st' → G (bs.erase b) st')
  | realloc {S' : Nat} (h : HeapCall rt S S' m st) (pc : st.pc = Kraken.label! "realloc") {b : BitVec 64 × Nat} (mem : b ∈ bs)
      (arg : reg st.data .rdi = b.1) (pos : 0 < (reg st.data .rsi).toNat)
      (back : ∀ st' bs', (reg st'.data .rax = 0 ∧ CallBack S S' R W m bs (fun _ ↦ False) st st' ∧ bs' = bs ∧ Host.refuses ∨
          CallBack S S' R W m (bs.erase b) (fun _ ↦ False) st st' ∧
            NewBlock S R W m (bs.erase b) st'.data.dmem (reg st'.data .rax) (reg st.data .rsi).toNat ∧
            MallocAligned (reg st.data .rsi).toNat (reg st'.data .rax) ∧
            BytesAt st'.data.dmem (reg st'.data .rax) (bytesOf st.data.dmem b.1 (min b.2 (reg st.data .rsi).toNat)) ∧
            bs' = (reg st'.data .rax, (reg st.data .rsi).toNat) :: bs.erase b) → G bs' st')

/-- **The walk of a claim entered at `m` that holds the blocks `bs` and has `k` more segment ends before its last segment**, from `st`, to `End`
with the blocks that the claim then keeps. After each of them it goes on from every state that `AllocCall` allows, where `Mid` holds. -/
def AllocGo [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData)
    (Mid : List (BitVec 64 × Nat) → DataMem → Prop) (stop : MachineState → Prop) (End : List (BitVec 64 × Nat) → MachineState → Prop) :
    Nat → List (BitVec 64 × Nat) → MachineState → Prop
  | 0, bs, st => Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs))
      (fun st1 ↦ stop st1 ∨ Ran S W m bs st.data.dmem st1.data.dmem ∧ End bs st1) st
  | k + 1, bs, st => Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs))
      (fun st1 ↦ stop st1 ∨ Ran S W m bs st.data.dmem st1.data.dmem ∧ AllocCall rt S tb R W m bs st1 fun bs' st' ↦
        Mid bs' st'.data.dmem ∧ AllocGo rt S tb R W m Mid stop End k bs' st') st

/-- What a claim reads outside its stack: `R`, and its worker's number, if the dispatch says where that is (`ids`). -/
def RdNum [Host] (ids : Prop) (tb : BitVec 64) (R : BitVec 64 → Prop) (q : BitVec 64) : Prop := R q ∨ ids ∧ Num tb q

/-- **The blocks `hs` in a slot** at the entry `m` of a claim: data memory off the claim's own bytes, and apart from each other. -/
structure HeldOk [Host] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (hs : List (BitVec 64 × Nat)) : Prop where
  each : ∀ b ∈ hs, b.1 ≠ 0 ∧ 0 < b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 ∧
    ∀ q, InRange b.1 b.2 q → ¬ AllocRd S R W m [] q
  apart : ∀ b ∈ hs, ∀ b' ∈ hs, b ≠ b' → Apart b.1 b.2 b'.1 b'.2

/-- Between its segments a claim that holds `bs` leaves in worker `w`'s slot the blocks `hs` from its entry, and adds only blocks of `bs`. -/
def SlotMid (K : Slots) (w : Nat) (hs bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  (∀ b ∈ hs, b ∈ K.H w d) ∧ ∀ b ∈ K.H w d, b ∈ hs ∨ b ∈ bs

/-- **The return of claim `c`**, entered at `m`, which keeps the blocks `bs`: `Slots.Done`, and the slot has all its blocks still. -/
def SlotEnd [Host] (K : Slots) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (c : Claim) (m : MachineData)
    (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ st.data.df = false ∧
    K.Done Q m c bs st.data.dmem ∧ ∀ b ∈ K.H c.worker m.dmem, b ∈ K.H c.worker st.data.dmem

/-- **The confined walk of a claim that uses its worker's slot**, with `N c` segment ends before the last, or to a stop. Outside the slot its bytes are
as in the memory `e` at the dispatch's start; the slot holds what earlier claims `ks` of the worker left. -/
def ClaimRunSlots [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (ids : Prop) (job : Job) (cell : BitVec 64) (J : BitVec 64 → Prop)
    (K : Slots) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (N : Claim → Nat)
    (stop : MachineState → Prop) (e : DataMem) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ m ks, ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m → GotSeen m S →
    (ids → NumSeen S J (tbs c.worker) c.worker m) → (∀ q, J q → (m.dmem.get? q).isSome) → HoleUnmapped m.dmem →
    (∀ q, (R c q ∨ W c q) ∧ ¬ K.V c.worker q → m.dmem.get? q = e.get? q) → K.I c.worker ks m.dmem →
    HeldOk S (RdNum ids (tbs c.worker) (R c)) (W c) m (K.H c.worker m.dmem) →
    AllocGo rt S (tbs c.worker) (RdNum ids (tbs c.worker) (R c)) (K.Wr W m c) m (SlotMid K c.worker (K.H c.worker m.dmem)) stop
      (SlotEnd K Q c m) (N c) [] ⟨m, job.entry⟩

/-- **The confined walk of a claim whose bytes hold its effect at its return**, where it holds no block. -/
def ClaimRunAlloc [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (ids : Prop) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (W R : Claim → BitVec 64 → Prop) (N : Claim → Nat)
    (stop : MachineState → Prop) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ m, ClaimPre S job cell Inv J (fun _ _ ↦ True) c m → GotSeen m S →
    (ids → NumSeen S J (tbs c.worker) c.worker m) → HoleUnmapped m.dmem →
    AllocGo rt S (tbs c.worker) (RdNum ids (tbs c.worker) (R c)) (W c) m (fun _ _ ↦ True) stop
      (fun bs st ↦ bs = [] ∧ ClaimEnd eff W c m st) (N c) [] ⟨m, job.entry⟩

/-- What such a claim reads of the job and of the GOT. -/
def RdGot [Host] (R : Claim → BitVec 64 → Prop) (c : Claim) (q : BitVec 64) : Prop := R c q ∨ HeapGot q

/-- **The job's bytes for such claims**: what a claim reads or writes, the job's bytes `J`, and the GOT slots of the runtime, are data memory off
what the pool uses and off the runtime's memory; the job's are as at the dispatch's start. -/
structure ClaimBytes [Host] (D : Disp) (J : BitVec 64 → Prop) (R W : Claim → BitVec 64 → Prop) : Prop where
  use : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → D.mem.get? q = D.m.dmem.get? q ∧ ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fixed : ∀ c q, ClaimOf D.T D.job.tasks c → W c q → ¬ D.Fixed q
  job : ∀ q, J q → D.mem.get? q = D.m.dmem.get? q ∧ ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  got : ∀ q, HeapGot q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

/-- `SlotUse.stay` for slots whose own bytes tell their blocks. -/
theorem Slots.stays {K : Slots} (h : ∀ w d d', (∀ q, K.V w q → d'.get? q = d.get? q) → K.H w d' = K.H w d) (w : Nat) (d₀ d d' : DataMem)
    (h1 : ∀ b ∈ K.H w d₀, b ∈ K.H w d) (h2 : ∀ q, K.V w q ∨ InWords (K.H w d₀) q → d'.get? q = d.get? q) : ∀ b ∈ K.H w d₀, b ∈ K.H w d' :=
  fun b hb ↦ h w d d' (fun q hq ↦ h2 q (.inl hq)) ▸ h1 b hb

/-- **What such a job shows of its slots** `K`, `e` the memory at the dispatch's start (`SlotJob`'s fields that do not speak of the machine): a
worker's slot is among the bytes that its claims write.

- `blocks`: the slot's blocks are read from its own bytes and from these blocks (a block may hold the address of another);
- `stay`: a memory that agrees with `d` on the slot and on the blocks that it held in `d₀` still has these blocks in the slot. Where the slot's own
  bytes tell its blocks, this is `Slots.stays`. -/
structure SlotUse (T n : Nat) (J : BitVec 64 → Prop) (K : Slots) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (e : DataMem) : Prop where
  apart : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, W c q → W c' q ∨ R c' q → c.worker = c'.worker ∧ K.V c.worker q
  mine : ∀ c w q, ClaimOf T n c → w < T → W c q → K.V w q → c.worker = w
  sub : ∀ c q, ClaimOf T n c → K.V c.worker q → W c q
  slot : ∀ w q, w < T → K.V w q → J q
  frame : ∀ c bs d d', ClaimOf T n c → Q c bs d →
    (∀ q, (R c q ∨ W c q) ∧ ¬ K.V c.worker q ∨ (∃ b ∈ bs, b ∉ K.H c.worker d ∧ InRange b.1 b.2 q) → d'.get? q = d.get? q) → Q c bs d'
  blocks : ∀ w d d', (∀ q, K.V w q ∨ InWords (K.H w d) q → d'.get? q = d.get? q) → K.H w d' = K.H w d
  stay : ∀ w d₀ d d', (∀ b ∈ K.H w d₀, b ∈ K.H w d) → (∀ q, K.V w q ∨ InWords (K.H w d₀) q → d'.get? q = d.get? q) → ∀ b ∈ K.H w d₀, b ∈ K.H w d' := by
    exact Slots.stays fun _ _ _ _ ↦ rfl
  keep : ∀ w ks d d', K.I w ks d → (∀ q, K.V w q ∨ InWords (K.H w d) q → d'.get? q = d.get? q) → K.I w ks d'
  init : ∀ w < T, K.H w e = [] ∧ K.I w [] e

/-- The slots `K`, whose blocks also lie in memory that the runtime could hand out at the dispatch's start. -/
def Slots.placed (K : Slots) (D : Disp) : Slots :=
  ⟨K.V, K.H, fun w ks d ↦ K.I w ks d ∧ ∀ b ∈ K.H w d, ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q⟩

/-- **The blocks in the hands of claim `c`'s worker** in memory `d`: the claim's `bs`, and its scratch's `line`. -/
structure ClaimHeld [Host] (D : Disp) (U : Prop) (c : Claim) (bs : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat)
    (tk : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  scr : ScratchAt d (scratchCell (D.tbs c.worker) D.off) line
  tok : tk = bs ++ lineTok line
  nodup : bs.Nodup
  apart : ∀ b ∈ bs, b ∉ lineTok line ∧ (U ∨ b ∉ lineTok (D.lines c.worker))

/-- **A claim's own bytes** `R` and `W`, without the blocks in its hands, for a segment from memory `d` with the ghost state `γ`: they are in the footprint of the
machine's claim (`R'`, `W'`), data memory, not the runtime's and in no block of the worker's; those that it writes are nobody else's. -/
structure OwnOk [Host] (D : Disp) (U : Prop) (R' W' : Claim → BitVec 64 → Prop) (R W : BitVec 64 → Prop) (c : Claim)
    (m0 : MachineData) (γ : Ghost) (d : DataMem) : Prop where
  rd : ∀ q, AllocRd D.S R W m0 [] q → (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok c.worker) q
  wr : ∀ q, W q ∨ scratchRet m0 D.S q → ¬ D.Id q ∧ ¬ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q ∧ GotApart q 1
  jrd : ∀ q, R q ∨ W q ∨ HeapGot q → jRd D U R' W' c m0 γ q
  jwr : ∀ q, W q → jWr D U W' c m0 γ q

/-- The boundaries of such a claim: its entry; the end of each segment but the last, with the rest of the walk; and its return. -/
structure AllocB [Host] (D : Disp) (U ids : Prop) (K : Slots) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (N : Claim → Nat) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  stk : rspOf m0 = D.stk c.worker
  pre : ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0
  num : ids → WordAt m0.dmem (D.idAt c.worker) 8 c.worker
  out : ∀ q, (R c q ∨ W c q) ∧ ¬ K.V c.worker q → m0.dmem.get? q = D.mem.get? q
  past : ∃ ks, (K.placed D).I c.worker ks m0.dmem
  held : ∃ bs line, ClaimHeld D U c bs line tk st.data.dmem ∧
    ((i = 0 ∧ bs = [] ∧ st.pc = D.job.entry ∧ (∃ d, st.data = { m0 with dmem := d }) ∧
        ∀ q, D.Local q ∨ R c q ∨ K.Wr W m0 c q → st.data.dmem.get? q = m0.dmem.get? q) ∨
      (0 < i ∧ i ≤ N c ∧ ∃ d, (∀ q, D.Local q ∨ R c q ∨ K.Wr W m0 c q → d.get? q = m0.dmem.get? q) ∧
        ∀ d', (∀ q, AllocRd D.S (RdNum ids (D.tbs c.worker) (R c)) (K.Wr W m0 c) m0 bs q → d'.get? q = st.data.dmem.get? q) →
          SlotMid K c.worker (K.H c.worker m0.dmem) bs d' ∧
          AllocGo D.rt D.S (D.tbs c.worker) (RdNum ids (D.tbs c.worker) (R c)) (K.Wr W m0 c) { m0 with dmem := d }
            (SlotMid K c.worker (K.H c.worker m0.dmem)) D.stop (SlotEnd K Q c { m0 with dmem := d }) (N c - i) bs
            ⟨{ st.data with dmem := d' }, st.pc⟩) ∨
      (N c < i ∧ bs = [] ∧ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
        ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker st.data.dmem))

end

public section

theorem Ran.refl {S : Nat} {W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} (d : DataMem) : Ran S W m bs d d :=
  ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩

theorem Ran.trans {S : Nat} {W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {d d' d'' : DataMem}
    (h : Ran S W m bs d d') (h' : Ran S W m bs d' d'') : Ran S W m bs d d'' :=
  ⟨fun q hq ↦ (h'.1 q hq).trans (h.1 q hq), fun q hq ↦ h'.2 q (h.2 q hq)⟩

theorem AllocCall.mono [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
    {bs : List (BitVec 64 × Nat)} {st : MachineState} {G G' : List (BitVec 64 × Nat) → MachineState → Prop}
    (h : AllocCall rt S tb R W m bs st G) (hG : ∀ bs' st', G bs' st' → G' bs' st') : AllocCall rt S tb R W m bs st G' := by
  cases h with
  | pause h => exact .pause fun d' hd ↦ hG _ _ (h d' hd)
  | tls h pc idx nw k => exact .tls h pc idx nw fun st' h1 h2 ↦ hG _ _ (k st' h1 h2)
  | malloc h pc pos k => exact .malloc h pc pos fun st' bs' h1 h2 ↦ hG _ _ (k st' bs' h1 h2)
  | calloc h pc pos k => exact .calloc h pc pos fun st' bs' h1 ↦ hG _ _ (k st' bs' h1)
  | memalign h pc al pos nw out k => exact .memalign h pc al pos nw out fun st' bs' h1 h2 ↦ hG _ _ (k st' bs' h1 h2)
  | free h pc mem arg k => exact .free h pc mem arg fun st' h1 ↦ hG _ _ (k st' h1)
  | realloc h pc mem arg pos k => exact .realloc h pc mem arg pos fun st' bs' h1 ↦ hG _ _ (k st' bs' h1)

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
  {Mid Mid' : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop}
  {End End' : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **A run inside a segment, then the rest of the walk.** -/
theorem AllocGo.run {k : Nat} {bs : List (BitVec 64 × Nat)} {st : MachineState}
    (h : Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs))
      (fun st1 ↦ stop st1 ∨ Ran S W m bs st.data.dmem st1.data.dmem ∧ AllocGo rt S tb R W m Mid stop End k bs st1) st) :
    AllocGo rt S tb R W m Mid stop End k bs st := by
  cases k <;> rw [AllocGo] at * <;> refine eventually_trans _ _ _ _ h fun st1 h1 ↦ ?_ <;> rcases h1 with h1 | ⟨hr, h1⟩
  all_goals first
    | exact .done _ (.inl h1)
    | (rw [AllocGo] at h1
       exact Eventually.monoR h1 fun _ h2 ↦ h2.imp_right fun h2 ↦ ⟨hr.trans h2.1, h2.2⟩)

theorem AllocGo.mono (hM : ∀ bs d, Mid bs d → Mid' bs d) (hE : ∀ bs st, End bs st → End' bs st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat))
    (st : MachineState), AllocGo rt S tb R W m Mid stop End k bs st → AllocGo rt S tb R W m Mid' stop End' k bs st
  | 0, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right (hE bs st1))
  | k + 1, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦
      ⟨hM _ _ h3.1, AllocGo.mono hM hE k bs' st' h3.2⟩)

/-- The same walk with a larger set of stops. -/
theorem AllocGo.mono_stop {stop' : MachineState → Prop} (hs : ∀ st, stop st → stop' st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat))
    (st : MachineState), AllocGo rt S tb R W m Mid stop End k bs st → AllocGo rt S tb R W m Mid stop' End k bs st
  | 0, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_left (hs st1)
  | k + 1, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp (hs st1) (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦ ⟨h3.1, AllocGo.mono_stop hs k bs' st' h3.2⟩)

/-- **More segment ends than the walk has calls**: the claim pauses first. -/
theorem AllocGo.pad {k : Nat} {bs : List (BitVec 64 × Nat)} : ∀ (j : Nat) (st : MachineState),
    (∀ d', (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) → Mid bs d' ∧
      AllocGo rt S tb R W m Mid stop End k bs ⟨{ st.data with dmem := d' }, st.pc⟩) → AllocGo rt S tb R W m Mid stop End (k + j) bs st
  | 0, _, h => (h _ fun _ _ ↦ rfl).2
  | j + 1, st, h => by
    rw [show k + (j + 1) = (k + j) + 1 from rfl, AllocGo]
    exact .done _ (.inr ⟨.refl _, .pause fun d' hd ↦ ⟨(h d' hd).1, AllocGo.pad j _ fun d'' hd'' ↦
      h d'' fun q hq ↦ (hd'' q hq).trans (hd q hq)⟩⟩)

end

theorem ClaimRunAlloc.mono_stop [H : Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {N : Claim → Nat} {stop stop' : MachineState → Prop} (hs : ∀ st, stop st → stop' st)
    (h : ClaimRunAlloc rt S T tbs ids job cell Inv J eff W R N stop) : ClaimRunAlloc rt S T tbs ids job cell Inv J eff W R N stop' := fun c hc m h1 h2 h3 h4 ↦
  AllocGo.mono_stop hs _ _ _ (h c hc m h1 h2 h3 h4)

theorem ClaimRunSlots.mono_stop [H : Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {cell : BitVec 64} {J : BitVec 64 → Prop} {K : Slots}
    {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat} {stop stop' : MachineState → Prop} {e : DataMem} (hs : ∀ st, stop st → stop' st)
    (h : ClaimRunSlots rt S T tbs ids job cell J K R W Q N stop e) : ClaimRunSlots rt S T tbs ids job cell J K R W Q N stop' e := fun c hc m ks h1 h2 h3 h4 h5 h6 h7 h8 ↦
  AllocGo.mono_stop hs _ _ _ (h c hc m ks h1 h2 h3 h4 h5 h6 h7 h8)

/-- No claim writes those slots. -/
theorem HeapGot.fixed [Host] {D : Disp} {q : BitVec 64} (h : HeapGot q) : D.Fixed q := by
  obtain ⟨l, hl, -, h⟩ := h
  exact .inr (.inr (.inr (.inr (.inr (.inl fun ha ↦ ha l hl (q - gotAddr l).toNat h (by
    rw [BarFix.at_off]; exact BarFix.self q))))))

/-- **A dispatch of the pool** gives those facts. -/
theorem JobOk.bytes [Host] {D : Disp} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} (hJ : JobOk D J R W) (E : EntryAt D)
    (hB : BarFix D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) : ClaimBytes D J R W where
  use c q hc hq := by
    obtain ⟨h1, h2, h3⟩ := hJ.use E hB P hc hq
    exact ⟨h2, h1, h3⟩
  fixed c q hc hq := (hJ.writes c q hc hq).2
  job q hq := by
    obtain ⟨h1, h2, h3, h4⟩ := hJ.job E P hq
    obtain ⟨-, -, h5, h6⟩ := hJ.off q hq
    exact ⟨h2, h1, h3, h4, h5, fun w hw hc ↦ h6.2.2 w hw (.inl hc)⟩
  got q h := by
    obtain ⟨h1, h2, h3⟩ := E.fix q h.fixed
    obtain ⟨l, hl, hne, hin⟩ := id h
    have hm : (D.m.dmem.get? q).isSome := BarFix.mapped (E.rt.2.2.1 l hl).1.1 hin
    exact ⟨fun hl' ↦ ((E.ok P).loc q hl').1.2.1 l hl (q - gotAddr l).toNat hin (by rw [BarFix.at_off]; exact BarFix.self q), P.mapped hm,
      fun hr ↦ h2 (P.rtMem hr), hB.got l hl hne q hin, h3⟩

section
variable [Host] {D : Disp} {U : Prop} {R' W' : Claim → BitVec 64 → Prop} {Q' : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
  {n : Claim → Nat} {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {R W : BitVec 64 → Prop}
  {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **A run to an allocator call, to the end of the claim, or to another end `X` is one segment of the machine's claim**, from the ghost state's own runtime state:
at a call it is the call that ends the segment, and each return is the next boundary (`hmid`); at the end (`last`) the claim is at its last boundary (`hend`). -/
theorem AllocCall.seg (O : LocalJob.EntryOk D) {c : Claim} {m0 : MachineData} {d0 : DataMem} {i : Nat} {γ : Ghost} {st : MachineState}
    {bs : List (BitVec 64 × Nat)} {line : BitVec 64 × Nat} {last : Prop} {G : List (BitVec 64 × Nat) → MachineState → Prop}
    {X : MachineState → Prop} (hco : ClaimOf D.T D.job.tasks c)
    (hgo : Eventually (RunStepIn Host.exe D.rt.loose (AllocRd D.S R W m0 bs) (AllocWr D.S W m0 bs))
      (fun st1 ↦ D.stop st1 ∨ Ran D.S W m0 bs st.data.dmem st1.data.dmem ∧ (last ∧ End bs st1 ∨
        ¬ last ∧ AllocCall D.rt D.S (D.tbs c.worker) R W { m0 with dmem := d0 } bs st1 G ∨ X st1)) st)
    (hh : ClaimHeld D U c bs line (γ.tok c.worker) st.data.dmem) (hown : OwnOk D U R' W' R W c m0 γ st.data.dmem)
    (hg : GhostOk D.rt D.T γ st.data.dmem)
    (hpl : ∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q)
    (hsrc : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q)
    (htok : ¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ.tok c.worker)
    (hhu : ∀ p, InHole p → (st.data.dmem.get? p).isNone)
    (hmid : ¬ last → i + 1 ≠ n c ∧ ∀ bs' tk' st', ClaimHeld D U c bs' line tk' st'.data.dmem →
      (∀ d', (∀ q, AllocRd D.S R W m0 bs' q → d'.get? q = st'.data.dmem.get? q) → G bs' ⟨{ st'.data with dmem := d' }, st'.pc⟩) →
      B c m0 (i + 1) tk' st')
    (hend : last → ∀ st', End bs st' → ClaimHeld D U c [] line (lineTok line) st'.data.dmem →
      i + 1 = n c ∧ B c m0 (i + 1) (lineTok line) st' ∧ Q' c bs st'.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨ Ran D.S W m0 bs st.data.dmem st₁.data.dmem ∧ X st₁ ∨
        SegPost D U False W' Q' n B c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn (D.rt.at γ.rt) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) st₁ (SegPost D U False W' Q' n B c m0 i γ st) ∨
        ReallocIn (D.rt.at γ.rt) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) st₁ (SegPost D U False W' Q' n B c m0 i γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) D.stop st₁
          (SegPost D U False W' Q' n B c m0 i γ st fun _ ↦ False)) st := by
  obtain ⟨hline, htk, hnd, hap⟩ := hh
  have hw : c.worker < D.T := hco.2.2
  have rd_cases : ∀ {l : List (BitVec 64 × Nat)} {q}, AllocRd D.S R W m0 l q → AllocRd D.S R W m0 [] q ∨ InWords l q := by
    rintro l q (h | h | h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inr h
  have cell_rt : ∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → ¬ RtMem D.σ D.T D.lines D.mem q :=
    fun q h h' ↦ O.cell_src hw h (src_iff.2 h')
  have bs_tok : ∀ b ∈ bs, b ∈ γ.tok c.worker := fun b h ↦ htk ▸ List.mem_append_left _ h
  have words_tok : ∀ q, InWords bs q → InWords (γ.tok c.worker) q := fun q ⟨b, h, h'⟩ ↦ ⟨b, bs_tok b h, h'⟩
  have live : ∀ b ∈ γ.tok c.worker, b ∈ γ.rt.live := hg.2.1 _ hw
  have plM : ∀ q, AllocRd D.S R W m0 bs q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q := by
    intro q h
    rcases rd_cases h with h | ⟨b, h, h'⟩
    · exact ⟨(hown.rd q h).1, (hown.rd q h).2.1⟩
    · refine ⟨LocalJob.mapped_at (hg.1.2.1.2.2 b (live b (bs_tok b h))).1 h', ?_⟩
      have := hg.1.2.1.1 b (live b (bs_tok b h)) (q - b.1).toNat h'
      rwa [BarFix.at_off] at this
  have hRd : ∀ q, AllocRd D.S R W m0 bs q → jRd D U R' W' c m0 γ q := by
    rintro q (h | h | h | h | ⟨b, h, h'⟩)
    · exact hown.jrd q (.inl h)
    · exact hown.jrd q (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact hown.jrd q (.inr (.inr h))
    · exact .inr (.inr (.inr (.inr (.inr ⟨b, bs_tok b h, (hap b h).2, h'⟩))))
  have hWr : ∀ q, AllocWr D.S W m0 bs q → jWr D U W' c m0 γ q := by
    rintro q (h | h | ⟨b, h, h'⟩)
    · exact hown.jwr q h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨b, bs_tok b h, (hap b h).2, h'⟩))
  have hWid : ∀ q, AllocWr D.S W m0 bs q → ¬ D.Id q := by
    rintro q (h | h | h) hid
    · exact (hown.wr q (.inl h)).1 hid
    · exact (hown.wr q (.inr h)).1 hid
    · exact O.loc_src (.inr (.inl hid)) (src_iff.2 (hsrc q (words_tok q h)))
  have hWcell : ∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → ¬ AllocWr D.S W m0 bs q := by
    rintro q hq (h | h | h)
    · exact (hown.wr q (.inl h)).2.1 hq
    · exact (hown.wr q (.inr h)).2.1 hq
    · exact cell_rt q hq (hsrc q (words_tok q h))
  have hWgot : ∀ q, AllocWr D.S W m0 bs q → GotApart q 1 := by
    rintro q (h | h | ⟨b, h, h'⟩)
    · exact (hown.wr q (.inl h)).2.2
    · exact (hown.wr q (.inr h)).2.2
    · exact fun l hl i hi hin ↦ hg.1.2.2.2.1 b (live b (bs_tok b h)) l hl i hi (by rw [BarFix.one hin]; exact h')
  have wr_rd : ∀ q, AllocWr D.S W m0 bs q → AllocRd D.S R W m0 bs q := fun q h ↦ .inr (h.imp_right (Or.imp_right .inr))
  have line_at : ∀ {d : DataMem} {tk' : List (BitVec 64 × Nat)}, (∀ b ∈ tk', Mapped d b.1 b.2) → (∀ b ∈ lineTok line, b ∈ tk') →
      (∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → d.get? q = st.data.dmem.get? q) →
      ScratchAt d (scratchCell (D.tbs c.worker) D.off) line := fun hm hsub he ↦
    LocalJob.scratchAt_congr hline he
      (LocalJob.mapped_line (γ := ⟨D.σ, fun _ ↦ lineTok line, fun _ ↦ False⟩) (w := 0) rfl fun b hb ↦ hm b (hsub b hb))
  -- What a segment leaves alone.
  have str : ∀ {d' : DataMem}, Ran D.S W m0 bs st.data.dmem d' →
      (∀ q, (st.data.dmem.get? q).isSome = false ∨ γ.rt.own q → d'.get? q = st.data.dmem.get? q) ∧ GhostOk D.rt D.T γ d' := by
    intro d' ⟨hso, hk⟩
    have touch : ∀ q, (st.data.dmem.get? q).isSome = false ∨ γ.rt.own q → d'.get? q = st.data.dmem.get? q := by
      refine fun q hq ↦ hso q fun h ↦ ?_
      obtain ⟨a1, a2⟩ := plM q (wr_rd q h)
      exact hq.elim (fun h ↦ by rw [a1] at h; cases h) a2
    exact ⟨touch, LocalJob.ghostOk_congr hg (fun q hq ↦ touch q (.inr hq)) hk fun l hl i hi ↦ hso _ fun h ↦
      hWgot _ h l hl i hi (BarFix.self _)⟩
  have none_st : ∀ {q : BitVec 64}, (st.data.dmem.get? q).isNone → (st.data.dmem.get? q).isSome = false := fun hn ↦ by
    rw [← Option.not_isSome] at hn; simpa using hn
  refine Eventually.monoR (Eventually.of_imp (fun s P h ↦ runStepIn_mono hRd hWr h) hgo) fun st1 h ↦ h.imp_right fun ⟨hst, h⟩ ↦ ?_
  rcases h with ⟨hlast, he⟩ | ⟨hlast, hcall⟩ | hx
  rotate_left 2
  · exact .inl ⟨hst, hx⟩
  · refine .inr (.inl ?_)
    obtain ⟨touch, hg'⟩ := str hst
    have etok : (⟨γ.rt, fun v ↦ if v = c.worker then lineTok line else γ.tok v, γ.gone⟩ : Ghost).tok c.worker = lineTok line := ite_eq_left rfl
    have ltok : ∀ b ∈ lineTok line, b ∈ γ.tok c.worker := fun b hb ↦ htk ▸ List.mem_append_right _ hb
    have tsub : ∀ v, ∀ b ∈ (⟨γ.rt, fun v ↦ if v = c.worker then lineTok line else γ.tok v, γ.gone⟩ : Ghost).tok v, b ∈ γ.tok v := fun v b hb ↦ by
      by_cases e : v = c.worker
      · subst e; rw [etok] at hb; exact ltok b hb
      · rwa [show (⟨γ.rt, fun v ↦ if v = c.worker then lineTok line else γ.tok v, γ.gone⟩ : Ghost).tok v = γ.tok v from ite_eq_right e] at hb
    obtain ⟨hin, hB, hQ⟩ := hend hlast st1 he ⟨line_at (tk' := γ.tok c.worker) (fun b hb ↦ (hg'.1.2.1.2.2 b (live b hb)).1) ltok
      fun q hq ↦ hst.1 q (hWcell q hq), rfl, List.nodup_nil, fun _ h ↦ (nomatch h)⟩
    refine ⟨⟨γ.rt, fun v ↦ if v = c.worker then lineTok line else γ.tok v, γ.gone⟩, bs, (congrArg (fun t ↦ B c m0 (i + 1) t st1) etok).mpr hB,
      ⟨hg'.1, fun v hv b hb ↦ hg.2.1 v hv b (tsub v b hb), fun v hv v' hv' hne b hb hb' ↦ hg.2.2.1 v hv v' hv' hne b (tsub v b hb) (tsub v' b hb'),
        hg.2.2.2⟩, ⟨fun q _ h ↦ hst.2 q h, fun v hv ↦ ite_eq_right hv, fun b hb ↦ .inl hb, fun q hq ↦ .inl hq, fun b hb hn ↦ absurd hb hn,
        fun b hb ↦ .inl (tsub _ b hb), fun q hq ↦ .inl hq, rfl, rfl⟩, fun _ h ↦ h.elim, fun hu b hb ↦ ?_, False.elim, fun q hq ↦ .inl hq,
      fun b hb h ↦ ?_, fun b hb ↦ ⟨live b (bs_tok b hb), fun h ↦ (hap b hb).1 (etok ▸ h), .inr (bs_tok b hb)⟩, fun p _ hn ↦ ?_,
      fun q hq ↦ hst.1 q fun h ↦ hq (.inl ⟨hWr q h, hWid q h⟩), ?_⟩
    · rw [etok]
      have := htok hu b hb
      rw [htk] at this
      exact (List.mem_append.1 this).resolve_left fun h ↦ (hap b h).2.elim hu fun h' ↦ h' hb
    · have := h.resolve_left fun h ↦ h hb
      rw [htk] at this
      rw [etok]
      exact List.mem_append.1 this
    · rw [touch p (.inl (none_st hn))]; exact hn
    · rw [ite_eq_left hin]; exact hQ
  · obtain ⟨hne, hmid⟩ := hmid hlast
    refine .inr ?_
    obtain ⟨touch, hg1⟩ := str hst
    have hX : ∀ q, AllocWr D.S W m0 bs q → jWr D U W' c m0 γ q ∧ ¬ D.Id q := fun q hq ↦ ⟨hWr q hq, hWid q hq⟩
    have hole : ∀ {m' : MachineData}, HoleKept st1.data m' → ∀ p, InHole p → (st.data.dmem.get? p).isNone → (m'.dmem.get? p).isNone :=
      fun hh p hp hn ↦ hh p hp (by rw [touch p (.inl (none_st hn))]; exact hn)
    -- A block of data memory after a call is off the hole.
    have off_hole : ∀ {m' : MachineData} {p : BitVec 64} {sz : Nat}, HoleKept st1.data m' → Mapped m'.dmem p sz → NoWrap p sz →
        ∀ q, InRange p sz q → ¬ InHole q := fun hh hm _ q hq hq' ↦ by
      have h1 := hole hh q hq' (hhu q hq')
      rw [← Option.not_isSome, LocalJob.mapped_at hm hq] at h1
      cases h1
    -- What a call with the stack `S'` asks, and what it leaves alone, which was given the bytes `G`.
    have hpre : ∀ {S'}, HeapCall D.rt D.S S' { m0 with dmem := d0 } st1 → RtPre D.rt S' γ.rt st1.data ∧
        ∀ q, scratchRet st1.data S' q → AllocWr D.S W m0 bs q := fun {S'} hat ↦
      have hs : ∀ q, scratchRet st1.data S' q → AllocWr D.S W m0 bs q := fun q hq ↦ .inr (.inl (hat.sub q hq))
      ⟨⟨hat.stack, hg1.1.1, hg1.1.2.1, fun q hq ↦ (plM q (wr_rd q (hs q hq))).2, hg1.1.2.2,
        fun l hl i hi h ↦ hWgot _ (hs _ h) l hl i hi (BarFix.self _)⟩, hs⟩
    have off : ∀ {S' : Nat} {G : BitVec 64 → Prop} {d' : DataMem}, SameOutside st1.data.dmem d'
          (fun q ↦ γ.rt.own q ∨ scratch st1.data S' q ∨ G q ∨ (st1.data.dmem.get? q).isNone) → ∀ q,
        (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q → ¬ scratch st1.data S' q → ¬ G q → d'.get? q = st1.data.dmem.get? q := by
      refine fun hso q hq hs hG ↦ hso q ?_
      rintro (h | h | h | h)
      · exact hq.2 h
      · exact hs h
      · exact hG h
      · rw [← Option.not_isSome, hst.2 q hq.1] at h; cases h
    have cellOff : ∀ {S' : Nat} {G : BitVec 64 → Prop} {d' : DataMem}, (∀ q, scratchRet st1.data S' q → AllocWr D.S W m0 bs q) →
        SameOutside st1.data.dmem d' (fun q ↦ γ.rt.own q ∨ scratch st1.data S' q ∨ G q ∨ (st1.data.dmem.get? q).isNone) →
        (∀ q, G q → AllocWr D.S W m0 bs q) → ∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q →
        d'.get? q = st.data.dmem.get? q := fun hs hso hG q hq ↦ by
      obtain ⟨a1, a2, -⟩ := hpl q (O.cell_mapped hw hq) (cell_rt q hq)
      exact (off hso q ⟨a1, a2⟩ (fun h ↦ hWcell q hq (hs q (BarFix.toRet h))) fun h ↦ hWcell q hq (hG q h)).trans
        (hst.1 q (hWcell q hq))
    -- The next boundary, at which the claim holds the blocks `bs'`.
    have next : ∀ {bs' : List (BitVec 64 × Nat)} {γ' : Ghost} {st' : MachineState}, GhostOk D.rt D.T γ' st'.data.dmem →
        γ'.tok c.worker = bs' ++ lineTok line → bs'.Nodup → (∀ b ∈ bs', b ∉ lineTok line ∧ (U ∨ b ∉ lineTok (D.lines c.worker))) →
        (∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) →
        (∀ d', (∀ q, AllocRd D.S R W m0 bs' q → d'.get? q = st'.data.dmem.get? q) → G bs' ⟨{ st'.data with dmem := d' }, st'.pc⟩) →
        B c m0 (i + 1) (γ'.tok c.worker) st' := fun hg' htk' hnd' hap' hcl hn ↦
      hmid _ _ _ ⟨line_at (fun b hb ↦ (hg'.1.2.1.2.2 b (hg'.2.1 _ hw b hb)).1)
        (fun b hb ↦ htk' ▸ List.mem_append_right _ hb) hcl, htk', hnd', hap'⟩ hn
    -- The call's return in every memory that agrees on the claim's bytes.
    have back : ∀ {S' : Nat} {G X : BitVec 64 → Prop} {bs' : List (BitVec 64 × Nat)} {st' : MachineState} {d' : DataMem},
        st'.pc = retOf st1.data → rspOf st'.data = rspOf st1.data + 8#64 →
        (∀ g, calleeSaved g = true → st'.data.regs.get64 g = st1.data.regs.get64 g) → st'.data.df = false →
        SameOutside st1.data.dmem st'.data.dmem
          (fun q ↦ γ.rt.own q ∨ scratch st1.data S' q ∨ G q ∨ (st1.data.dmem.get? q).isNone) →
        (∀ q, AllocRd D.S R W m0 bs' q → (st1.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome) →
        (∀ q, AllocRd D.S R W m0 bs' q → AllocRd D.S R W m0 bs q ∧ (G q → X q)) →
        (∀ q, AllocRd D.S R W m0 bs' q → d'.get? q = st'.data.dmem.get? q) →
        CallBack D.S S' R W { m0 with dmem := d0 } bs' X st1 ⟨{ st'.data with dmem := d' }, st'.pc⟩ :=
      fun {_ _ _ _ _ d'} h1 h2 h3 h4 hso hkp hG hd' ↦ ⟨h1, h2, h3, h4,
        fun q hq hs hx ↦ (hd' q hq).trans (off hso q (plM q (hG q hq).1) hs fun h ↦ hx ((hG q hq).2 h)), fun q hq hm ↦ by
          show (d'.get? q).isSome
          rw [hd' q hq]
          exact hkp q hq hm⟩
    -- A block that the runtime had, or unmapped memory, is off the claim's bytes and none of the live blocks.
    have fresh : ∀ {p : BitVec 64} {n : Nat}, 0 < n → (∀ q, InRange p n q → γ.rt.own q ∨ (st1.data.dmem.get? q).isNone) →
        (∀ q, InRange p n q → ¬ AllocRd D.S R W m0 bs q) ∧ (p, n) ∉ γ.rt.live := by
      intro p n hpos hsr
      have hoff : ∀ q, InRange p n q → ¬ ((st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q) := by
        rintro q hq ⟨h1, h2⟩
        rcases hsr q hq with h | h
        · exact h2 h
        · rw [← Option.not_isSome, hst.2 q h1] at h; cases h
      refine ⟨fun q hq h ↦ hoff q hq (plM q h), fun h ↦ ?_⟩
      have h0 : InRange p n p := by simpa [InRange] using hpos
      have h1 := hg.1.2.1.1 _ h 0 hpos
      simp only [BitVec.add_zero] at h1
      exact hoff _ h0 ⟨LocalJob.mapped_at (hg.1.2.1.2.2 _ h).1 h0, h1⟩
    -- A call that hands out the block `(p, n)`.
    have give : ∀ {S' : Nat} {X : BitVec 64 → Prop} {p : BitVec 64} {sz : Nat} {σ' : RtState} {st' : MachineState}, 0 < sz →
        (∀ q, InRange p sz q → γ.rt.own q ∨ (st1.data.dmem.get? q).isNone) →
        RtCuts.CutOk D.rt D.T c.worker γ (RtCuts.handOut γ c.worker (p, sz) σ') st.data.dmem st'.data.dmem (AllocWr D.S W m0 bs) (fun _ ↦ False) →
        (p, sz) ∈ σ'.live → HoleKept st1.data st'.data →
        (∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) →
        (∀ d', (∀ q, AllocRd D.S R W m0 bs q → d'.get? q = st'.data.dmem.get? q) →
          CallBack D.S S' R W { m0 with dmem := d0 } bs X st1 ⟨{ st'.data with dmem := d' }, st'.pc⟩) →
        (∀ d', CallBack D.S S' R W { m0 with dmem := d0 } bs X st1 ⟨{ st'.data with dmem := d' }, st'.pc⟩ →
          NewBlock D.S R W { m0 with dmem := d0 } bs d' p sz →
          (∀ q, AllocRd D.S R W m0 ((p, sz) :: bs) q → d'.get? q = st'.data.dmem.get? q) → G ((p, sz) :: bs) ⟨{ st'.data with dmem := d' }, st'.pc⟩) →
        SegPost D U False W' Q' n B c m0 i γ st (fun _ ↦ False) st' := by
      intro S' X p sz σ' st' hpos hsr cut hl hhole hcl hbk hn
      obtain ⟨hoff, hfresh⟩ := fresh hpos hsr
      have hnl := cut.ghost.1.2.1.2.2 _ hl
      have etok : (RtCuts.handOut γ c.worker (p, sz) σ').tok c.worker = (p, sz) :: γ.tok c.worker := ite_eq_left rfl
      refine cut.segPost hX (next cut.ghost (bs' := (p, sz) :: bs) (by rw [etok, htk]; rfl)
        (List.nodup_cons.2 ⟨fun h ↦ hfresh (live _ (bs_tok _ h)), hnd⟩) (fun b hb ↦ ?_) hcl fun d' hd' ↦ hn d' (hbk d' fun q hq ↦ hd' q ?_) ?_ hd')
        (fun hu b hb ↦ etok ▸ List.mem_cons_of_mem _ (htok hu b hb)) False.elim (hole hhole) hne
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨fun h ↦ hfresh (live _ (htk ▸ List.mem_append_right _ h)),
            (Classical.em U).imp_right fun hu h ↦ hfresh (live _ (htok hu _ h))⟩
        · exact hap b hb
      · exact hq.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨b, h, h'⟩ ↦ ⟨b, List.mem_cons_of_mem _ h, h'⟩)))
      · exact ⟨hnl.2.2.1, hpos, fun j hj ↦ by
          rw [hd' _ (.inr (.inr (.inr (.inr ⟨_, List.mem_cons_self, inRange_ofNat hj (by have := hnl.2.2.2.1; omega)⟩))))]
          exact hnl.1 j hj, hnl.2.1, hnl.2.2.2.2.2, hoff, hnl.2.2.2.1, off_hole hhole hnl.1 hnl.2.1, cut.ghost.1.2.2.2.1 _ hl⟩
    -- A call that hands out nothing and takes nothing.
    have quiet : ∀ {S' : Nat} {σ' : RtState} {st' : MachineState}, HeapCall D.rt D.S S' { m0 with dmem := d0 } st1 →
        RtPost D.rt S' γ.rt σ' (fun _ ↦ False) st1.data st'.data → σ'.live = γ.rt.live → HoleKept st1.data st'.data →
        st'.pc = retOf st1.data → rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
        (∀ d', CallBack D.S S' R W { m0 with dmem := d0 } bs (fun _ ↦ False) st1 ⟨{ st'.data with dmem := d' }, st'.pc⟩ → G bs ⟨{ st'.data with dmem := d' }, st'.pc⟩) →
        SegPost D U False W' Q' n B c m0 i γ st (fun _ ↦ False) st' := by
      intro S' σ' st' hat ⟨⟨hr', hkp⟩, hinv', hla', hso', hown', hgot', hthr⟩ hlive hhole hpc' hsp' hdf' hn
      have hs := (hpre hat).2
      have cut := RtCuts.quiet_core (w := c.worker) hg hst.2 hst.1 (fun q hq ↦ hs q (BarFix.toRet hq))
        (fun q ho ↦ hkp q fun h ↦ h.elim ho False.elim) ⟨hinv', hla', hgot'⟩ hso' hown' hthr hlive
      exact cut.segPost hX (next cut.ghost htk hnd hap (cellOff hs hso' fun _ h ↦ h.elim) fun d' hd' ↦
        hn d' (back hpc' hsp' hr' hdf' hso' (fun q hq ↦ hkp q fun h ↦ h.elim (plM q hq).2 False.elim) (fun q hq ↦ ⟨hq, id⟩) hd'))
        htok False.elim (hole hhole) hne
    -- What the claim keeps when the block `b` that it holds is given back.
    have rest : ∀ {b : BitVec 64 × Nat} {nb : List (BitVec 64 × Nat)} {σ' : RtState} {d' : DataMem} {fr : BitVec 64 → Prop}, b ∈ bs →
        RtCuts.CutOk D.rt D.T c.worker γ (RtCuts.swapOut γ c.worker b nb σ') st.data.dmem d' (AllocWr D.S W m0 bs) fr →
        (∀ q, InRange b.1 b.2 q → fr q ∨ InWords nb q) →
        (RtCuts.swapOut γ c.worker b nb σ').tok c.worker = nb ++ (bs.erase b ++ lineTok line) ∧
        (∀ b' ∈ lineTok (D.lines c.worker), ¬ U → b' ∈ (RtCuts.swapOut γ c.worker b nb σ').tok c.worker) ∧
        (∀ q, AllocRd D.S R W m0 (bs.erase b) q → AllocRd D.S R W m0 bs q) := by
      intro b nb σ' d' fr hbm cut hfr
      have e : (RtCuts.swapOut γ c.worker b nb σ').tok c.worker = nb ++ (γ.tok c.worker).filter (fun b' ↦ decide (b' ≠ b)) := ite_eq_left rfl
      refine ⟨?_, fun b' hb' hu ↦ ?_, fun q hq ↦ hq.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨b, h, h'⟩ ↦
        ⟨b, List.mem_of_mem_erase h, h'⟩)))⟩
      · rw [e, htk, List.filter_append, hnd.erase_eq_filter]
        congr 2
        exact List.filter_eq_self.2 fun b' hb' ↦ decide_eq_true fun e ↦ (hap b hbm).1 (e ▸ hb')
      · rw [e]
        exact List.mem_append_right _ (List.mem_filter.2 ⟨htok hu b' hb', decide_eq_true fun e ↦ (hap b hbm).2.elim hu fun h ↦ h (e ▸ hb')⟩)
    cases hcall with
    | pause hn =>
      have cut : RtCuts.CutOk D.rt D.T c.worker γ γ st.data.dmem st1.data.dmem (AllocWr D.S W m0 bs) fun _ ↦ False :=
        ⟨hg1, ⟨fun q _ hq ↦ hst.2 q hq, fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, fun _ hb hn ↦ absurd hb hn,
          fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, rfl, rfl⟩, fun _ hq ↦ hq.elim, fun _ hq ↦ .inl hq,
          fun _ hb hb' ↦ hb'.resolve_left fun h ↦ h hb, fun q hq ↦ hst.1 q fun h ↦ hq (.inl h)⟩
      exact .inl (cut.segPost hX (next hg1 htk hnd hap (fun q hq ↦ hst.1 q (hWcell q hq)) fun d' hd' ↦ hn d' hd') htok False.elim
        (hole fun _ _ h ↦ h) hne)
    | @tls S' hat hpc idx nw hn =>
      obtain ⟨hp, hs⟩ := hpre hat
      refine .inr (.inr (.inr (.inl ⟨S', γ.rt, ⟨hat.budget, rfl⟩, hpc, hp,
        fun j hj ↦ hst.2 _ (plM _ (.inl (idx _ (inRange_ofNat hj (by decide))))).1, nw, hat.df,
        fun q hq ↦ hRd q (hq.elim (fun h ↦ wr_rd q (hs q h)) fun h ↦ .inl (idx q h)), fun q hq ↦ hWr q (hs q hq), fun st' hret ↦ ?_⟩)))
      obtain ⟨hpc', hsp', ⟨σ', hpost, hlive, hax, hhole⟩, hdf'⟩ := hret
      exact quiet hat hpost hlive hhole hpc' hsp' hdf' fun d' hb ↦ hn _ hb hax
    | @malloc S' hat hpc hpos hn =>
      obtain ⟨hp, hs⟩ := hpre hat
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨S', γ.rt, ⟨hat.budget, rfl⟩, hpc, hp, hpos, hat.df,
        fun q hq ↦ ⟨hRd q (wr_rd q (hs q hq)), hWr q (hs q hq)⟩, fun st' hret ↦ ?_⟩))))))
      obtain ⟨hpc', hsp', ⟨σ', hpost, hcase, hhole⟩, hdf'⟩ := hret
      rcases hcase with ⟨hax, hlive⟩ | ⟨hax, hH, hal, hlive⟩
      · exact quiet hat hpost hlive.1 hhole hpc' hsp' hdf' fun d' hb ↦ hn _ bs hb (.inl ⟨hax, rfl, hlive.2⟩)
      · obtain ⟨⟨hr', hkp⟩, hinv', hla', hso', hown', hgot', hthr⟩ := hpost
        have hsr := fun q ↦ RtCuts.handed_src (q := q) hH
        have cut := RtCuts.malloc_core (w := c.worker) hg hst.2 hst.1 (fun q hq ↦ hs q (BarFix.toRet hq))
          (fun q ho ↦ hkp q fun h ↦ h.elim ho False.elim) ⟨hinv', hla', hgot'⟩ hso' hown' hthr hlive hsr
        exact give (S' := S') (X := fun _ ↦ False) hpos (fun q hq ↦ (hsr q hq).imp_right fun h ↦ h.resolve_right id) cut
          (hlive ▸ List.mem_cons_self) hhole (cellOff hs hso' fun _ h ↦ h.elim)
          (fun d' hd' ↦ back hpc' hsp' hr' hdf' hso' (fun q hq ↦ hkp q fun h ↦ h.elim (plM q hq).2 False.elim) (fun q hq ↦ ⟨hq, id⟩) hd')
          fun d' hb hnb _ ↦ hn _ _ hb (.inr ⟨hnb, hal, rfl⟩)
    | @calloc S' hat hpc hpos hn =>
      obtain ⟨hp, hs⟩ := hpre hat
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨S', γ.rt, ⟨hat.budget, rfl⟩, hpc, hp, hpos, hat.df,
        fun q hq ↦ ⟨hRd q (wr_rd q (hs q hq)), hWr q (hs q hq)⟩, fun st' hret ↦ ?_⟩))))))
      obtain ⟨hpc', hsp', ⟨σ', ⟨hpost, hcase, hhole⟩, hz⟩, hdf'⟩ := hret
      rcases hcase with ⟨hax, hlive⟩ | ⟨hax, hH, hal, hlive⟩
      · exact quiet hat hpost hlive.1 hhole hpc' hsp' hdf' fun d' hb ↦ hn _ bs ⟨hb, .inl ⟨hax, rfl, hlive.2⟩⟩
      · obtain ⟨⟨hr', hkp⟩, hinv', hla', hso', hown', hgot', hthr⟩ := hpost
        have hsr := fun q ↦ RtCuts.handed_src (q := q) hH
        have cut := RtCuts.malloc_core (w := c.worker) hg hst.2 hst.1 (fun q hq ↦ hs q (BarFix.toRet hq))
          (fun q ho ↦ hkp q fun h ↦ h.elim ho False.elim) ⟨hinv', hla', hgot'⟩ hso' hown' hthr hlive hsr
        exact give (S' := S') (X := fun _ ↦ False) hpos (fun q hq ↦ (hsr q hq).imp_right fun h ↦ h.resolve_right id) cut
          (hlive ▸ List.mem_cons_self) hhole (cellOff hs hso' fun _ h ↦ h.elim)
          (fun d' hd' ↦ back hpc' hsp' hr' hdf' hso' (fun q hq ↦ hkp q fun h ↦ h.elim (plM q hq).2 False.elim) (fun q hq ↦ ⟨hq, id⟩) hd')
          fun d' hb hnb hd' ↦ hn _ _ ⟨hb, .inr ⟨hnb, hal, fun j hj ↦ (hd' _ (.inr (.inr (.inr (.inr ⟨_, List.mem_cons_self,
            inRange_ofNat (by simpa using hj) (by have := hnb.top; omega)⟩))))).trans ((hz hax).2 j hj), rfl⟩⟩
    | @memalign S' hat hpc hal hpos nw out hn =>
      obtain ⟨hp, hs⟩ := hpre hat
      have hout : ∀ q, InRange (reg st1.data .rdi) 8 q → AllocWr D.S W m0 bs q := fun q hq ↦ (out q hq).1
      have hob : ∀ j < 8, AllocWr D.S W m0 bs (reg st1.data .rdi + BitVec.ofNat 64 j) := fun j hj ↦ hout _ (inRange_ofNat hj (by decide))
      have hmap : Mapped st1.data.dmem (reg st1.data .rdi) 8 := fun j hj ↦ hst.2 _ (plM _ (wr_rd _ (hob j hj))).1
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨S', γ.rt, ⟨hat.budget, rfl⟩, hpc, ⟨hp, hal, hmap, nw,
        fun j hj ↦ ⟨(plM _ (wr_rd _ (hob j hj))).2, (out _ (inRange_ofNat hj (by decide))).2⟩,
        fun l hl j hj hin ↦ hWgot _ (hout _ hin) l hl j hj (BarFix.self _), hpos⟩, hat.df,
        fun q hq ↦ ⟨hRd q (wr_rd q (hs q hq)), hWr q (hs q hq)⟩, fun q hq ↦ hWr q (hout q hq), fun st' hret ↦ ?_⟩)))))
      obtain ⟨hpc', hsp', ⟨σ', hcase, hhole⟩, hdf'⟩ := hret
      rcases hcase with ⟨hax, p, hpost, hng, hwd, hH, hmod, hlive⟩ | ⟨hax, hpost, hlive⟩
      · have cut := RtCuts.posix_cut (w := c.worker) hg hst.2 hst.1 (fun q hq ↦ hq.elim (fun h ↦ hs q (BarFix.toRet h)) (hout q))
          hmap hwd.1 hpost hng hH hlive
        obtain ⟨⟨hr', hkp⟩, -, -, hso', -, -, -⟩ := hpost
        have hsr := fun q ↦ RtCuts.handed_src (q := q) hH
        exact give (S' := S') (X := InRange (reg st1.data .rdi) 8) hpos (fun q hq ↦ (hsr q hq).imp_right fun h ↦ h.resolve_right id) cut
          (hlive ▸ List.mem_cons_self) hhole (cellOff hs hso' hout)
          (fun d' hd' ↦ back hpc' hsp' hr' hdf' hso' (fun q hq ↦ hkp q fun h ↦ h.elim (plM q hq).2 False.elim) (fun q hq ↦ ⟨hq, id⟩) hd')
          fun d' hb hnb hd' ↦ hn _ _ hb (.inr ⟨hax, p, LocalJob.wordAt_congr hwd fun j hj ↦
            hd' _ (.inr (((hob j hj)).imp_right (Or.imp_right fun ⟨b, h, h'⟩ ↦ .inr ⟨b, List.mem_cons_of_mem _ h, h'⟩))), hnb, hmod, rfl⟩)
      · refine quiet hat hpost hlive.1 hhole hpc' hsp' hdf' fun d' hb ↦ hn _ bs ⟨hb.pc, hb.rsp, hb.regs, hb.df, fun q h1 h2 _ ↦ hb.mem q h1 h2 id,
          hb.mapped⟩ (.inl ⟨hax, rfl, hlive.2⟩)
    | @free S' hat hpc b hbm hrdi hn =>
      obtain ⟨hp, hs⟩ := hpre hat
      obtain ⟨p, n⟩ := b
      simp only at hrdi
      subst hrdi
      have hl := hg1.1.2.1.2.2 _ (live _ (bs_tok _ hbm))
      have hin : ∀ q, InRange (reg st1.data .rdi) n q → AllocWr D.S W m0 bs q := fun q hq ↦ .inr (.inr ⟨_, hbm, hq⟩)
      refine .inr (.inl (RtCuts.free_in (n := n) (X := AllocWr D.S W m0 bs) hat.budget hpc hw hg hst.2 hst.1
        (fun q hq ↦ hq.elim (fun h ↦ hs q (BarFix.toRet h)) (hin q)) (bs_tok _ hbm) hl.2.2.1 hp hat.df hl.1 hl.2.1
        (fun j hj h ↦ (hown.rd _ (.inr (.inr (.inl (hat.sub _ h))))).2.2 ⟨_, bs_tok _ hbm, inRange_ofNat hj
          (by have := hl.2.2.2.1; omega)⟩) (fun q hq ↦ ?_) fun σ' st' hret cut ↦ ?_))
      · have : AllocWr D.S W m0 bs q := hq.elim (hs q) (hin q)
        exact ⟨hRd q (wr_rd q this), hWr q this⟩
      obtain ⟨hpc', hsp', ⟨σ₂, hcase, hhole⟩, hdf'⟩ := hret
      obtain ⟨-, ⟨⟨hr', hkp⟩, -, -, hso', -, -, -⟩, -⟩ := hcase.resolve_left fun h ↦ hl.2.2.1 h.1
      obtain ⟨etok, htok', hsub⟩ := rest hbm cut fun q hq ↦ .inl ⟨hl.2.2.1, hq⟩
      have hno : ∀ q, AllocRd D.S R W m0 (bs.erase (reg st1.data .rdi, n)) q → ¬ InRange (reg st1.data .rdi) n q := fun q hq hG ↦ by
        rcases rd_cases hq with h | ⟨b, h, h'⟩
        · exact (hown.rd q h).2.2 ⟨_, bs_tok _ hbm, hG⟩
        · exact cut.ghost.2.2.2 q (cut.freed q ⟨hl.2.2.1, hG⟩)
            ⟨b, cut.ghost.2.1 _ hw b (by rw [etok]; exact List.mem_append_right _ (List.mem_append_left _ h)), h'⟩
      exact cut.segPost hX (next cut.ghost etok (hnd.erase _) (fun b hb ↦ hap b (List.mem_of_mem_erase hb)) (cellOff hs hso' hin)
        fun d' hd' ↦ hn _ (back hpc' hsp' hr' hdf' hso' (fun q hq ↦ hkp q fun h ↦ h.elim (plM q (hsub q hq)).2 (hno q hq))
          (fun q hq ↦ ⟨hsub q hq, hno q hq⟩) hd')) (fun hu b hb ↦ htok' b hb hu) False.elim (hole hhole) hne
    | @realloc S' hat hpc b hbm hrdi hpos hn =>
      obtain ⟨hp, hs⟩ := hpre hat
      obtain ⟨p, n0⟩ := b
      simp only at hrdi
      subst hrdi
      have hl := hg1.1.2.1.2.2 _ (live _ (bs_tok _ hbm))
      have hin : ∀ q, InRange (reg st1.data .rdi) n0 q → AllocWr D.S W m0 bs q := fun q hq ↦ .inr (.inr ⟨_, hbm, hq⟩)
      refine .inr (.inr (.inl ⟨S', γ.rt, n0, ⟨hat.budget, rfl⟩, hpc, hp, live _ (bs_tok _ hbm), hl.1, hl.2.1,
        fun j hj h ↦ (hown.rd _ (.inr (.inr (.inl (hat.sub _ h))))).2.2 ⟨_, bs_tok _ hbm, inRange_ofNat hj
          (by have := hl.2.2.2.1; omega)⟩, hpos, hat.df, fun q hq ↦ ?_, fun st' hret ↦ ?_⟩))
      · have : AllocWr D.S W m0 bs q := hq.elim (hs q) (hin q)
        exact ⟨hRd q (wr_rd q this), hWr q this⟩
      obtain ⟨hpc', hsp', ⟨σ', hcase, hhole⟩, hdf'⟩ := hret
      rcases hcase with ⟨hax, hpost, hlive⟩ | ⟨hax, hpost, hH, hal, hby, hlive⟩
      · have e : (fun q ↦ reg st'.data .rax ≠ 0 ∧ InRange (reg st1.data .rdi) n0 q ∧
            ¬ InRange (reg st'.data .rax) (reg st1.data .rsi).toNat q) = fun _ ↦ False := by
          funext q
          simp [hax]
        show SegPost D U False W' Q' n B c m0 i γ st _ st'
        rw [e]
        exact quiet hat hpost hlive.1 hhole hpc' hsp' hdf' fun d' hb ↦ hn ⟨{ st'.data with dmem := d' }, st'.pc⟩ bs (.inl ⟨hax, hb, rfl, hlive.2⟩)
      have cut := RtCuts.realloc_cut (w := c.worker) hw hg hst.2 hst.1
        (fun q hq ↦ hq.elim (fun h ↦ hs q (BarFix.toRet h)) (hin q)) (bs_tok _ hbm) hpost hH hlive
      obtain ⟨⟨hr', hkp⟩, -, -, hso', -, -, -⟩ := hpost
      have hnl := cut.ghost.1.2.1.2.2 _ (show (reg st'.data .rax, (reg st1.data .rsi).toNat) ∈ σ'.live from hlive ▸ List.mem_cons_self)
      obtain ⟨etok, htok', hsub⟩ := rest hbm cut fun q hq ↦
        (Classical.em (InRange (reg st'.data .rax) (reg st1.data .rsi).toNat q)).symm.imp (fun h ↦ ⟨hax, hq, h⟩)
          fun h ↦ ⟨_, List.mem_singleton_self _, h⟩
      have hdis : ∀ b ∈ bs.erase (reg st1.data .rdi, n0), b ∈ γ.rt.live.erase (reg st1.data .rdi, n0) := fun b hb ↦
        (List.mem_erase_of_ne fun e ↦ (hnd.not_mem_erase (e ▸ hb))).2 (live b (bs_tok b (List.mem_of_mem_erase hb)))
      have hpw : σ'.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) := cut.ghost.1.2.1.2.1
      rw [hlive] at hpw
      have hpw0 := List.pairwise_cons.1 ((show γ.rt.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) from hg.1.2.1.2.1).perm
        (List.perm_cons_erase (live _ (bs_tok _ hbm))) fun h ↦ Or.symm h)
      have hno : ∀ q, AllocRd D.S R W m0 (bs.erase (reg st1.data .rdi, n0)) q → ¬ InRange (reg st1.data .rdi) n0 q := fun q hq hG ↦ by
        rcases rd_cases hq with h | ⟨b, h, h'⟩
        · exact (hown.rd q h).2.2 ⟨_, bs_tok _ hbm, hG⟩
        · exact apart_off (hpw0.1 b (hdis b h)) hl.2.1 (hg.1.2.1.2.2 b (List.mem_of_mem_erase (hdis b h))).2.1 hG h'
      have hnoff : ∀ q, InRange (reg st'.data .rax) (reg st1.data .rsi).toNat q → ¬ AllocRd D.S R W m0 (bs.erase (reg st1.data .rdi, n0)) q := by
        intro q hq hr
        rcases RtCuts.handed_src hH hq with h | h | h
        · exact (plM q (hsub q hr)).2 h
        · rw [← Option.not_isSome, hst.2 q (plM q (hsub q hr)).1] at h; cases h
        · exact hno q hr h
      have hnlive : ∀ b ∈ γ.tok c.worker, b ≠ (reg st1.data .rdi, n0) → b ≠ (reg st'.data .rax, (reg st1.data .rsi).toNat) := fun b hb h1 h2 ↦ by
        have := (List.pairwise_cons.1 hpw).1 b ((List.mem_erase_of_ne h1).2 (live b hb))
        rw [h2] at this
        unfold Apart at this
        dsimp only at this
        omega
      refine cut.segPost hX (next cut.ghost (bs' := (reg st'.data .rax, (reg st1.data .rsi).toNat) :: bs.erase (reg st1.data .rdi, n0)) etok
        (List.nodup_cons.2 ⟨fun h ↦ hnlive _ (bs_tok _ (List.mem_of_mem_erase h)) (fun e ↦ hnd.not_mem_erase (e ▸ h)) rfl, hnd.erase _⟩)
        (fun b hb ↦ ?_) (cellOff hs hso' hin) fun d' hd' ↦ ?_) (fun hu b hb ↦ htok' b hb hu) False.elim (hole hhole) hne
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨fun h ↦ hnlive _ (htk ▸ List.mem_append_right _ h) (fun e ↦ (hap _ hbm).1 (e ▸ h)) rfl,
            (Classical.em U).imp_right fun hu h ↦ hnlive _ (htok hu _ h) (fun e ↦ (hap _ hbm).2.elim hu fun h' ↦ h' (e ▸ h)) rfl⟩
        · exact hap b (List.mem_of_mem_erase hb)
      · have hdB : ∀ j < (reg st1.data .rsi).toNat, d'.get? (reg st'.data .rax + BitVec.ofNat 64 j) =
            st'.data.dmem.get? (reg st'.data .rax + BitVec.ofNat 64 j) := fun j hj ↦
          hd' _ (.inr (.inr (.inr (.inr ⟨_, List.mem_cons_self, inRange_ofNat hj (by have := hnl.2.2.2.1; omega)⟩))))
        refine hn _ _ (.inr ⟨back hpc' hsp' hr' hdf' hso' (fun q hq ↦ hkp q fun h ↦ h.elim (plM q (hsub q hq)).2 (hno q hq))
          (fun q hq ↦ ⟨hsub q hq, hno q hq⟩) fun q hq ↦ hd' q (hq.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨b, h, h'⟩ ↦
            ⟨b, List.mem_cons_of_mem _ h, h'⟩)))), ⟨hax, hpos, fun j hj ↦ by rw [hdB j hj]; exact hnl.1 j hj, hnl.2.1, hnl.2.2.2.2.2, hnoff, hnl.2.2.2.1,
            off_hole hhole hnl.1 hnl.2.1, fun l hl i hi ↦ cut.ghost.1.2.2.2.1 _
            (show (reg st'.data .rax, (reg st1.data .rsi).toNat) ∈ σ'.live from hlive ▸ List.mem_cons_self) l hl i hi⟩, hal,
          fun j hj ↦ (hdB j (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega)).trans (hby j hj), rfl⟩)

/-- **A walk with allocator calls is one segment of the machine's claim**, from the ghost state's own runtime state: at a call it is the call that ends the
segment, and each return is the next boundary (`hmid`) with the rest of the walk; at the end the claim is at its last boundary (`hend`). -/
theorem AllocGo.seg (O : LocalJob.EntryOk D) {c : Claim} {m0 : MachineData} {d0 : DataMem} {i k : Nat} {γ : Ghost} {st : MachineState}
    {bs : List (BitVec 64 × Nat)} {line : BitVec 64 × Nat} (hco : ClaimOf D.T D.job.tasks c)
    (hgo : AllocGo D.rt D.S (D.tbs c.worker) R W { m0 with dmem := d0 } Mid D.stop End k bs st)
    (hh : ClaimHeld D U c bs line (γ.tok c.worker) st.data.dmem) (hown : OwnOk D U R' W' R W c m0 γ st.data.dmem)
    (hg : GhostOk D.rt D.T γ st.data.dmem)
    (hpl : ∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q)
    (hsrc : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q)
    (htok : ¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ.tok c.worker)
    (hhu : ∀ p, InHole p → (st.data.dmem.get? p).isNone)
    (hmid : ∀ k', k = k' + 1 → i + 1 ≠ n c ∧ ∀ bs' tk' st', ClaimHeld D U c bs' line tk' st'.data.dmem →
      (∀ d', (∀ q, AllocRd D.S R W m0 bs' q → d'.get? q = st'.data.dmem.get? q) → Mid bs' d' ∧
        AllocGo D.rt D.S (D.tbs c.worker) R W { m0 with dmem := d0 } Mid D.stop End k' bs' ⟨{ st'.data with dmem := d' }, st'.pc⟩) →
      B c m0 (i + 1) tk' st')
    (hend : k = 0 → ∀ st', End bs st' → ClaimHeld D U c [] line (lineTok line) st'.data.dmem →
      i + 1 = n c ∧ B c m0 (i + 1) (lineTok line) st' ∧ Q' c bs st'.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨ SegPost D U False W' Q' n B c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn (D.rt.at γ.rt) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) st₁ (SegPost D U False W' Q' n B c m0 i γ st) ∨
        ReallocIn (D.rt.at γ.rt) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) st₁ (SegPost D U False W' Q' n B c m0 i γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) D.stop st₁
          (SegPost D U False W' Q' n B c m0 i γ st fun _ ↦ False)) st := by
  have key : ∀ {last : Prop} {G : List (BitVec 64 × Nat) → MachineState → Prop} (h : Eventually (RunStepIn Host.exe D.rt.loose (AllocRd D.S R W m0 bs)
      (AllocWr D.S W m0 bs)) (fun st1 ↦ D.stop st1 ∨ Ran D.S W m0 bs st.data.dmem st1.data.dmem ∧ (last ∧ End bs st1 ∨
        ¬ last ∧ AllocCall D.rt D.S (D.tbs c.worker) R W { m0 with dmem := d0 } bs st1 G ∨ False)) st) h1 h2, _ := fun h h1 h2 ↦
    Eventually.monoR (AllocCall.seg (X := fun _ ↦ False) (R' := R') (W' := W') (Q' := Q') (B := B) (n := n) (i := i) O hco h hh hown hg hpl hsrc htok hhu h1 h2)
      fun _ h ↦ h.imp_right fun h ↦ h.resolve_left fun h ↦ h.2
  cases k with
  | zero =>
    rw [AllocGo] at hgo
    exact key (last := True) (G := fun _ _ ↦ True) (Eventually.monoR hgo fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, .inl ⟨trivial, h.2⟩⟩)
      (fun h ↦ absurd trivial h) fun _ ↦ hend rfl
  | succ k =>
    rw [AllocGo] at hgo
    exact key (last := False) (Eventually.monoR hgo fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, .inr (.inl ⟨id, h.2⟩)⟩) (fun _ ↦ hmid k rfl) False.elim

end

/-! ## The jobs -/

/-- **A job without slots is a `LocalJob`.** -/
theorem SlotJob.toLocal [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (J : SlotJob D U A .none R W Q n B) :
    LocalJob D U A R W Q n B where
  pos := J.pos
  apart c c' h h' ha q hq := ⟨fun h1 ↦ (J.apart c c' h h' ha q hq (.inl h1)).2, fun h1 ↦ (J.apart c c' h h' ha q hq (.inr h1)).2⟩
  bytes := J.bytes
  fixed := J.fixed
  frame c bs d d' hc h he := J.frame c bs d d' hc h fun q hq ↦ he q (hq.elim (fun h ↦ h.1.imp_right .inl) fun ⟨b, h1, _, h2⟩ ↦
    .inr (.inr ⟨b, h1, h2⟩))
  start c m0 tk hc hp hs hi ho hk hl := J.start c m0 tk hc hp hs hi (fun q hq ↦ ho q hq.1) hk hl ⟨[], trivial⟩
  stable c m0 i tk st M' hc hb hm hk he := J.stable c m0 i tk st M' hc hb (fun b h ↦ h.elim (hm b) fun h ↦ (nomatch h)) hk fun q hq ↦ he q (by
    rwa [Slots.wr_none] at hq)
  walk c m0 i γ st hc hi hb hg hs h1 h2 h3 h4 h5 h6 := by
    have h := J.walk c m0 i γ st hc hi hb hg hs h1 h2 h3 h4 h5 (fun b h ↦ (nomatch h)) h6
    rwa [Slots.wr_none, Slots.done_none] at h
  done := J.done

section
variable [Host] {D : Disp} {U ids : Prop} {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}

omit [Host] in
/-- Two live blocks share no byte. -/
theorem live_one {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') :
    Apart b.1 b.2 b'.1 b'.2 :=
  (List.pairwise_cons.1 ((show σ.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) from h.2.1).perm (List.perm_cons_erase hb)
    fun h ↦ Or.symm h)).1 b' ((List.mem_erase_of_ne hne.symm).2 hb')

omit [Host] in
/-- The slot's bytes are among those that a claim writes, so its blocks are as at the claim's entry in a memory that agrees on these. -/
theorem SlotUse.held {e : DataMem} (hK : SlotUse D.T D.job.tasks J K R W Q e) {c : Claim} (hc : ClaimOf D.T D.job.tasks c) {m0 : MachineData}
    {d' : DataMem} (h : ∀ q, K.Wr W m0 c q → d'.get? q = m0.dmem.get? q) : K.H c.worker d' = K.H c.worker m0.dmem :=
  hK.blocks _ _ _ fun q hq ↦ h q (hq.imp_left (hK.sub c q hc))

/-- **A job of such claims is a `SlotJob`** of `N c + 1` segments. -/
theorem ClaimRunSlots.slotJob (O : LocalJob.EntryOk D) (hJ : ClaimBytes D J R W)
    (hrun : ClaimRunSlots D.rt D.S D.T D.tbs ids D.job D.cell J K R W Q N D.stop D.m.dmem)
    (hK : SlotUse D.T D.job.tasks J K R W Q D.m.dmem)
    (hhu : HoleUnmapped D.mem) (hids : ids → D.idsOk ∧ ∀ w < D.T, D.idAt w = D.tbs w + addrOf workerIdDtpoffLabel ∧ NoWrap (D.idAt w) 8) :
    SlotJob D U False (K.placed D) (RdGot R) W Q (fun c ↦ N c + 1) (AllocB D U ids K R W Q N) where
  pos _ := Nat.succ_pos _
  apart c c' h h' ha q hq hq' := hq'.elim (fun h1 ↦ hK.apart c c' h h' ha q hq (.inl h1)) fun h1 ↦
    h1.elim (fun h1 ↦ hK.apart c c' h h' ha q hq (.inr h1)) fun h1 ↦ absurd h1.fixed (hJ.fixed c q h hq)
  mine := hK.mine
  bytes c q hco hq := by
    rcases hq with (hq | hq) | hq
    · exact (hJ.use c q hco (.inl hq)).2
    · exact hJ.got q hq
    · exact (hJ.use c q hco (.inr hq)).2
  slot w q hw hq := (hJ.job q (hK.slot w q hw hq)).2
  fixed := hJ.fixed
  frame c bs d d' hc h he := hK.frame c bs d d' hc h fun q hq ↦ he q (hq.imp_left fun h ↦ ⟨h.1.imp_left .inl, h.2⟩)
  blocks := hK.blocks
  keep w ks d d' h he := by
    refine ⟨hK.keep w ks d d' h.1 he, ?_⟩
    show ∀ b ∈ K.H w d', _
    rw [hK.blocks w d d' he]
    exact h.2
  init w hw := by
    obtain ⟨h1, h2⟩ := hK.init w hw
    have hV : ∀ q, K.V w q → D.mem.get? q = D.m.dmem.get? q := fun q hq ↦ (hJ.job q (hK.slot w q hw hq)).1
    have hH : K.H w D.mem = [] := (hK.blocks w _ _ fun q hq ↦ hq.elim (hV q) fun ⟨b, hb, _⟩ ↦ (nomatch (h1 ▸ hb : b ∈ []))).trans h1
    refine ⟨hH, ⟨hK.keep w _ _ _ h2 fun q hq ↦ hq.elim (hV q) fun ⟨b, hb, _⟩ ↦ (nomatch (h1 ▸ hb : b ∈ [])), ?_⟩⟩
    show ∀ b ∈ K.H w D.mem, _
    rw [hH]
    exact fun _ h ↦ (nomatch h)
  start c m0 tk hco hcp hsp hid ho _ hline hs := by
    obtain ⟨line, hl, ht⟩ := hline
    exact ⟨hsp, hcp, fun h ↦ hid (hids h).1, fun q hq ↦ ho q ⟨hq.1.imp_left .inl, hq.2⟩, hs, [], line,
      ⟨hl, ht, List.nodup_nil, fun _ h ↦ (nomatch h)⟩, .inl ⟨rfl, rfl, rfl, ⟨_, rfl⟩, fun _ _ ↦ rfl⟩⟩
  hold c m0 i tk st hco hb := by
    obtain ⟨-, -, -, -, -, bs, line, ⟨-, ht, -, -⟩, hbd⟩ := hb
    rcases hbd with ⟨-, -, -, -, h⟩ | ⟨-, -, d, -, h⟩ | ⟨hi, -, -, -, -, -, h⟩
    · have hH : K.H c.worker st.data.dmem = K.H c.worker m0.dmem := hK.held (m0 := m0) hco fun q hq ↦ h q (.inr (.inr hq))
      exact ⟨fun b hb ↦ hH ▸ hb, fun _ b hb ↦ .inl (hH ▸ hb)⟩
    · obtain ⟨h1, h2⟩ := (h _ fun _ _ ↦ rfl).1
      exact ⟨h1, fun _ b hb ↦ (h2 b hb).imp_right fun hb ↦ ht ▸ List.mem_append_left _ hb⟩
    · exact ⟨h, fun h' ↦ by omega⟩
  stable c m0 i tk st M' hco hb hmt _ hag := by
    obtain ⟨hstk, hcp, hnum, hout, hpast, bs, line, ⟨hl, ht, hnd, hap⟩, hbd⟩ := hb
    have hag' : ∀ q, D.Local q ∨ R c q ∨ K.Wr W m0 c q → M'.get? q = st.data.dmem.get? q := fun q hq ↦
      hag q (hq.imp_right (Or.imp .inl .inl))
    refine ⟨hstk, hcp, hnum, hout, hpast, bs, line, ⟨LocalJob.scratchAt_congr hl (fun q hq ↦ hag q (.inr (.inr (.inr (.inl hq))))) ?_, ht, hnd, hap⟩, ?_⟩
    · exact LocalJob.mapped_line (γ := ⟨D.σ, fun _ ↦ lineTok line, fun _ ↦ False⟩) (w := 0) rfl fun b hb ↦
        hmt b (.inl (ht ▸ List.mem_append_right _ hb))
    rcases hbd with ⟨h0, hbs, hpc, ⟨d, hd⟩, h⟩ | ⟨h0, hi, d, h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · refine .inl ⟨h0, hbs, hpc, ⟨M', ?_⟩, fun q hq ↦ (hag' q hq).trans (h q hq)⟩
      show { st.data with dmem := M' } = _
      rw [hd]
    · refine .inr (.inl ⟨h0, hi, d, h1, fun d' hd' ↦ h2 d' fun q hq ↦ (hd' q hq).trans ?_⟩)
      rcases hq with (hq | ⟨hid, hq⟩) | hq | hq | hq | ⟨b, hb, hq⟩
      · exact hag' q (.inr (.inl hq))
      · refine hag' q (.inl (.inr (.inl (.inr ⟨(hids hid).1, c.worker, hco.2.2, ?_⟩))))
        rw [((hids hid).2 _ hco.2.2).1]; exact hq
      · exact hag' q (.inr (.inr hq))
      · exact hag' q (.inl (LocalJob.scratch_local hstk hco hq))
      · exact hag q (.inr (.inl (.inr hq)))
      · exact hag q (.inr (.inr (.inr (.inr ⟨b, ht ▸ List.mem_append_left _ hb, hq⟩))))
    · refine .inr (.inr ⟨h1, h2, h3, h4, h5, h6, ?_⟩)
      show ∀ b ∈ K.H c.worker m0.dmem, b ∈ K.H c.worker M'
      exact hK.stay _ _ _ _ h7 fun q hq ↦ hag' q (.inr (.inr (hq.imp_left (hK.sub c q hco))))
  walk c m0 i γ st hco hi hb hg _ hpl hsrc _ _ htok hhs hhole := by
    obtain ⟨hstk, hcp, hnum, hout, ⟨ks, hks, hplace⟩, bs, line, hh, hbd⟩ := hb
    have hw := hco.2.2
    have loc_rt : ∀ q, D.Local q → ¬ RtMem D.σ D.T D.lines D.mem q := fun q h h' ↦ O.loc_src h (src_iff.2 h')
    have hstl : ∀ q, scratchRet m0 D.S q → D.Local q := fun q h ↦ LocalJob.scratch_local hstk hco h
    have num_loc : ∀ q, ids ∧ Num (D.tbs c.worker) q → D.Id q := fun q ⟨hid, hq⟩ ↦ .inr ⟨(hids hid).1, c.worker, hw, by
      rw [((hids hid).2 _ hw).1]; exact hq⟩
    have stat : ∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
        (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok c.worker) q := fun q h1 h2 ↦
      ⟨(hpl q h1 h2).1, (hpl q h1 h2).2.1, fun h ↦ h2 (hsrc q h)⟩
    have hsl : ∀ q, InWords (K.H c.worker m0.dmem) q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok c.worker) q ∧
        GotApart q 1 := by
      rintro q ⟨b, hb, hq⟩
      obtain ⟨h1, h2⟩ := hhs b hb
      have hm := hg.1.2.1.2.2 b h1
      refine ⟨LocalJob.mapped_at hm.1 hq, fun ho ↦ ?_, fun ⟨b', hb', hq'⟩ ↦ ?_, fun l hl i hi hin ↦ hg.1.2.2.2.1 b h1 l hl i hi (by
        rw [BarFix.one hin]; exact hq)⟩
      · have := hg.1.2.1.1 b h1 (q - b.1).toNat hq
        rw [BarFix.at_off] at this
        exact this ho
      · have hl' := hg.2.1 _ hw b' hb'
        exact apart_off (live_one hg.1.2.1 h1 hl' fun e ↦ h2 (e ▸ hb')) hm.2.1 (hg.1.2.1.2.2 b' hl').2.1 hq hq'
    have hown : OwnOk D U (RdGot R) (K.Wr W m0) (RdNum ids (D.tbs c.worker) (R c)) (K.Wr W m0 c) c m0 γ st.data.dmem := by
      refine ⟨?_, ?_, ?_, fun q h ↦ .inl h⟩
      · rintro q ((h | h) | (h | h) | h | h | ⟨b, h, -⟩)
        · exact stat q (hJ.use c q hco (.inl h)).2.2.1 (hJ.use c q hco (.inl h)).2.2.2.1
        · have hl : D.Local q := .inr (.inl (num_loc q h))
          exact stat q (O.loc q hl).2 (loc_rt q hl)
        · exact stat q (hJ.use c q hco (.inr h)).2.2.1 (hJ.use c q hco (.inr h)).2.2.2.1
        · exact ⟨(hsl q h).1, (hsl q h).2.1, (hsl q h).2.2.1⟩
        · exact stat q (O.loc q (hstl q h)).2 (loc_rt q (hstl q h))
        · exact stat q (hJ.got q h).2.1 (hJ.got q h).2.2.1
        · cases h
      · rintro q ((h | h) | h)
        · obtain ⟨-, h1, -, -, -, h2⟩ := hJ.use c q hco (.inr h)
          exact ⟨fun hid ↦ h1 (.inr (.inl hid)), h2 _ hw, Classical.byContradiction fun hn ↦
            hJ.fixed c q hco h (.inr (.inr (.inr (.inr (.inr (.inl hn))))))⟩
        · have hr : RtMem D.σ D.T D.lines D.mem q := let ⟨b, hb, hq⟩ := h; hplace b hb q hq
          exact ⟨fun hid ↦ loc_rt q (.inr (.inl hid)) hr, fun hc ↦ O.cell_src hw hc (src_iff.2 hr), (hsl q h).2.2.2⟩
        · exact ⟨fun hid ↦ O.cell q hid (.inl ⟨_, hw, LocalJob.scratch_stk hstk h⟩), fun hc ↦ O.cell_loc hw hc (hstl q h),
            (O.loc q (hstl q h)).1.2.1⟩
      · rintro q ((h | h) | h | h)
        · exact .inl (.inl h)
        · exact .inr (.inl ⟨(hids h.1).1, by rw [((hids h.1).2 _ hw).1]; exact h.2⟩)
        · exact .inr (.inr (.inl h))
        · exact .inl (.inr h)
    -- The walk from here.
    obtain ⟨d, hloc, hgo⟩ : ∃ d, (∀ q, D.Local q ∨ R c q ∨ K.Wr W m0 c q → d.get? q = m0.dmem.get? q) ∧
        AllocGo D.rt D.S (D.tbs c.worker) (RdNum ids (D.tbs c.worker) (R c)) (K.Wr W m0 c) { m0 with dmem := d }
          (SlotMid K c.worker (K.H c.worker m0.dmem)) D.stop (SlotEnd K Q c { m0 with dmem := d }) (N c - i) bs st := by
      rcases hbd with ⟨rfl, rfl, hpc, ⟨d, hd⟩, h⟩ | ⟨-, -, d, h1, h2⟩ | ⟨h, -⟩
      · obtain ⟨m, pc⟩ := st
        simp only at hpc hd h
        subst hpc hd
        have hH : K.H c.worker d = K.H c.worker m0.dmem := hK.held (m0 := m0) hco fun q hq ↦ h q (.inr (.inr hq))
        have hWr : K.Wr W { m0 with dmem := d } c = K.Wr W m0 c := by
          funext q
          show (W c q ∨ InWords (K.H c.worker d) q) = _
          rw [hH]; rfl
        obtain ⟨p1, p2, p3, p4, p5, -, p7, -, -, p10⟩ := hcp
        have hroom : D.S + 8 ≤ 2 ^ 64 := by have := p4.1; have := p4.2.1; omega
        have hr := hrun c hco { m0 with dmem := d } ks ⟨p1, p2, p3, ⟨p4.1, p4.2.1, fun j hj ↦
              (hown.rd _ (.inr (.inr (.inl (inRange_ofNat hj hroom))))).1⟩, p5, fun p h1 h2 ↦ (hJ.job p h2).2.1 (hstl p h1),
            LocalJob.wordAt_congr p7 fun j hj ↦ h _ (.inl (.inr (.inl (.inl (inRange_ofNat hj (by decide)))))), trivial, trivial, p10⟩
          ⟨fun l hl ↦ ⟨(hg.1.2.2.1 l hl).1, (hg.1.2.2.1 l hl).2.1⟩, fun q hq ↦ (O.loc q (hstl q hq)).1.2.1⟩
          (fun hid ↦ by
            obtain ⟨h1, h2⟩ := (hids hid).2 _ hw
            rw [h1] at h2
            have hn := hnum hid
            rw [h1] at hn
            exact ⟨LocalJob.wordAt_congr hn fun j hj ↦ h _ (.inl (.inr (.inl (num_loc _ ⟨hid, inRange_ofNat hj (by decide)⟩)))), h2,
              fun q h3 h4 ↦ O.cell q (num_loc q ⟨hid, h3⟩) (.inl ⟨_, hw, LocalJob.scratch_stk hstk h4⟩),
              fun q h3 h4 ↦ (hJ.job q h4).2.1 (.inr (.inl (num_loc q ⟨hid, h3⟩)))⟩)
          (fun q hq ↦ (hpl q (hJ.job q hq).2.2.1 (hJ.job q hq).2.2.2.1).1) (fun p hp ↦ hhole p hp (hhu p hp))
          (fun q hq ↦ ((h q (.inr (hq.1.imp_right .inl))).trans (hout q hq)).trans (hJ.use c q hco hq.1).1)
          (hK.keep _ _ _ _ hks fun q hq ↦ h q (.inr (.inr (hq.imp_left (hK.sub c q hco)))))
          (by
            show HeldOk _ _ _ _ (K.H c.worker d)
            rw [hH]
            refine ⟨fun b hb ↦ ?_, fun b hb b' hb' hne ↦ live_one hg.1.2.1 (hhs b hb).1 (hhs b' hb').1 hne⟩
            obtain ⟨h1, h2, h3, -, h5, h6⟩ := hg.1.2.1.2.2 b (hhs b hb).1
            refine ⟨h3, h5, h1, h2, h6, fun q hq hr ↦ ?_⟩
            have hrt := hplace b hb q hq
            rcases hr with (hr | hr) | hr | hr | hr | ⟨b, hr, -⟩
            · exact (hJ.use c q hco (.inl hr)).2.2.2.1 hrt
            · exact loc_rt q (.inr (.inl (num_loc q hr))) hrt
            · exact (hJ.use c q hco (.inr hr)).2.2.2.1 hrt
            · exact loc_rt q (hstl q hr) hrt
            · exact (hJ.got q hr).2.2.1 hrt
            · cases hr)
        rw [hWr] at hr
        refine ⟨d, h, ?_⟩
        rw [← hH]
        exact hr
      · exact ⟨d, h1, (h2 _ fun _ _ ↦ rfl).2⟩
      · omega
    have hH : K.H c.worker d = K.H c.worker m0.dmem := hK.held (m0 := m0) hco fun q hq ↦ hloc q (.inr (.inr hq))
    refine AllocGo.seg (i := i) O hco hgo hh hown hg hpl hsrc htok (fun p hp ↦ hhole p hp (hhu p hp)) (fun k' hk ↦ ⟨by show i + 1 ≠ N c + 1; omega, fun bs' tk' st' hh' hn ↦ ?_⟩)
      fun hk st' he hh' ↦ ?_
    · exact ⟨hstk, hcp, hnum, hout, ⟨ks, hks, hplace⟩, bs', line, hh', .inr (.inl ⟨Nat.succ_pos i, by omega, d, hloc, by
        rw [show N c - (i + 1) = k' by omega]; exact hn⟩)⟩
    · obtain ⟨e1, e2, e3, e4, ⟨q1, q2, q3⟩, e6⟩ := he
      have hroom : D.S + 8 ≤ 2 ^ 64 := by have := hcp.2.2.2.1.1; have := hcp.2.2.2.1.2.1; omega
      have hret : retOf { m0 with dmem := d } = retOf m0 := ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ hloc _ (.inl (hstl _ (by
        have := inRange_ofNat (a := rspOf m0 - BitVec.ofNat 64 D.S) (i := D.S + j) (n := D.S + 8) (by omega) hroom
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this)))
      have q2' : ∀ b ∈ K.H c.worker st'.data.dmem, b ∈ K.H c.worker m0.dmem ∨ b ∈ bs := fun b hb ↦ (q2 b hb).imp_left fun h ↦ hH ▸ h
      refine ⟨by show i + 1 = N c + 1; omega, ⟨hstk, hcp, hnum, hout, ⟨ks, hks, hplace⟩, [], line, hh', .inr (.inr
        ⟨by omega, rfl, e1.trans hret, e2, e3, e4, fun b hb ↦ e6 b (hH ▸ hb)⟩)⟩, q1, q2', fun ks' hks' ↦ ⟨q3 ks' ?_, fun b hb q hq ↦ ?_⟩⟩
      · exact hK.keep _ _ _ _ hks'.1 fun q hq ↦ hloc q (.inr (.inr (hq.imp_left (hK.sub c q hco))))
      · exact (q2' b hb).elim (fun h ↦ hplace b h q hq) fun h ↦ hsrc q ⟨b, hh.tok ▸ List.mem_append_left _ h, hq⟩
  done c _ _ _ _ hb := by
    obtain ⟨-, -, -, -, -, bs, line, ⟨hl, ht, -, -⟩, hbd⟩ := hb
    rcases hbd with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, rfl, h1, h2, h3, h4, -⟩
    · exact absurd h (Nat.succ_ne_zero _)
    · exact absurd h (Nat.not_succ_le_self _)
    · exact ⟨h1, h2, h3, h4, line, hl, ht⟩

variable {Inv : DataMem → Prop} {eff : Claim → DataMem → DataMem}

/-- **A job of claims that keep no block and have no slot is a `LocalJob`** of `N c + 1` segments; each claim's bytes hold what `eff` writes from
`drain`'s entry memory. -/
theorem ClaimRunAlloc.localJob (O : LocalJob.EntryOk D) (hJ : ClaimBytes D J R W)
    (hrun : ClaimRunAlloc D.rt D.S D.T D.tbs ids D.job D.cell Inv J eff W R N D.stop) (hc : Confined eff W R D.cell)
    (hap : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
      ¬ W c' q ∧ ¬ R c' q)
    (hInv : ∀ c d, ClaimOf D.T D.job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = D.m.dmem.get? q) →
      (∀ q, J q → (d.get? q).isSome) → Inv d)
    (hhu : HoleUnmapped D.mem) (hids : ids → D.idsOk ∧ ∀ w < D.T, D.idAt w = D.tbs w + addrOf workerIdDtpoffLabel ∧ NoWrap (D.idAt w) 8) :
    LocalJob D U False (RdGot R) W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) (fun c ↦ N c + 1)
      (AllocB D U ids .none R W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) N) := by
  have e : Slots.none.placed D = .none := by
    simp [Slots.placed, Slots.none]
  suffices h : SlotJob D U False (Slots.none.placed D) (RdGot R) W _ (fun c ↦ N c + 1) _ by
    rw [e] at h
    exact h.toLocal
  refine ClaimRunSlots.slotJob O hJ (fun c hco m ks hp hgs hns hJm hhm ho _ _ ↦ ?_) ?_ hhu hids
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, -, p9, p10⟩ := hp
    have ho' : ∀ q, R c q ∨ W c q → m.dmem.get? q = D.m.dmem.get? q := fun q hq ↦ ho q ⟨hq, id⟩
    rw [Slots.wr_none]
    refine AllocGo.mono (fun _ _ _ ↦ ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩) (fun bs st h ↦ ?_) _ _ _
      (hrun c hco m ⟨p1, p2, p3, p4, p5, p6, p7, hInv c _ hco ho' hJm, p9, p10⟩ hgs hns hhm)
    obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, h3, h4, ⟨⟨rfl, fun q hq ↦ (h5 q hq).trans (hc.2.1 c _ _ ho' q hq)⟩, fun _ h ↦ (nomatch h), fun _ _ ↦ trivial⟩,
      fun _ h ↦ (nomatch h)⟩
  · exact ⟨fun c c' h h' ha q hq hq' ↦ (hq'.elim (hap c c' h h' ha q hq).1 (hap c c' h h' ha q hq).2).elim, fun _ _ _ _ _ _ h ↦ h.elim,
      fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim, fun c bs d d' _ h he ↦ ⟨h.1, fun q hq ↦ (he q (.inl ⟨.inr hq, id⟩)).trans (h.2 q hq)⟩,
      fun _ _ _ _ ↦ rfl, Slots.stays fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨rfl, trivial⟩⟩

end

/-- The hole has no byte of data memory with the claims' stacks in their places either. -/
theorem EntryAt.hole [Host] {D : Disp} (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (h : HoleUnmapped D.m.dmem) : HoleUnmapped D.mem := by
  intro q hq
  by_cases hs : ∃ w < D.T, D.Stk w q
  · rcases (P.stk hs).2 with h' | h'
    · have := h q hq
      rw [← Option.not_isSome, (E.loc q (.inl h')).2] at this
      cases this
    · exact absurd hq h'.2.2
  · rw [P.eq hs]; exact h q hq

section
variable [H : Host] {D : Disp} {ids : Prop} {J : BitVec 64 → Prop} {N : Claim → Nat}

/-- Claims that allocate and use their worker's slot are safe on the machine, for one place of their stacks. -/
theorem ClaimRunSlots.safe {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} (hrun : ClaimRunSlots D.rt D.S D.T D.tbs ids D.job D.cell J K R W Q N D.stop D.m.dmem)
    (E : EntryAt D) (hB : BarFix D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (hK : SlotUse D.T D.job.tasks J K R W Q D.m.dmem) (hJ : JobOk D J R W)
    (hhu : HoleUnmapped D.m.dmem) (hnw : ids → ∀ w < D.T, NoWrap (D.tbs w + addrOf workerIdDtpoffLabel) 8) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem D.S D.T D.stk D.m j M d → ∀ σ' d', Late D.rt D.T D.wp D.tbs γ.rt d σ' d' → SlotReal D False False K W Q { γ with rt := σ' } d') Inv fp := by
  obtain ⟨X, Inv, fp, h⟩ := SlotJob.dispatch E P (ClaimRunSlots.slotJob (U := False) (E.ok P) (hJ.bytes E hB P) hrun hK (E.hole P hhu) fun h ↦ ⟨E.idsOk, fun w hw ↦ ⟨E.idAt w, by rw [E.idAt]; exact hnw h w hw⟩⟩)
  exact ⟨X, Inv, fp, h.post_mono fun γ M h j hj d hd σ' d' hl ↦ by
    obtain ⟨cs, gs, h1, h2, h3⟩ := h j hj d hd σ' d' hl
    exact ⟨cs, gs, h1, fun w hw ↦ ⟨(h2 w hw).1.1, (h2 w hw).2⟩, h3⟩⟩

/-- Claims that allocate and keep no block are safe on the machine, for one place of their stacks. -/
theorem ClaimRunAlloc.safe {Inv : DataMem → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} (hrun : ClaimRunAlloc D.rt D.S D.T D.tbs ids D.job D.cell Inv J eff W R N D.stop)
    (E : EntryAt D) (hB : BarFix D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (hc : Confined eff W R D.cell)
    (hap : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) (hJ : JobOk D J R W)
    (hInv : ∀ c d, ClaimOf D.T D.job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = D.m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d)
    (hhu : HoleUnmapped D.m.dmem) (hnw : ids → ∀ w < D.T, NoWrap (D.tbs w + addrOf workerIdDtpoffLabel) 8) :
    ∃ (X : Type) (I : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem D.S D.T D.stk D.m j M d → ∀ σ' d', Late D.rt D.T D.wp D.tbs γ.rt d σ' d' → LocalReal D False W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) { γ with rt := σ' } d') I fp :=
  LocalJob.dispatch E P (ClaimRunAlloc.localJob (E.ok P) (hJ.bytes E hB P) hrun hc hap hInv (E.hole P hhu) fun h ↦ ⟨E.idsOk, fun w hw ↦ ⟨E.idAt w, by rw [E.idAt]; exact hnw h w hw⟩⟩)

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop₀ : MachineState → Prop} {stop : Prop → MachineState → Prop}

/-- **A dispatch of claims that allocate and use their worker's slot**, from the opening of the dispatch to the end of the site's wait: a claim
stops, or the site is at `out` in a state of `I`, the wait over, and memory is as `SlotReal` says: the slots hold what the claims left, in
their order, with the blocks that they kept. -/
theorem ClaimRunSlots.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA0 : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop₀) (hst : ∀ short, StopsOk (stop short)) {ids : Prop}
    {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    (hrun : ∀ short : Prop, @ClaimRunSlots (Host.because short) rt S T tbs ids job cell J K R W Q N (stop short) m.dmem) (hK : SlotUse T job.tasks J K R W Q m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ stk mem) J R W)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ DrainStop stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ (fun _ ↦ 0) m.dmem) False False K W Q γ st.data.dmem) o := by
  have e := there_wp hA0.there
  subst e
  obtain ⟨μ, hopen⟩ := hA0.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ (fun _ ↦ 0) m.dmem) False False
    K W Q γ d) slot out priv J₀ I stop μ _ o m hA0.pre hA0.cellEq hA0.rtAt hA0.tls hA0.cells
    hA0.loc hA0.there hA0.room hA0.entry0 hA0.exited0 hopen hA0.quiet hst fun short stk mem P ↦ ⟨hA0.slots stk mem, ?_⟩).mono fun st h ↦ h.imp_right ?_
  · have hA := hA0.restop (hst short)
    exact ClaimRunSlots.safe (H := Host.because short) (hrun short) (hA.entry stk mem) (hA.pool stk mem) P hK ((hJ stk mem).restop (stop short)) hhu hnw
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, hγ⟩

/-- **A dispatch of claims that allocate and keep no block**, with the premises and the result of `ClaimRunIn.dispatch`. -/
theorem ClaimRunAlloc.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA0 : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop₀) (hst : ∀ short, StopsOk (stop short)) {ids : Prop}
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {N : Prop → Claim → Nat}
    (hrun : ∀ short : Prop, @ClaimRunAlloc (Host.because short) rt S T tbs ids job cell Inv J eff W R (N short) (stop short)) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ DrainStop stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA0.there
  subst e
  obtain ⟨μ, hopen⟩ := hA0.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ LocalReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ (fun _ ↦ 0) m.dmem) False W
    (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c m.dmem).get? q) γ d) slot out priv J₀ I stop μ _ o m hA0.pre hA0.cellEq hA0.rtAt hA0.tls hA0.cells
    hA0.loc hA0.there hA0.room hA0.entry0 hA0.exited0 hopen hA0.quiet hst fun short stk mem P ↦ ⟨hA0.slots stk mem, ?_⟩).mono fun st h ↦ h.imp_right ?_
  · have hA := hA0.restop (hst short)
    exact ClaimRunAlloc.safe (H := Host.because short) (hrun short) (hA.entry stk mem) (hA.pool stk mem) P hc hap ((hJ stk mem).restop (stop short)) hInv hhu hnw
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_late (m' := { m with dmem := st.data.dmem })
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ (fun _ ↦ 0) m.dmem) hc hap hγ
      (fun _ _ ↦ rfl) hA0.pre.2.2.2.2.2.2.2.2 hA0.there.array.1⟩, hγ.2.1⟩

#guard_axioms ClaimRunSlots.slotJob
#guard_axioms ClaimRunAlloc.localJob
#guard_axioms ClaimRunSlots.dispatch
#guard_axioms ClaimRunAlloc.dispatch

end

end

end ProverAsm.Runtime
