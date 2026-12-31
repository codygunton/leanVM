module

public import ProverAsm.Runtime.X64.Eprint.Contract
import ProverAsm.Heavy

/-!
# The calls of `write` that a message on `stderr` makes

- `WriteCalls`: what the code takes of `write` and `__errno_location`. A call of `write` for the descriptor 2 gives a count of at most
  the count asked, or `-1` with `errno`, and changes the runtime's memory and its own stack only. `Cm` says whether it returns, and `U`
  what holds of a result that std answers by the same call again (`EINTR`).
- **`Keeps`**: how a walk remembers its calls. `E n F` is the set of its ends with the calls `F` kept, and `n` bounds the results to come that
  ask again. The walks are proved once for each such `E`: `Ends.lean` has two, one for the runs from a state and one for a given execution.
- `Through`: a contract of a function in this form. From its precondition the run comes to an end in `E n F` if it does so from each
  return, with more calls kept and with any bound.
- `WriterPost`: what a function that formats to the writer at `a` gives. AL is `0` and the writer has no error, or AL is not `0` and the writer
  has an error, after a failed `write` among the calls kept.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit (BackFrom)

@[expose] public section

/-- std's error for a call of `write` that writes nothing. -/
abbrev writeZeroLabel : Label := ".Lanon.ede07d033bc2e1c2ddd5b4dfaf459ed7.126"

/-- A set of calls of `write`, each with its state at the entry and its state at the return. -/
abbrev Kept := MachineData → MachineData → Prop

/-- Each call of `F` is one of `F'`. -/
def Kept.Le (F F' : Kept) : Prop := ∀ c r, F c r → F' c r

/-- The calls `F` and the call from `c` with the return `r`. -/
def Kept.add (F : Kept) (c r : MachineData) : Kept := fun c' r' ↦ F c' r' ∨ c' = c ∧ r' = r

/-- The entry of `write` for the descriptor 2 and a buffer of the caller's that is not empty. -/
def WriteEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CallPre rt S σ m ∧ reg m .rdi = 2#64 ∧ 0 < (reg m .rdx).toNat ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat

/-- **What the code takes of the C library**, with `S` bytes of stack for each call and `errno` at `e`. -/
structure WriteCalls [Host] (rt : Runtime) (Cm : Hrk.CallRel) (U : AskRel) (S : Nat) (e : BitVec 64) : Prop where
  errno : ErrnoLocationSpec rt S e
  write : ∀ σ, CallSpec Cm "write" (WriteEntry rt S σ) fun m m' ↦
    IoPostWith rt U S σ (fun _ ↦ False) (FailedIntr e) m m' ∧ CountOk (reg m .rdx).toNat m'

/-- **The ends `E n F` of a walk that keeps the calls `F`**, with `n` a bound on the results to come that ask for the same call again. `I σ d n`
ties the bound to the library's state, `U` is what the contract says of a result that asks again, and `D n` are the ends after such a
result, which lowers the bound (`down`). A loop may take a new bound (`start`). At a call of `write`, with RSP below `top`, the walk may go
on from each return with this call kept too (`call`). -/
structure Keeps [Host] (rt : Runtime) (Cm : Hrk.CallRel) (U : AskRel) (I : RtState → DataMem → Nat → Prop) (e : BitVec 64) (top : Nat)
    (E D : Nat → Kept → MachineState → Prop) : Prop where
  up : ∀ {n : Nat} {F F' : Kept}, F.Le F' → ∀ st, E n F st → E n F' st
  start : ∀ {σ : RtState} {d : DataMem}, rt.Inv σ d → ∀ n, ∃ n', I σ d n' ∧ ∀ F st, E n' F st → E n F st
  frame : ∀ {σ : RtState} {m m' : MachineData} {n : Nat}, I σ m.dmem n → (∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p) → I σ m'.dmem n
  down : ∀ {σ σ' : RtState} {d d' : DataMem} {n : Nat} {F : Kept} {st : MachineState}, U σ d σ' d' → I σ d n →
    (∀ n' < n, I σ' d' n' → Eventually (step1 Host.exe) (E n' F) st) → Eventually (step1 Host.exe) (D n F) st
  call : ∀ {n : Nat} {F : Kept} {st : MachineState} {P : MachineState → Prop}, st.pc = Kraken.label! "write" → reg st.data .rdi = 2#64 →
    (rspOf st.data).toNat + 8 < top → Cm st (fun r ↦ r.pc = retOf st.data ∧ rspOf r.data = rspOf st.data + 8#64 ∧ P r) →
    (∀ r, r.pc = retOf st.data → rspOf r.data = rspOf st.data + 8#64 ∧ P r → ∀ Y : Kept → MachineState → Prop,
      (∀ F st, E n F st → Y F st) → (FailedIntr e r.data → ∀ F st, D n F st → Y F st) →
        Eventually (step1 Host.exe) (Y (F.add st.data r.data)) r) → Eventually (step1 Host.exe) (E n F) st

/-- **A contract of the function `l` for the ends `E`**: from `P` the run comes to `E n F` if it does so from each return with `Q`. -/
def Through [Host] (E : Nat → Kept → MachineState → Prop) (l : Label) (P : MachineData → Prop) (Q : Kept → MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, P m → ∀ n F, (∀ n' F' r, F.Le F' → BackFrom m r → Q F' m r.data → Eventually (step1 Host.exe) (E n' F') r) →
    Eventually (step1 Host.exe) (E n F) ⟨m, Kraken.label! l⟩

/-- **The writer for `stderr` at `a`**, but its error and the borrow flag. -/
structure WriterBase [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (m : MachineData) : Prop where
  call : CallPre rt S σ m
  lock : ∃ x : BitVec 64, WordAt m.dmem a 8 x.toNat ∧ WordAt m.dmem x 8 (addrOf stderrLabel).toNat ∧ (NoWrap a 8 ∧ NoWrap x 8) ∧
    ∀ i < 8, Unwritten σ S (writerRegions a) m (a + BitVec.ofNat 64 i) ∧ Unwritten σ S (writerRegions a) m (x + BitVec.ofNat 64 i)
  regions : Writable σ S (writerRegions a) m
  words : ∀ w ∈ writerWords, WordAt m.dmem w.1 8 w.2.toNat ∧ ∀ i < 8, Unwritten σ S (writerRegions a) m (w.1 + BitVec.ofNat 64 i)

/-- **The writer for `stderr` at `a`**, as the functions that format find it: without an error, `stderr` not borrowed. -/
structure WriterAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (m : MachineData) : Prop extends
    WriterBase rt S σ a m where
  error : WordAt m.dmem (a + 8#64) 8 0
  borrow : WordAt m.dmem (addrOf stderrLabel + 16#64) 8 0

/-- **What a function that formats to the writer at `a` gives** (`WritePost`, for a writer that need not be in RDI). -/
def WriterPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (e a : BitVec 64) (F : Kept) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (InRegions (writerRegions a)) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
    m'.df = false ∧ OsStep m.dmem m'.dmem ∧ WordAt m'.dmem (addrOf stderrLabel + 16#64) 8 0 ∧
    ((reg m' .rax).setWidth 8 = 0#8 ∧ WordAt m'.dmem (a + 8#64) 8 0 ∨
      (reg m' .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt m'.dmem (a + 8#64) 8 w.toNat) ∧ FailedWrite e F)

/-- **The image's words and constants on the host**: a word that the writer reads does not wrap around, and std's constant for a call that
writes nothing is an address that is a multiple of `4` and not `0`. -/
structure WriterImage [Kraken.Labels] : Prop where
  words : ∀ w ∈ writerWords, NoWrap w.1 8
  zero : (addrOf writeZeroLabel).toNat % 4 = 0 ∧ addrOf writeZeroLabel ≠ 0#64

/-- The `n` bytes from `p` are a text that the writer takes: data memory that no function of the writer changes. -/
def TextAt [Kraken.Labels] (σ : RtState) (S : Nat) (a : BitVec 64) (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  NoWrap p n ∧ ∀ i < n, Unwritten σ S (writerRegions a) m (p + BitVec.ofNat 64 i)

end

public section

theorem Kept.Le.refl {F : Kept} : F.Le F := fun _ _ h ↦ h

theorem Kept.Le.trans {F F' F'' : Kept} (h : F.Le F') (h' : F'.Le F'') : F.Le F'' := fun c r x ↦ h' c r (h c r x)

theorem Kept.le_add {F : Kept} {c r : MachineData} : F.Le (F.add c r) := fun _ _ ↦ .inl

theorem FailedWrite.mono {e : BitVec 64} {F F' : Kept} (h : F.Le F') : FailedWrite e F → FailedWrite e F' :=
  fun ⟨c, r, h1, h2⟩ ↦ ⟨c, r, h c r h1, h2⟩

/-- **`core::fmt::write`'s entry has the writer.** -/
theorem WritePre.writer [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {M : Message} {m : MachineData} (h : WritePre rt S σ M m) :
    WriterAt rt S σ (reg m .rdi) m :=
  ⟨⟨h.call, h.lock, h.regions, h.msg.words⟩, h.error, h.borrow⟩

end

end ProverAsm.Runtime.Eprint
