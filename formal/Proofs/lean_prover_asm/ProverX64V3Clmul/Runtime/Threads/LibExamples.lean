import ProverX64V3Clmul.Runtime.Threads.Design.X64
import Elf.X64.Sym.Lemmas

/-!
# Right and wrong libraries for the clauses `MapsKept`, `OtherCalls` and `SpawnOk` (threads)

Each clause of the library's contracts that this file checks rejects a library it should reject and accepts one it
should accept (`formal-statements`, the vacuity checks); that one library meets every clause together is
`Start.libModel_exists`.

- `MapsKept`: `unmapLib` unmaps a freed block and owns it after the call (glibc's `free` of an `mmap`ed chunk,
  `realloc` that moves a block): it meets the clause (`unmapLib_maps`); `wrongLib` unmaps a byte of the caller's that
  it writes and does not own after the call: it fails it (`wrongLib_fails`).
- `OtherCalls`: `wrongLib` writes its byte at every call, `log10`'s among them, where group A's row writes no byte of
  the caller's but the stack and the `errno` word: it fails the clause (`wrongLib_not_others`), from any state at
  `log10` at which its byte is neither.
- `SpawnOk`: a `pthread_create` that succeeds, returning `0` and giving a thread at the start routine with its
  argument, on a stack of the layout, meets it (`newSpawn_ok`); one that unmaps a byte of the caller's that the
  library does not own (`unmapSpawn_fails`), one whose thread starts at another routine (`otherSpawn_fails`) and one
  that returns `0` with no thread (`noThreadSpawn_fails`) fail it.
-/

namespace ProverAsm.Threads.LibExamples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- The state `st` with the byte `q0` no longer data memory. -/
def unmapAt (q0 : BitVec 64) (st : MachineState) : MachineState :=
  ⟨{ st.data with dmem := st.data.dmem.erase q0 }, st.pc⟩

theorem unmapAt_get {q0 q : BitVec 64} {st : MachineState} :
    ((unmapAt q0 st).data.dmem.get? q) = if q0 = q then none else st.data.dmem.get? q := by
  simp only [unmapAt, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, beq_iff_eq]

/-! ## `MapsKept` -/

/-- A library whose one call frees the block `{q0}` and unmaps it at once, the block being its own after the call
(the state `true`). -/
def unmapLib (q0 : BitVec 64) : LibCalls Bool where
  call _ _ st P := P true (unmapAt q0 st)
  rd _ _ _ _ := False
  wr _ _ _ _ := False
  own g q := g = true ∧ q = q0
  ok _ := True
  ok_keep _ _ _ _ h := ⟨h, fun _ ↦ trivial⟩
  mono _ _ _ _ _ h hp := h _ _ hp
  frame _ _ st _ h := ⟨h, fun q hq ↦ by
    show (unmapAt q0 st).data.dmem.get? q = st.data.dmem.get? q
    rw [unmapAt_get, ite_eq_right fun e ↦ hq (.inr (.inr ⟨rfl, e.symm⟩))]⟩
  agree _ _ st _ _ h _ := ⟨unmapAt q0 st, h, rfl, rfl, fun _ hq ↦ by rcases hq with h | h <;> exact h.elim⟩
  fenced _ _ _ := true

/-- **A library that unmaps a freed block meets `MapsKept`**: the block is its own after the call. -/
theorem unmapLib_maps (q0 : BitVec 64) : MapsKept (unmapLib q0) := fun _ _ st _ h ↦ ⟨h, fun q hq hm ↦ by
  show ((unmapAt q0 st).data.dmem.get? q).isSome
  rw [unmapAt_get, ite_eq_right fun e ↦ hq ⟨rfl, e.symm⟩]
  exact hm, fun hnc _ q h1 h2 ↦ by
  show ((unmapAt q0 st).data.dmem.get? q).isNone
  rw [unmapAt_get]
  split
  · rfl
  · exact hnc q h1 h2⟩

/-- A WRONG library: its one call writes the caller's byte `q0` by unmapping it, and owns nothing. -/
def wrongLib (q0 : BitVec 64) : LibCalls Unit where
  call _ _ st P := P () (unmapAt q0 st)
  rd _ _ _ _ := False
  wr _ _ _ q := q = q0
  own _ _ := False
  ok _ := True
  ok_keep _ _ _ _ h := ⟨h, fun _ ↦ trivial⟩
  mono _ _ _ _ _ h hp := h _ _ hp
  frame _ _ st _ h := ⟨h, fun q hq ↦ by
    show (unmapAt q0 st).data.dmem.get? q = st.data.dmem.get? q
    rw [unmapAt_get, ite_eq_right fun e ↦ hq (.inl e.symm)]⟩
  agree _ _ st _ _ h _ := ⟨unmapAt q0 st, h, rfl, rfl, fun q hq ↦ by
    rcases hq with hq | hq
    · exact hq.elim
    · rw [hq, unmapAt_get, unmapAt_get, ite_eq_left rfl, ite_eq_left rfl]⟩
  fenced _ _ _ := true

/-- **The wrong library fails `MapsKept`**: from a state where `q0` is data memory, its call leaves `q0` unmapped,
though the library does not own it. -/
theorem wrongLib_fails (q0 : BitVec 64) (st : MachineState) (hm : (st.data.dmem.get? q0).isSome) :
    ¬ MapsKept (wrongLib q0) := fun h ↦ by
  have hc := h 0#64 () st (fun _ _ ↦ True) trivial
  have h2 : ((unmapAt q0 st).data.dmem.get? q0).isSome := hc.2.1 q0 (fun h ↦ h) hm
  rw [unmapAt_get, ite_eq_left rfl] at h2
  exact Bool.false_ne_true h2

/-! ## `OtherCalls` -/

/-- Group A's row of `log10`: no memory, no stack beyond the runtime's. -/
def log10Row : OtherRow := ⟨"log10", none, fun _ _ ↦ False, fun _ _ ↦ False, 0⟩

theorem log10Row_mem : log10Row ∈ otherRows := List.Mem.head _

/-- **The wrong library fails `OtherCalls`**: at `log10`'s entry its call writes `q0`, which `log10`'s row does not
let it write when `q0` is neither on the call's stack nor in the thread's `errno` word. No call's semantics is
needed: the clause fixes the call's writes (`C.wr`), and `wrongLib`'s are `{q0}`. -/
theorem wrongLib_not_others [Host] (q0 : BitVec 64) (rt : Runtime) (off tb : BitVec 64)
    (B : Unit → BitVec 64 → Nat → Prop) (K : Unit → Nat → Prop) (m : MachineData)
    (hs : ¬ scratch m (otherRt rt log10Row).budget q0) (he : ¬ InRange (tb + off) 4 q0) :
    ¬ OtherCalls rt (wrongLib q0) off B K := fun h ↦ by
  have hw := congrFun (h.1 log10Row log10Row_mem tb () ⟨m, Kraken.label! "log10"⟩
    ⟨rfl, fun _ hn ↦ by simp [log10Row] at hn⟩).2.1 q0
  have hq : libWr (otherRt rt log10Row) (fun m q ↦ log10Row.wr m q ∨ InRange (tb + off) 4 q) m q0 :=
    cast hw (rfl : q0 = q0)
  rcases hq with hq | hq | hq
  · exact hs hq
  · exact hq
  · exact he hq

/-! ## `SpawnOk` -/

open NativeRustcX64.Sym (get64_set64_self get64_set64_ne)

/-- The creator's return from `pthread_create` entered at `st`: at its return address, RSP 8 higher, RAX `rax`, the
direction flag clear, the memory `d`, the other registers kept. -/
def spawnRet (st : MachineState) (rax : BitVec 64) (d : DataMem) : MachineState :=
  ⟨{ st.data with regs := (st.data.regs.set64 .rax rax).set64 .rsp (rspOf st.data + 8#64), dmem := d, df := false },
    retOf st.data⟩

/-- The thread that `pthread_create` entered at `st` starts: running at `pc`, its argument (RCX) in RDI, RSP `sp`,
the direction flag clear, its block `L.tls i`. -/
def newThr (L : PoolLayout) (i : Nat) (sp : BitVec 64) (pc : Int64) (st : MachineState) : Thr MachineState :=
  ⟨⟨{ st.data with regs := (st.data.regs.set64 .rdi (reg st.data .rcx)).set64 .rsp sp, df := false }, pc⟩,
    (L.tb i), .run⟩

/-- A `pthread_create` that succeeds: it returns `0`, changes no byte and no state of the library, and gives thread
`i` of `L`, at the start routine (RDX) on the RSP `sp`. -/
def newSpawn {G : Type} (L : PoolLayout) (i : Nat) (sp : BitVec 64) (_ : BitVec 64) (g : G) (st : MachineState)
    (g' : G) (st' : MachineState) (o : Option (Thr MachineState)) : Prop :=
  g' = g ∧ st' = spawnRet st 0#64 st.data.dmem ∧ o = some (newThr L i sp (Int64.ofBitVec (reg st.data .rdx)) st)

/-- A WRONG `pthread_create`: it unmaps the caller's byte `q0`, returns an error and starts no thread. -/
def unmapSpawn {G : Type} (q0 : BitVec 64) (_ : BitVec 64) (g : G) (st : MachineState) (g' : G)
    (st' : MachineState) (o : Option (Thr MachineState)) : Prop :=
  g' = g ∧ st' = spawnRet st 1#64 (unmapAt q0 st).data.dmem ∧ o = none

/-- A WRONG `pthread_create`: as `newSpawn`, but its thread starts at `a`, not at the start routine. -/
def otherSpawn {G : Type} (L : PoolLayout) (i : Nat) (sp : BitVec 64) (a : Int64) (_ : BitVec 64) (g : G)
    (st : MachineState) (g' : G) (st' : MachineState) (o : Option (Thr MachineState)) : Prop :=
  g' = g ∧ st' = spawnRet st 0#64 st.data.dmem ∧ o = some (newThr L i sp a st)

/-- A WRONG `pthread_create`: it returns `0`, success, and starts no thread. -/
def noThreadSpawn {G : Type} (_ : BitVec 64) (g : G) (st : MachineState) (g' : G) (st' : MachineState)
    (o : Option (Thr MachineState)) : Prop :=
  g' = g ∧ st' = spawnRet st 0#64 st.data.dmem ∧ o = none

theorem spawnRet_rax (st : MachineState) (rax : BitVec 64) (d : DataMem) :
    reg (spawnRet st rax d).data .rax = rax :=
  (get64_set64_ne (st.data.regs.set64 .rax rax) (r := .rsp) (r' := .rax) _ (by decide)).trans
    (get64_set64_self _ _ _)

section
variable {G : Type} (Call : LibCalls G) (rt : Runtime) (L : PoolLayout)

/-- **A `pthread_create` that succeeds meets `SpawnOk`**, for a thread `i` of `L` on an RSP `sp` in its stack, `8`
modulo `16`. -/
theorem newSpawn_ok {i : Nat} {sp : BitVec 64} (hi : i < L.T) (hal : sp.toNat % 16 = 8)
    (h0 : InRange (L.stack i).1 (L.stack i).2 sp) (h7 : InRange (L.stack i).1 (L.stack i).2 (sp + 7#64)) :
    SpawnOk Call (newSpawn L i sp) rt L := by
  rintro tb g st g' st' o ⟨rfl, rfl, rfl⟩
  have hsp : rspOf (newThr L i sp (Int64.ofBitVec (reg st.data .rdx)) st).st.data = sp := by
    exact get64_set64_self (st.data.regs.set64 .rdi (reg st.data .rcx)) .rsp sp
  refine ⟨⟨rfl, get64_set64_self (st.data.regs.set64 .rax 0#64) .rsp (rspOf st.data + 8#64), fun _ _ ↦ rfl,
    ⟨fun r hr ↦ by cases r <;> first | rfl | (simp [calleeSaved] at hr), fun _ _ h ↦ h⟩, rfl, ?_, fun h ↦ h⟩, ?_, id⟩
  · rw [spawnRet_rax]
    simp
  · rintro t ⟨⟩
    exact ⟨i, hi, rfl, rfl, rfl,
      (get64_set64_ne (st.data.regs.set64 .rdi (reg st.data .rcx)) (r := .rsp) (r' := .rdi) _ (by decide)).trans
        (get64_set64_self _ _ _), rfl, hsp ▸ hal, hsp ▸ h0, hsp ▸ h7⟩

/-- **A `pthread_create` that unmaps the caller's byte fails `SpawnOk`**: from a state where `q0` is data memory and
not the library's, its spawn leaves `q0` unmapped. -/
theorem unmapSpawn_fails (q0 tb : BitVec 64) (g : G) (st : MachineState) (hm : (st.data.dmem.get? q0).isSome)
    (hno : ¬ Call.own g q0) : ¬ SpawnOk Call (unmapSpawn q0) rt L := fun h ↦ by
  have h2 := (h tb g st g _ none ⟨rfl, rfl, rfl⟩).1.2.2.2.1.2 q0 hno hm
  change ((unmapAt q0 st).data.dmem.get? q0).isSome = true at h2
  rw [unmapAt_get, ite_eq_left rfl] at h2
  exact Bool.false_ne_true h2

/-- **A `pthread_create` whose thread starts at another routine fails `SpawnOk`**: from a state whose RDX is not
`a`. -/
theorem otherSpawn_fails {i : Nat} {sp : BitVec 64} {a : Int64} (tb : BitVec 64) (g : G) (st : MachineState)
    (ha : a ≠ Int64.ofBitVec (reg st.data .rdx)) : ¬ SpawnOk Call (otherSpawn L i sp a) rt L := fun h ↦ by
  obtain ⟨_, _, _, _, hpc, _⟩ := (h tb g st g _ _ ⟨rfl, rfl, rfl⟩).2.1 _ rfl
  exact ha hpc

/-- **A `pthread_create` that returns `0` with no thread fails `SpawnOk`.** -/
theorem noThreadSpawn_fails (tb : BitVec 64) (g : G) (st : MachineState) : ¬ SpawnOk Call noThreadSpawn rt L :=
  fun h ↦ by
    have h2 := (h tb g st g _ none ⟨rfl, rfl, rfl⟩).1.2.2.2.2.2.1
    rw [spawnRet_rax] at h2
    exact Bool.false_ne_true (h2.mp rfl)

end

end ProverAsm.Threads.LibExamples
