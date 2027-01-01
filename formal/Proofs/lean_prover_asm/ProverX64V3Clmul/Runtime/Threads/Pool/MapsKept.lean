import ProverX64V3Clmul.Runtime.Threads.Pool.Mapped

/-!
# A library call unmaps no byte of the caller's it does not get back (threads, K2; DRAFT of a trusted clause)

`MapsKept C` is the clause `mapsWr` that `drafts/live/MAPSWR.diff` adds to `LibContracts`: a call of `C` leaves every
byte that was data memory at its start and that the library does not own at its end data memory. Here, before the
trusted text changes, it is checked on two small libraries:

- `unmapLib` unmaps a freed block and owns it after the call (glibc's `free` of an `mmap`ed chunk, `realloc` that
  moves a block): it meets the clause (`unmapLib_maps`);
- `wrongLib` unmaps a byte of the caller's it writes and does not own after: it fails it (`wrongLib_fails`).

When the clause lands, `MapsKept` moves to `Design/X64.lean` and this file keeps the two examples.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- **A call unmaps no byte of the caller's that it does not get back** (the draft clause `mapsWr`). -/
def MapsKept {G : Type} (C : LibCalls G) : Prop :=
  ∀ tb g st P, C.call tb g st P → C.call tb g st fun g' st' ↦ P g' st' ∧
    ∀ q, ¬ C.own g' q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome

/-- The state `st` with the byte `q0` no longer data memory. -/
def unmapAt (q0 : BitVec 64) (st : MachineState) : MachineState :=
  ⟨{ st.data with dmem := st.data.dmem.erase q0 }, st.pc⟩

theorem unmapAt_get {q0 q : BitVec 64} {st : MachineState} :
    ((unmapAt q0 st).data.dmem.get? q) = if q0 = q then none else st.data.dmem.get? q := by
  simp only [unmapAt, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, beq_iff_eq]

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

/-- **A library that unmaps a freed block meets the clause**: the block is its own after the call. -/
theorem unmapLib_maps (q0 : BitVec 64) : MapsKept (unmapLib q0) := fun _ _ st _ h ↦ ⟨h, fun q hq hm ↦ by
  show ((unmapAt q0 st).data.dmem.get? q).isSome
  rw [unmapAt_get, ite_eq_right fun e ↦ hq ⟨rfl, e.symm⟩]
  exact hm⟩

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

/-- **The wrong library fails the clause**: from a state where `q0` is data memory, its call leaves `q0` unmapped,
though the library does not own it. -/
theorem wrongLib_fails (q0 : BitVec 64) (st : MachineState) (hm : (st.data.dmem.get? q0).isSome) :
    ¬ MapsKept (wrongLib q0) := fun h ↦ by
  have hc := h 0#64 () st (fun _ _ ↦ True) trivial
  have h2 : ((unmapAt q0 st).data.dmem.get? q0).isSome := hc.2 q0 (fun h ↦ h) hm
  rw [unmapAt_get, ite_eq_left rfl] at h2
  exact Bool.false_ne_true h2

end ProverAsm.Threads.Pool
