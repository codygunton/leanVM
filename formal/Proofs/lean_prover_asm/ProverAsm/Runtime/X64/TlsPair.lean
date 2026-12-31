module

public import ProverX64V3Clmul.Runtime.Common
public import Bridge.ProverAsm.Statement.Tables
public import Elf.X64.Sym.Bytes
public import Elf.X64.Sym.Lemmas
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# The thread-local pair and the linker's move

The pinned code finds its thread's block by `leaq S@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`. In an executable the
linker writes `mov %fs:0, %rax` with three prefixes in the pair's 12 bytes: RAX becomes the word at the thread pointer,
and nothing else changes but the instruction pointer.

- `pair_call`: what the machine reaches after the pair, from `TlsGetAddrSpec`: the contract's postcondition from the
  state at the callee's entry (`CallPost`).
- `CallPost.pairPost`: the same in terms of the state before the pair (`PairPost`), the pushed word a part of the
  scratch stack.
- `movRax_pairPost`: the state after the move meets `PairPost`. So what a proof concludes from `PairPost` holds after
  the move too (`relaxed_refines`).
- `CallPost.slot`, `movRax_not_callPost`: `CallPost` says more, that the 8 bytes below RSP still hold the return address.
  The move does not write them. `movRax_callPost` and `of_callPost`: this is the only difference.

The move reads the thread pointer's own word. That it holds the thread pointer (`WordAt m.dmem tp 8 tp.toNat`, the
first word of the thread control block) is a fact of the loader and the C library, a hypothesis here.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsPair

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Runtime ProverAsm.Statement

@[expose] public section

/-- `leaq ld(%rip), %rdi; callq __tls_get_addr@PLT`. -/
def pairCode (ld : _root_.Label) : List Directive :=
  [ .instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction })),
    .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction)))) ]

/-- The state at the callee's entry: RDI the address `A` of the `tls_index`, the return address `ret` pushed. -/
def called (m : MachineData) (A : BitVec 64) (ret : Int64) : MachineData :=
  { m with
    regs := (m.regs.set64 .rdi A).set64 .rsp (rspOf m - 8#64)
    dmem := Mem.storeInt m.dmem (rspOf m - 8#64) 8 ret.toBitVec.toInt }

/-- The state after the linker's move: RAX the word `v`, all else as before. -/
def movRax (m : MachineData) (v : BitVec 64) : MachineData := { m with regs := m.regs.set64 .rax v }

/-- What the machine does at the linker's 12 bytes, the thread pointer `tp`: it reads the word at `tp` into RAX. -/
def MovFs0 (tp : BitVec 64) (s s' : MachineState) : Prop :=
  ∃ w, WordAt s.data.dmem tp 8 w ∧ s' = ⟨movRax s.data (BitVec.ofNat 64 w), s.pc + 12⟩

section
variable [Kraken.Labels]

/-- What the pair asks: the runtime's precondition with 8 more bytes of stack for the return address, the direction flag
clear, the operand's `tls_index` with the offset `0`, off the stack. -/
def PairPre (rt : Runtime) (S : Nat) (σ : RtState) (ld : _root_.Label) (m : MachineData) : Prop :=
  RtPre rt (S + 8) σ m ∧ ((rspOf m).toNat % 16 = 0 ∧ m.df = false) ∧ TlsIndexAt m.dmem (Kraken.label! ld).toBitVec ∧
    ∀ i < 16, ¬ scratchRet m (S + 8) ((Kraken.label! ld).toBitVec + BitVec.ofNat 64 i)

/-- The contract's return, from the state `m` at the callee's entry to `m'`: RAX the thread's block `tb`. -/
def CallPost (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m + 8#64 ∧ m'.df = false ∧
    ∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ reg m' .rax = tb ∧ HoleKept m m'

/-- What the pair gives, from the state `m` before it to `m'` after it. -/
def PairPost (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ m'.df = false ∧
    ∃ σ', RtPost rt (S + 8) σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ reg m' .rax = tb ∧ HoleKept m m'

end

end

public section

/-! ## The state at the callee's entry -/

private theorem isNone_of_kept {d d' : DataMem} (h : Kept d d') {p : BitVec 64} (hp : (d'.get? p).isNone) :
    (d.get? p).isNone := by
  cases e : d.get? p with
  | none => rfl
  | some v =>
    have := h p (by rw [e]; rfl)
    rw [Option.isNone_iff_eq_none] at hp
    rw [hp] at this
    exact absurd this (by decide)

theorem kept_storeInt (d : DataMem) (A : BitVec 64) (v : Int) : Kept d (Mem.storeInt d A 8 v) := fun q hq ↦ by
  rw [get?_storeInt _ A q 8 v (by decide)]
  split
  · next h =>
    rw [toBytes_getElem? 8 v _ h]
    rfl
  · exact hq

theorem sameOutside_storeInt (d : DataMem) (A : BitVec 64) (v : Int) :
    SameOutside d (Mem.storeInt d A 8 v) (InRange A 8) := fun q hq ↦ by
  rw [get?_storeInt _ A q 8 v (by decide)]
  split
  · next h => exact absurd h hq
  · rfl

/-- The 8 bytes of a word stored at `A` read back as the word. -/
theorem loadInt_storeInt_self (d : DataMem) (A x : BitVec 64) :
    Mem.loadInt (Mem.storeInt d A 8 x.toInt) A 8 = some (x.toNat : Int) := by
  rw [loadInt_of_get? _ A 8 (byteOf x) fun i hi ↦ ?_]
  · have h := ofBytes_byteOf x 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h, Nat.mod_eq_of_lt x.isLt]
  · rw [get?_storeInt _ A _ 8 _ (by decide), BitVec.add_comm A, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (by decide))]
    split
    · simpa using toBytes_setWidth x 8 i hi
    · next h => exact absurd hi h

theorem rspOf_called (m : MachineData) (A : BitVec 64) (ret : Int64) : rspOf (called m A ret) = rspOf m - 8#64 :=
  show ((m.regs.set64 .rdi A).set64 .rsp _).get64 .rsp = _ from get64_set64_self _ _ _

theorem retOf_called (m : MachineData) (A : BitVec 64) (ret : Int64) : retOf (called m A ret) = ret := by
  refine (retOf_of_loadInt ?_).trans (Int64.ofBitVec_toBitVec _)
  rw [rspOf_called]
  exact loadInt_storeInt_self _ _ _

theorem rdi_called (m : MachineData) (A : BitVec 64) (ret : Int64) : reg (called m A ret) .rdi = A := by
  show ((m.regs.set64 .rdi A).set64 .rsp _).get64 .rdi = A
  rw [get64_set64_ne _ _ (by decide), get64_set64_self]

theorem saved_called (m : MachineData) (A : BitVec 64) (ret : Int64) {r : Reg64} (hr : calleeSaved r = true) :
    (called m A ret).regs.get64 r = m.regs.get64 r := by
  show ((m.regs.set64 .rdi A).set64 .rsp _).get64 r = _
  rw [get64_set64_ne _ _ (fun h ↦ by subst h; exact absurd hr (by decide)),
    get64_set64_ne _ _ (fun h ↦ by subst h; exact absurd hr (by decide))]

theorem rspOf_movRax (m : MachineData) (v : BitVec 64) : rspOf (movRax m v) = rspOf m :=
  show (m.regs.set64 .rax v).get64 .rsp = m.regs.get64 .rsp from get64_set64_ne _ _ (by decide)

theorem rax_movRax (m : MachineData) (v : BitVec 64) : reg (movRax m v) .rax = v :=
  show (m.regs.set64 .rax v).get64 .rax = v from get64_set64_self _ _ _

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {ld : _root_.Label} {tb : BitVec 64}
  {m m' : MachineData}

/-- The 8 bytes below RSP are data memory. -/
theorem slot_mapped (h : RtPre rt (S + 8) σ m) {p : BitVec 64} (hp : InRange (rspOf m - 8#64) 8 p) :
    (m.dmem.get? p).isSome := by
  obtain ⟨hS, -, hmap⟩ := h.1
  unfold InRange at hp
  have h := hmap (S + (p - (rspOf m - 8#64)).toNat) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 (S + (p - (rspOf m - 8#64)).toNat) = p by
    generalize rspOf m = x at *
    bv_omega] at h

theorem slot_scratch (h : RtPre rt (S + 8) σ m) {p : BitVec 64} (hp : InRange (rspOf m - 8#64) 8 p) :
    scratchRet m (S + 8) p := by
  have hS := h.1.1
  unfold InRange at hp
  unfold scratchRet InRange
  revert hS hp
  generalize rspOf m = x
  intro hS hp
  bv_omega

theorem rtPre_called (h : RtPre rt (S + 8) σ m) (A : BitVec 64) (ret : Int64) : RtPre rt S σ (called m A ret) :=
  RtPre.of_push (j := 8) h (rspOf_called m A ret) (kept_storeInt _ _ _) (sameOutside_storeInt _ _ _)

/-! ## What the model gives -/

omit [Kraken.Labels] in
private theorem below_called {m1 : MachineData} (hr : rspOf m1 = rspOf m - 8#64) {p : BitVec 64}
    (h : scratch m1 S p) : scratch m (S + 8) p := by
  unfold scratch InRange at h ⊢
  rw [hr, BitVec.sub_sub, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.add_comm] at h
  exact Nat.lt_add_right 8 h

omit [Kraken.Labels] in
private theorem slot_below {p : BitVec 64} (h : InRange (rspOf m - 8#64) 8 p) : scratch m (S + 8) p := by
  unfold InRange at h
  unfold scratch InRange
  revert h
  generalize rspOf m = x
  intro h
  bv_omega

omit [Kraken.Labels] in
/-- What a call changes from `m1`, the state after a push of 8 bytes from `m`, it changes from `m`. -/
private theorem frame_called {m1 : MachineData}
    (hr : rspOf m1 = rspOf m - 8#64) (hk : Kept m.dmem m1.dmem)
    (hw : SameOutside m.dmem m1.dmem (InRange (rspOf m - 8#64) 8))
    (h : SameOutside m1.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m1 S p ∨ (fun _ ↦ False) p ∨ (m1.dmem.get? p).isNone)) :
    SameOutside m.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m (S + 8) p ∨ (fun _ ↦ False) p ∨ (m.dmem.get? p).isNone) := fun p hp ↦ by
  refine (h p fun h ↦ ?_).trans (hw p fun h ↦ hp (.inr (.inl (slot_below h))))
  rcases h with h | h | h | h
  · exact hp (.inl h)
  · exact hp (.inr (.inl (below_called hr h)))
  · exact h
  · exact hp (.inr (.inr (.inr (isNone_of_kept hk h))))

private theorem pairPost_of_push {m1 : MachineData} (hrt : RtPre rt (S + 8) σ m) (hr : rspOf m1 = rspOf m - 8#64)
    (hsv : ∀ r, calleeSaved r = true → m1.regs.get64 r = m.regs.get64 r) (hk : Kept m.dmem m1.dmem)
    (hw : SameOutside m.dmem m1.dmem (InRange (rspOf m - 8#64) 8)) (h : CallPost rt S σ tb m1 m') :
    PairPost rt S σ tb m m' := by
  obtain ⟨hrsp, hdf, σ', ⟨hs, hinv, hla, hso, hown, hgs, hth⟩, hlive, hrax, hhole⟩ := h
  refine ⟨by rw [hrsp, hr, BitVec.sub_add_cancel], hdf, σ', ⟨⟨fun r hr' ↦ (hs.1 r hr').trans (hsv r hr'),
    fun p hp hm ↦ hs.2 p hp (hk p hm)⟩, hinv, hla, frame_called hr hk hw hso, fun p hp ↦ ?_, hgs, hth⟩, hlive, hrax,
    fun p hp hn ↦ hhole p hp ?_⟩
  · rcases hown p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl (isNone_of_kept hk h))
    · exact h.elim
  · rw [hw p fun h ↦ ?_]
    · exact hn
    · have := slot_mapped hrt h
      rw [Option.isNone_iff_eq_none] at hn
      rw [hn] at this
      exact absurd this (by decide)

/-- **The contract's return in terms of the state before the pair**: the pushed word is a part of the scratch stack. -/
theorem CallPost.pairPost (hpre : RtPre rt (S + 8) σ m) {A : BitVec 64} {ret : Int64}
    (h : CallPost rt S σ tb (called m A ret) m') : PairPost rt S σ tb m m' :=
  pairPost_of_push hpre (rspOf_called m A ret) (fun _ ↦ saved_called m A ret) (kept_storeInt _ _ _)
    (sameOutside_storeInt _ _ _) h

/-- **After the contract's return the 8 bytes below RSP still hold the return address**: they are not the callee's
scratch stack, nor the runtime's. -/
theorem CallPost.slot (hpre : RtPre rt (S + 8) σ m) {A : BitVec 64} {ret : Int64}
    (h : CallPost rt S σ tb (called m A ret) m') {p : BitVec 64} (hp : InRange (rspOf m - 8#64) 8 p) :
    m'.dmem.get? p = (called m A ret).dmem.get? p := by
  obtain ⟨-, -, σ', ⟨-, -, -, hso, -⟩, -⟩ := h
  refine hso p fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hpre.2.2.2.1 p (slot_scratch hpre hp) h
  · have hS := hpre.1.1
    unfold scratch InRange at h
    unfold InRange at hp
    rw [rspOf_called] at h
    revert hS h hp
    generalize rspOf m = x
    intro hS h hp
    bv_omega
  · exact h
  · have := kept_storeInt m.dmem (rspOf m - 8#64) ret.toBitVec.toInt p (slot_mapped hpre hp)
    rw [Option.isNone_iff_eq_none] at h
    rw [show (Mem.storeInt m.dmem (rspOf m - 8#64) 8 ret.toBitVec.toInt).get? p = none from h] at this
    exact absurd this (by decide)

/-! ## What the move gives -/

omit [Kraken.Labels] in
private theorem movRax_saved (m : MachineData) (v : BitVec 64) {r : Reg64} (hr : calleeSaved r = true) :
    (movRax m v).regs.get64 r = m.regs.get64 r :=
  get64_set64_ne _ _ fun h ↦ by subst h; exact absurd hr (by decide)

/-- **The state after the move meets what the pair gives**, with the runtime where it was. -/
theorem movRax_pairPost (hpre : RtPre rt (S + 8) σ m) (hdf : m.df = false) (tb : BitVec 64) :
    PairPost rt S σ tb m (movRax m tb) :=
  ⟨rspOf_movRax m tb, hdf, σ, ⟨⟨fun _ hr ↦ movRax_saved m tb hr, fun _ _ h ↦ h⟩, hpre.2.1, hpre.2.2.1,
    fun _ _ ↦ rfl, fun _ h ↦ .inl h, hpre.2.2.2.2.1, rfl, rfl⟩, rfl, rax_movRax m tb, fun _ _ h ↦ h⟩

/-- **With the return address in the 8 bytes below RSP, the state after the move is one of the contract's returns.** -/
theorem movRax_callPost (hpre : RtPre rt (S + 8) σ m) (hdf : m.df = false) (tb A : BitVec 64) (ret : Int64) :
    CallPost rt S σ tb (called m A ret) { movRax m tb with dmem := (called m A ret).dmem } := by
  have h2 := rtPre_called hpre A ret
  refine ⟨?_, hdf, σ, ⟨⟨fun r hr ↦ (movRax_saved m tb hr).trans (saved_called m A ret hr).symm, fun _ _ h ↦ h⟩, h2.2.1,
    h2.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h2.2.2.2.2.1, rfl, rfl⟩, rfl, rax_movRax m tb, fun _ _ h ↦ h⟩
  rw [rspOf_called, BitVec.sub_add_cancel]
  exact rspOf_movRax m tb

/-- **The state after the move is none of the contract's returns** where the 8 bytes below RSP did not hold the return
address before. -/
theorem movRax_not_callPost (hpre : RtPre rt (S + 8) σ m) {A : BitVec 64} {ret : Int64} {p : BitVec 64}
    (hp : InRange (rspOf m - 8#64) 8 p) (hne : m.dmem.get? p ≠ (called m A ret).dmem.get? p) :
    ¬ CallPost rt S σ tb (called m A ret) (movRax m tb) := fun h ↦ hne (h.slot hpre hp)

/-- **What a proof concludes from the contract's return holds after the move**, if it does not depend on the 8 bytes
below RSP. -/
theorem of_callPost (hpre : RtPre rt (S + 8) σ m) (hdf : m.df = false) {A : BitVec 64} {ret : Int64}
    {Q : MachineData → Prop} (hQ : ∀ m', CallPost rt S σ tb (called m A ret) m' → Q m')
    (hslot : ∀ m' d, SameOutside m'.dmem d (InRange (rspOf m - 8#64) 8) → Kept m'.dmem d → Q m' → Q { m' with dmem := d }) :
    Q (movRax m tb) := by
  have hw : SameOutside m.dmem (called m A ret).dmem (InRange (rspOf m - 8#64) 8) := sameOutside_storeInt _ _ _
  refine hslot { movRax m tb with dmem := (called m A ret).dmem } m.dmem (fun p hp ↦ (hw p hp).symm) (fun p hp ↦ ?_)
    (hQ _ (movRax_callPost hpre hdf tb A ret))
  by_cases h : InRange (rspOf m - 8#64) 8 p
  · exact slot_mapped hpre h
  · rwa [← hw p h]

end

/-! ## The machine at the pair -/

/-- A RIP-relative operand `b - .` at the next instruction's address `a` is `b`. -/
private theorem rip_label (a b : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (a.toInt + 0 + (b - a).toInt)) = b.toBitVec := by
  rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, Int64.toInt,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, Int64.toBitVec_sub, BitVec.add_comm,
    BitVec.sub_add_cancel]

private theorem int64_add_sub_cancel (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [Host] {rt : Runtime} {S k : Nat} {σ : RtState} {ld : _root_.Label} {tb : BitVec 64} {m : MachineData}

private theorem lea_step {p : List Directive}
    (hdp : (Kraken.Directive.instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction })) ::
        p).IsInfixAt Host.prog k) (m : MachineData) :
    Eventually (step1 Host.exe)
      (fun st ↦ st = ⟨{ m with regs := m.regs.set64 .rdi (Kraken.label! ld).toBitVec }, Host.addrOf (k + 1)⟩)
      ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hdp
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setReg, Reg64s.set, AddrExpr.interp, ConstExpr.interp!]
  exact congrArg (fun v ↦ (⟨{ m with regs := m.regs.set64 .rdi v }, Host.addrOf (k + 1)⟩ : MachineState)) (rip_label _ _)

private theorem call_step {l : _root_.Label} {p : List Directive}
    (hdp : (Kraken.Directive.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label l) .after_current_instruction)))) :: p).IsInfixAt Host.prog k)
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe)
      (fun st ↦ st = ⟨{ m with
          regs := m.regs.set64 .rsp (rspOf m - 8#64)
          dmem := Mem.storeInt m.dmem (rspOf m - 8#64) 8 (Host.addrOf (k + 1)).toBitVec.toInt }, Kraken.label! l⟩)
      ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hdp
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    Kraken.Effects.All, ConstExpr.interp!]
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (loadInt_isSome_of_get? m.dmem _ 8 hmap)
  have hb : Width.W64.bytesv = 8#64 := rfl
  simp only [hb]
  rw [show rspOf m = m.regs.get64 .rsp from rfl] at hy
  simp only [Width.bytes, hy, Kraken.Effects.All, int64_add_sub_cancel, Int64.ofBitVec_toBitVec]
  rfl

/-- **The pair in the model**: from a state that meets `PairPre`, the machine reaches the directive after the pair in a
state that the contract gives. -/
theorem pair_call (htls : TlsGetAddrSpec rt S tb) (hplt : PltJmp "__tls_get_addr")
    (hk : (pairCode ld).IsInfixAt Host.prog k) (hpre : PairPre rt S σ ld m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2) ∧
      CallPost rt S σ tb (called m (Kraken.label! ld).toBitVec (Host.addrOf (k + 2))) st.data) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hrt, ⟨hal, hdf⟩, hidx, hoff⟩ := hpre
  unfold pairCode at hk
  refine (lea_step hk m).bind fun st1 e1 ↦ ?_
  subst e1
  generalize (Kraken.label! ld).toBitVec = A at hidx hoff ⊢
  have hr1 : rspOf { m with regs := m.regs.set64 .rdi A } = rspOf m :=
    show (m.regs.set64 .rdi A).get64 .rsp = m.regs.get64 .rsp from get64_set64_ne _ _ (by decide)
  refine (call_step hk.cons.2 (m := { m with regs := m.regs.set64 .rdi A }) (by
    rw [hr1]
    exact fun i hi ↦ slot_mapped hrt (by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega))).bind fun st2 e2 ↦ ?_
  subst e2
  rw [hr1]
  change Eventually (step1 Host.exe) _ (⟨called m A (Host.addrOf (k + 2)), Kraken.label! "__tls_get_addr@PLT"⟩ : MachineState)
  have hk2 : Kept m.dmem (called m A (Host.addrOf (k + 2))).dmem := kept_storeInt _ _ _
  have hw2 : SameOutside m.dmem (called m A (Host.addrOf (k + 2))).dmem (InRange (rspOf m - 8#64) 8) :=
    sameOutside_storeInt _ _ _
  have hword : wordOf (called m A (Host.addrOf (k + 2))).dmem (A + 8#64) 8 = 0 := by
    refine (WordAt.of_agree hidx.2.2 fun j hj ↦ hw2 _ fun h ↦ ?_).2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact hoff (8 + j) (by omega) (slot_scratch hrt h)
  refine (Spec.apply (TlsGetAddrSpec.plt htls hplt σ) rfl
    ⟨rtPre_called hrt A _, by rw [rdi_called]; exact fun i hi ↦ hk2 _ (hidx.1 i hi), by rw [rdi_called]; exact hidx.2.1,
      .of (by
        have h : rspOf (called m A (Host.addrOf (k + 2))) = rspOf m - 8#64 :=
          show ((m.regs.set64 .rdi A).set64 .rsp (rspOf m - 8#64)).get64 .rsp = _ from get64_set64_self ..
        have := (rspOf m).isLt
        show (rspOf (called m A (Host.addrOf (k + 2)))).toNat % 16 = 8
        rw [h, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega) hdf⟩).mono fun st ⟨hpc, hrsp, ⟨σ', hpost, hlive, hrax, hhole⟩, hdf'⟩ ↦ ?_
  refine ⟨hpc.trans (retOf_called _ _ _), hrsp, hdf', σ', hpost, hlive, ?_, hhole⟩
  rw [hrax, rdi_called, hword]
  exact BitVec.add_zero _

/-! ## The move in place of the pair -/

/-- The directive after the pair is 12 bytes on, where the layout gives the two directives 7 and 5 bytes. -/
theorem pair_next (hk : (pairCode ld).IsInfixAt Host.prog k) (h7 : Host.layout.size k = 7)
    (h5 : Host.layout.size (k + 1) = 5) : Host.addrOf (k + 2) = Host.addrOf k + 12 := by
  unfold pairCode at hk
  rw [Host.addrOf_succ hk.cons.2.cons.1, Host.addrOf_succ hk.cons.1, h7, h5, Int64.add_assoc]
  rfl

/-- **The linker's move does what the pair does**: if the code after the pair reaches `Q` from each state that the pair
gives, then the model reaches `Q` through the pair, and the machine that executes the move there, in the same state,
reaches `Q` too. `tp` is the thread pointer, whose own word holds it, and the thread's block in the contract is at `tp`. -/
theorem relaxed_refines {tp : BitVec 64} (htls : TlsGetAddrSpec rt S tp) (hplt : PltJmp "__tls_get_addr")
    (hk : (pairCode ld).IsInfixAt Host.prog k) (h7 : Host.layout.size k = 7) (h5 : Host.layout.size (k + 1) = 5)
    (hpre : PairPre rt S σ ld m) (hself : WordAt m.dmem tp 8 tp.toNat) {s' : MachineState}
    (hmov : MovFs0 tp ⟨m, Host.addrOf k⟩ s') {Q : MachineState → Prop}
    (cont : ∀ m', PairPost rt S σ tp m m' → Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + 2)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ ∧ Eventually (step1 Host.exe) Q s' := by
  refine ⟨(pair_call htls hplt hk hpre).bind fun st ⟨hpc, h⟩ ↦ ?_, ?_⟩
  · obtain ⟨m', pc⟩ := st
    subst hpc
    exact cont m' (h.pairPost hpre.1)
  · obtain ⟨w, hw, rfl⟩ := hmov
    obtain rfl : w = tp.toNat := hw.2.symm.trans hself.2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simpa only [pair_next hk h7 h5] using cont _ (movRax_pairPost hpre.1 hpre.2.1.2 tp)

/-! ## No label at the call -/

/-- **No label of the program has the call's address**: no jump to a label lands between the two directives. -/
theorem label_ne_call (hk : (pairCode ld).IsInfixAt Host.prog k) {j : Nat} {l : _root_.Label}
    (hl : Host.prog[j]? = some (.label l)) : Host.addrOf j ≠ Host.addrOf (k + 1) := by
  intro he
  unfold pairCode at hk
  have h1 := hk.cons.1
  have h2 := hk.cons.2.cons.1
  have hs := Host.sizeBefore_eq_of_addrOf_eq he
  have hz : ∀ {i : Nat} {x : Instr}, Host.prog[i]? = some (.instr x) →
      Host.exe.sizeBefore i < Host.exe.sizeBefore (i + 1) := fun {i x} hd ↦ by
    have hp : 0 < Host.layout.size i := by
      unfold Kraken.Layout.size
      rw [hd]
      exact Host.layout.instrSize_pos i
    rw [Kraken.Executable.sizeBefore_succ (c := ⟨.instr x, Host.layout.size i⟩) _ (by rw [Host.exe_getElem?, hd]; rfl)]
    exact Nat.lt_add_of_pos_right hp
  rcases Nat.lt_trichotomy j (k + 1) with h | h | h
  · have := Host.exe.sizeBefore_mono (show j ≤ k by omega)
    have := hz h1
    omega
  · subst h
    rw [h2] at hl
    cases hl
  · have := Host.exe.sizeBefore_mono (show k + 1 + 1 ≤ j by omega)
    have := hz h2
    omega

end

end

end ProverAsm.Runtime.TlsPair
