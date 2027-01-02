module

public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.Ghost.Heap
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A run of Closure1 that gives the runtime nothing (x86-64)

Closure1 calls `malloc`, `calloc`, `posix_memalign`, `memset`, `memcpy` and `__tls_get_addr`, never
`free`. `Skip.Frame` is `KeccakGkr.Frame` with the hole left alone (`HoleKept`), which a claim's
postcondition asks for (`ClaimPost`). Its lemmas are those of `KeccakGkr.Frame`:

- `Frame.of_post`: a call's `RtPost`; `Frame.of_writes`, `Frame.of_heap_writes`,
  `Frame.stack_writes`: the caller's own writes, to mapped bytes.
- `Frame.trans`, `Frame.mono`, `Frame.congr`, `Frame.get_eq`, `Frame.kept_at`, `Frame.none_at`.
- `Frame.stk`: the entry's stack stays mapped.
- `RtPre.of_frame_below`: the runtime's precondition at a later state, with RSP lower.
- `malloc_callR`, `calloc_callR`, `posix_memalign_callR`, `memset_callR`, `memcpy_callR`: a call of the
  C function in any run with its contract, as a `Frame` from the call's entry; `malloc_call`, ...: in the program's own run.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym.Cfg (SpecR)

@[expose] public section

/-- **A run's effect on the runtime**: `KeccakGkr.Frame`, and the hole left alone. -/
def Frame [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (W G : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  KeptOff (fun p ↦ σ.own p ∨ G p) m.dmem m'.dmem ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ W p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem ∧
    SameThreads σ σ' ∧ HoleKept m m'

end

public section
variable [Host] {rt : Runtime} {σ σ' σ1 σ2 : RtState}
  {W W' W1 W2 G G' G1 G2 : BitVec 64 → Prop} {m m' m0 m1 m2 : MachineData}

theorem Frame.base (h : Frame rt σ σ' W G m m') : KeccakGkr.Frame rt σ σ' W G m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem Frame.hole (h : Frame rt σ σ' W G m m') : HoleKept m m' := h.2.2.2.2.2.2.2

theorem Frame.of_base (h : KeccakGkr.Frame rt σ σ' W G m m') (hh : HoleKept m m') :
    Frame rt σ σ' W G m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, hh⟩

/-- A call's `RtPost` is a `Frame`, its scratch stack the writes. -/
theorem Frame.of_post {S : Nat} (h : RtPost rt S σ σ' G m m') (hh : HoleKept m m') :
    Frame rt σ σ' (scratch m S) G m m' := .of_base (KeccakGkr.Frame.of_post h) hh

theorem Frame.none_at (h : Frame rt σ σ' W G m m') {a : BitVec 64} (hn : (m'.dmem.get? a).isNone = true) :
    (σ.own a ∨ G a) ∨ (m.dmem.get? a).isNone = true := h.base.none_at hn

theorem Frame.kept_at (h : Frame rt σ σ' W G m m') {a : BitVec 64} (hm : (m.dmem.get? a).isSome = true)
    (ho : ¬ σ.own a) (hg : ¬ G a) : (m'.dmem.get? a).isSome = true := h.base.kept_at hm ho hg

/-- A byte of a memory that is not data memory at a run's end was none at its start, or was the
runtime's. -/
theorem Frame.fresh_at (h : Frame rt σ σ' W G m m') {a : BitVec 64}
    (hn : (m'.dmem.get? a).isNone = true) (hG : ∀ p, ¬ G p := by intro p h; simp at h) :
    σ.own a ∨ (m.dmem.get? a).isNone = true :=
  (h.none_at hn).imp_left fun h ↦ h.resolve_right (hG a)

theorem Frame.congr (h : Frame rt σ σ' W G m m1) (hd : m2.dmem = m1.dmem) : Frame rt σ σ' W G m m2 := by
  unfold Frame HoleKept at *
  rw [hd]
  exact h

theorem Frame.mono (h : Frame rt σ σ' W G m m') (hW : ∀ p, W p → W' p) (hG : ∀ p, G p → G' p) :
    Frame rt σ σ' W' G' m m' := .of_base (h.base.mono hW hG) h.hole

/-- **Two runs in turn.** -/
theorem Frame.trans (h1 : Frame rt σ σ1 W1 G1 m m1) (h2 : Frame rt σ1 σ2 W2 G2 m1 m2) :
    Frame rt σ σ2 (fun p ↦ W1 p ∨ W2 p) (fun p ↦ G1 p ∨ G2 p) m m2 :=
  .of_base (h1.base.trans h2.base) (h1.hole.trans h2.hole)

/-- No run: the runtime's state as the precondition has it. -/
theorem Frame.refl {T : Nat} (h : RtPre rt T σ m) : Frame rt σ σ W G m m :=
  .of_base (KeccakGkr.Frame.refl h) (HoleKept.refl m)

/-- A mapped byte that neither the runtime owned, nor the writes, nor the gifts cover keeps its
value. -/
theorem Frame.get_eq (h : Frame rt σ σ' W G m m') {a : BitVec 64} (ho : ¬ σ.own a) (hw : ¬ W a)
    (hg : ¬ G a) (hm : (m.dmem.get? a).isSome = true) : m'.dmem.get? a = m.dmem.get? a :=
  h.base.get_eq ho hw hg hm

/-- **Writes to mapped memory the runtime does not own**, none to its GOT slots (a handed-out
block's bytes): the runtime's state is unchanged. -/
theorem Frame.of_heap_writes (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem)
    (hgs : GotSlots σ m.dmem) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p) (hWm : ∀ p, W p → (m.dmem.get? p).isSome = true)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W (fun _ ↦ False) m m' :=
  ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp, LiveApart.of_kept hla hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun _ hp ↦ .inl hp,
    GotSlots.of_sameOutside hgs hw hgot, ⟨rfl, rfl⟩, HoleKept.of_sameOutside hw fun p h ↦ hWm p h⟩

omit [Host] in
/-- A byte of the `n` from `a` is `a` plus its offset. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

omit [Host] in
theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *
  omega

omit [Host] in
/-- The return address of a stack with `S` bytes below it. -/
theorem StackOk.zero {m : MachineData} {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  obtain ⟨hS, htop, hmap⟩ := h
  refine ⟨Nat.zero_le _, htop, fun i hi ↦ ?_⟩
  have := hmap (S + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  rwa [BitVec.sub_zero]

omit [Host] in
/-- `n > 0` bytes off a call's stack are apart from its return address. -/
theorem apart_ret_of_not_scratchRet {m : MachineData} {S : Nat} (hst : StackOk m S)
    {a : BitVec 64} {n : Nat} (hN : NoWrap a n) (hn : 0 < n)
    (h : ∀ i < n, ¬ scratchRet m S (a + BitVec.ofNat 64 i)) : Apart a n (rspOf m) 8 := by
  obtain ⟨hS, htop, -⟩ := hst
  unfold Apart
  unfold NoWrap at hN
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases ha : a.toNat ≤ (rspOf m).toNat
  · refine h ((rspOf m).toNat - a.toNat) (by omega) ?_
    rw [scratchRet_iff hS htop, toNat_add_of_lt (by omega)]
    omega
  · refine h 0 hn ?_
    rw [scratchRet_iff hS htop, BitVec.add_zero]
    omega

/-- **The runtime's precondition after a run, deeper in the stack**: at a state `j` bytes below
`m0`'s RSP, with `S` of the `T - j` bytes of `m0`'s stack below it, where the gifts are off the
new call's stack. -/
theorem RtPre.of_frame_below {T S j : Nat} (h : RtPre rt T σ m0) (hf : Frame rt σ σ' W G m0 m)
    (hr : (rspOf m).toNat + j = (rspOf m0).toNat) (hS : S + j ≤ T)
    (hG : ∀ p, G p → ¬ scratchRet m S p) : RtPre rt S σ' m := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs, -⟩ := hf
  have hin : ∀ p, scratchRet m S p → scratchRet m0 T p := fun p hp ↦ by
    rw [scratchRet_iff (by omega) (by omega)] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 T p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hkeep : ∀ p, scratchRet m S p → (m.dmem.get? p).isSome = true := fun p hp ↦
    hk p (fun h ↦ h.elim (hsc p (hin p hp)) fun h ↦ hG p h hp) (hmap0 p (hin p hp))
  refine ⟨⟨by omega, by omega, fun i hi ↦ hkeep _ ?_⟩, hinv, hla,
    fun p hp ho' ↦ ?_, hgs, fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  · rw [scratchRet_iff (by omega) (by omega),
      toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega)]
    omega
  · have hp0 := hin p hp
    rcases ho p ho' with h | h | h
    · exact hsc p hp0 h
    · exact not_isNone_of_isSome (hmap0 p hp0) h
    · exact hG p h hp

/-- The bytes of the stack `RtPre` gives are data memory. -/
theorem RtPre.scratchRet_mapped {T : Nat} (h : RtPre rt T σ m) {p : BitVec 64}
    (hp : scratchRet m T p) : (m.dmem.get? p).isSome = true := by
  obtain ⟨⟨-, -, hmap⟩, -⟩ := h
  unfold scratchRet InRange at hp
  have := hmap _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [Host] in
/-- A callee's scratch stack `j` bytes below `m0`'s RSP, of `S` of `m0`'s `T` bytes, is on `m0`'s
stack. -/
theorem scratch_below {T S j : Nat} (hT : T ≤ (rspOf m0).toNat)
    (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64) (hr : (rspOf m).toNat + j = (rspOf m0).toNat)
    (hS : S + j ≤ T) {p : BitVec 64} (h : scratch m S p) : scratchRet m0 T p := by
  rw [scratch_iff (by omega)] at h
  rw [scratchRet_iff hT htop]
  omega

/-- **The caller's own writes**, in `W` inside the stack that its runtime precondition keeps apart
from the runtime's memory and its GOT slots: the runtime's state is unchanged. -/
theorem Frame.of_writes {T : Nat} (h : RtPre rt T σ m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → scratchRet m T p) :
    Frame rt σ σ W (fun _ ↦ False) m m' :=
  .of_heap_writes h.2.1 h.2.2.1 h.2.2.2.2.1 hk hw (fun p hp ↦ h.2.2.2.1 p (hW p hp))
    (fun p hp ↦ stackOk_mapped h.1 (hW p hp)) fun l hl i hi hp ↦ h.2.2.2.2.2 l hl i hi (hW _ hp)

/-- The entry's stack stays mapped along a run that gives the runtime nothing. -/
theorem Frame.stk {T : Nat} (h : Frame rt σ σ' W G m0 m) (h0 : RtPre rt T σ m0)
    (hG : ∀ p, ¬ G p := by intro p h; simp at h) :
    ∀ p, scratchRet m0 T p → (m.dmem.get? p).isSome = true := fun p hp ↦
  h.kept_at (stackOk_mapped h0.1 hp) (h0.2.2.2.1 p hp) (hG p)

/-- `Frame.stk` at a byte. -/
theorem Frame.stk' {T : Nat} (h : Frame rt σ σ' W G m0 m) (h0 : RtPre rt T σ m0) {p : BitVec 64}
    (hp : scratchRet m0 T p) (hG : ∀ p, ¬ G p := by intro p h; simp at h) :
    (m.dmem.get? p).isSome = true := h.stk h0 hG p hp

/-- **The caller's writes on its entry's stack, after a run**: after a `Frame` from `m0`, writes in
`V`, on `m0`'s stack and apart from the gifts, leave the runtime's state as it is. -/
theorem Frame.stack_writes {T : Nat} {V : BitVec 64 → Prop} (h0 : RtPre rt T σ m0)
    (hf : Frame rt σ σ1 W G m0 m) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem V)
    (hV : ∀ p, V p → scratchRet m0 T p) (hG : ∀ p, G p → ¬ V p) :
    Frame rt σ1 σ1 V (fun _ ↦ False) m m' := by
  have hown : ∀ p, V p → ¬ σ1.own p := fun p hp ho ↦ by
    rcases hf.2.2.2.2.1 p ho with h | h | h
    · exact h0.2.2.2.1 p (hV p hp) h
    · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 (hV p hp)) h
    · exact hG p h hp
  exact Frame.of_heap_writes hf.2.1 hf.2.2.1 hf.2.2.2.2.2.1 hk hw hown
    (fun p hp ↦ hf.kept_at (RtPre.scratchRet_mapped h0 (hV p hp)) (h0.2.2.2.1 p (hV p hp)) fun h ↦ hG p h hp)
    fun l hl i hi h ↦ h0.2.2.2.2.2 l hl i hi (hV _ h)


omit [Host] in
theorem KeptOff.mono {R R' : BitVec 64 → Prop} {d d' : DataMem} (h : KeptOff R d d')
    (hR : ∀ p, R p → R' p) : KeptOff R' d d' := fun p hp ↦ h p fun h ↦ hp (hR p h)

/-- What a call that releases nothing of its caller's keeps. -/
theorem saved_own {S : Nat} (h : RtPost rt S σ σ' G m m') : SavedOff σ.own m m' :=
  ⟨h.1.1, KeptOff.mono h.1.2 fun _ h ↦ h.elim id False.elim⟩

end

public section
variable {rt : Runtime} {σ : RtState}

/-- A contract at a state. -/
theorem SpecR.at [Host] {tr : MachineState → (MachineState → Prop) → Prop} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecR tr entry P Q) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) :
    Eventually tr (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  cases hpc
  exact h m hP

/-- **A call of `malloc`**: from `malloc`'s entry with the runtime's precondition, `malloc` returns,
the callee-saved registers and the direction flag kept, its effect a `Frame` from the entry; RAX
null with the live blocks unchanged, or a block of RDI's bytes handed out (`Handed`) and live. -/
theorem malloc_callR [Host] {tr : MachineState → (MachineState → Prop) → Prop} {X : MachineData → Prop} {S : Nat} 
    (hmal : SpecR tr (Kraken.label! "malloc") (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m) ∧ X m) (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false)) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "malloc") (hX : X st.data) (hpre : RtPre rt S σ st.data)
    (hpos : 0 < (reg st.data .rdi).toNat) (hdf : CallRule st.data)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      SavedOff σ.own st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (fun _ ↦ False) st.data st'.data →
      ((reg st'.data .rax = 0 ∧ σ'.live = σ.live ∧ Host.refuses) ∨ (reg st'.data .rax ≠ 0 ∧
        Handed S σ σ' (fun _ ↦ False) st.data st'.data (reg st'.data .rax)
          (reg st.data .rdi).toNat ∧
        σ'.live = (reg st'.data .rax, (reg st.data .rdi).toNat) :: σ.live)) →
      Eventually tr R st') :
    Eventually tr R st :=
  Eventually.bindR (SpecR.at hmal hpc ⟨⟨hpre, hpos, hdf⟩, hX⟩)
    fun st' ⟨h1, h2, ⟨⟨σ', hpost, ha, hh⟩, h4⟩⟩ ↦ cont st' σ' h1 h2 (saved_own hpost) h4 (Frame.of_post hpost hh)
      (ha.imp id fun ⟨a, b, _, c⟩ ↦ ⟨a, b, c⟩)

/-- `malloc_callR` in the program's own run. -/
theorem malloc_call [Host] {S : Nat} (hmal : MallocSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "malloc") (hpre : RtPre rt S σ st.data)
    (hpos : 0 < (reg st.data .rdi).toNat) (hdf : CallRule st.data)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      SavedOff σ.own st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (fun _ ↦ False) st.data st'.data →
      ((reg st'.data .rax = 0 ∧ σ'.live = σ.live ∧ Host.refuses) ∨ (reg st'.data .rax ≠ 0 ∧
        Handed S σ σ' (fun _ ↦ False) st.data st'.data (reg st'.data .rax)
          (reg st.data .rdi).toNat ∧
        σ'.live = (reg st'.data .rax, (reg st.data .rdi).toNat) :: σ.live)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  malloc_callR (X := fun _ ↦ True) (fun m h ↦ hmal σ m h.1) hpc trivial hpre hpos hdf cont

/-- **A call of `memset`** on `n` bytes at `a`, none the runtime's, off the GOT slots and the
callee's stack: `memset` returns, the callee-saved registers and the direction flag kept, the bytes
`RSI`'s low byte, its effect a `Frame` from the entry writing the scratch stack and the bytes. -/
theorem memset_callR [Host] {tr : MachineState → (MachineState → Prop) → Prop} {X : MachineData → Prop} {S : Nat} 
    (hms : SpecR tr (Kraken.label! "memset") (fun m ↦ (MemsetPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m) ∧ X m) (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "memset") (hX : X st.data) (hpre : RtPre rt S σ st.data)
    (hdf : CallRule st.data) (hM : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hN : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat) (hn : 0 < (reg st.data .rdx).toNat)
    (hap : ∀ i < (reg st.data .rdx).toNat,
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hown : ∀ i < (reg st.data .rdx).toNat, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) (reg st.data .rdx).toNat)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → st'.data.df = false →
      Frame rt σ σ (fun p ↦ scratch st.data S p ∨
        InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) (fun _ ↦ False) st.data st'.data →
      BytesAt st'.data.dmem (reg st.data .rdi)
        (List.replicate (reg st.data .rdx).toNat (UInt8.ofNat (reg st.data .rsi).toNat)) →
      Eventually tr R st') :
    Eventually tr R st := by
  have hin : ∀ {p}, InRange (reg st.data .rdi) (reg st.data .rdx).toNat p →
      ¬ scratchRet st.data S p := fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact hap i hi
  refine Eventually.bindR (SpecR.at hms hpc ⟨⟨⟨StackOk.zero hpre.1, hM, hN,
      apart_ret_of_not_scratchRet hpre.1 hN hn hap⟩, hpre.1, .of_rt hdf hpre fun q hq ↦ by obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq; exact hown i hi⟩, hX⟩)
    fun st' ⟨h1, h2, hup, hdf'⟩ ↦ ?_
  obtain ⟨⟨d, ⟨-, hb, hs, hsv⟩, hsd⟩, hk⟩ := hup
  have hso : SameOutside st.data.dmem st'.data.dmem (fun p ↦ scratch st.data S p ∨
      InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) :=
    fun p hp ↦ (hsd p fun h ↦ hp (.inl h)).trans (hs p fun h ↦ hp (.inr h))
  refine cont st' h1 h2 (fun r hr ↦ hsv.1 r hr) hdf'
    (Frame.of_heap_writes hpre.2.1 hpre.2.2.1 hpre.2.2.2.2.1 hk hso ?_
      (fun p h ↦ h.elim (fun h ↦ stackOk_mapped hpre.1 (scratchRet_of_scratch h)) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hM i hi) ?_) fun i hi ↦ ?_
  · rintro p (h | h)
    · exact hpre.2.2.2.1 p (scratchRet_of_scratch h)
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hown i hi
  · rintro l hl i hi (h | h)
    · exact hpre.2.2.2.2.2 l hl i hi (scratchRet_of_scratch h)
    · exact hgot l hl i hi h
  · rw [← hb i hi]
    refine hsd _ fun h ↦ hin ?_ (scratchRet_of_scratch h)
    exact ProverX64V3Clmul.Runtime.inRange_add (by omega) (by simpa using hi)

/-- `memset_callR` in the program's own run. -/
theorem memset_call [Host] {S : Nat} (hms : MemsetSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "memset") (hpre : RtPre rt S σ st.data)
    (hdf : CallRule st.data) (hM : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hN : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat) (hn : 0 < (reg st.data .rdx).toNat)
    (hap : ∀ i < (reg st.data .rdx).toNat,
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hown : ∀ i < (reg st.data .rdx).toNat, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) (reg st.data .rdx).toNat)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → st'.data.df = false →
      Frame rt σ σ (fun p ↦ scratch st.data S p ∨
        InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) (fun _ ↦ False) st.data st'.data →
      BytesAt st'.data.dmem (reg st.data .rdi)
        (List.replicate (reg st.data .rdx).toNat (UInt8.ofNat (reg st.data .rsi).toNat)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  memset_callR (X := fun _ ↦ True) (fun m h ↦ hms m h.1) hpc trivial hpre hdf hM hN hn hap hown hgot cont

/-- **A call of `memcpy`** of `n` bytes from `s` to `a`, apart, the destination none the runtime's
and off the GOT slots and the callee's stack: `memcpy` returns, the callee-saved registers and the
direction flag kept, the destination the source's bytes, its effect a `Frame` from the entry writing
the scratch stack and the destination. -/
theorem memcpy_callR [Host] {tr : MachineState → (MachineState → Prop) → Prop} {X : MachineData → Prop} {S : Nat} 
    (hmc : SpecR tr (Kraken.label! "memcpy") (fun m ↦ (MemcpyPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m) ∧ X m) (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "memcpy") (hX : X st.data) (hpre : RtPre rt S σ st.data)
    (hdf : CallRule st.data) (hM : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hN : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat) (hn : 0 < (reg st.data .rdx).toNat)
    (hsM : Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hsN : NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hds : Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi)
      (reg st.data .rdx).toNat)
    (hap : ∀ i < (reg st.data .rdx).toNat,
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hown : ∀ i < (reg st.data .rdx).toNat, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) (reg st.data .rdx).toNat)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → st'.data.df = false →
      Frame rt σ σ (fun p ↦ scratch st.data S p ∨
        InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) (fun _ ↦ False) st.data st'.data →
      BytesAt st'.data.dmem (reg st.data .rdi)
        (bytesOf st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat) →
      Eventually tr R st') :
    Eventually tr R st := by
  have hin : ∀ {p}, InRange (reg st.data .rdi) (reg st.data .rdx).toNat p →
      ¬ scratchRet st.data S p := fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact hap i hi
  refine Eventually.bindR (SpecR.at hmc hpc ⟨⟨⟨StackOk.zero hpre.1, hM, hsM, hN, hsN, hds,
      apart_ret_of_not_scratchRet hpre.1 hN hn hap⟩, hpre.1, .of_rt hdf hpre fun q hq ↦ by obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq; exact hown i hi⟩, hX⟩)
    fun st' ⟨h1, h2, hup, hdf'⟩ ↦ ?_
  obtain ⟨⟨d, ⟨-, hb, hs, hsv⟩, hsd⟩, hk⟩ := hup
  have hso : SameOutside st.data.dmem st'.data.dmem (fun p ↦ scratch st.data S p ∨
      InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) :=
    fun p hp ↦ (hsd p fun h ↦ hp (.inl h)).trans (hs p fun h ↦ hp (.inr h))
  refine cont st' h1 h2 (fun r hr ↦ hsv.1 r hr) hdf'
    (Frame.of_heap_writes hpre.2.1 hpre.2.2.1 hpre.2.2.2.2.1 hk hso ?_
      (fun p h ↦ h.elim (fun h ↦ stackOk_mapped hpre.1 (scratchRet_of_scratch h)) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hM i hi) ?_) fun i hi ↦ ?_
  · rintro p (h | h)
    · exact hpre.2.2.2.1 p (scratchRet_of_scratch h)
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hown i hi
  · rintro l hl i hi (h | h)
    · exact hpre.2.2.2.2.2 l hl i hi (scratchRet_of_scratch h)
    · exact hgot l hl i hi h
  · rw [← hb i hi]
    refine hsd _ fun h ↦ hin ?_ (scratchRet_of_scratch h)
    exact ProverX64V3Clmul.Runtime.inRange_add (by omega)
      (by simpa only [bytesOf, List.length_map, List.length_range] using hi)

/-- `memcpy_callR` in the program's own run. -/
theorem memcpy_call [Host] {S : Nat} (hmc : MemcpySpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "memcpy") (hpre : RtPre rt S σ st.data)
    (hdf : CallRule st.data) (hM : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hN : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat) (hn : 0 < (reg st.data .rdx).toNat)
    (hsM : Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hsN : NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hds : Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi)
      (reg st.data .rdx).toNat)
    (hap : ∀ i < (reg st.data .rdx).toNat,
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hown : ∀ i < (reg st.data .rdx).toNat, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) (reg st.data .rdx).toNat)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → st'.data.df = false →
      Frame rt σ σ (fun p ↦ scratch st.data S p ∨
        InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) (fun _ ↦ False) st.data st'.data →
      BytesAt st'.data.dmem (reg st.data .rdi)
        (bytesOf st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  memcpy_callR (X := fun _ ↦ True) (fun m h ↦ hmc m h.1) hpc trivial hpre hdf hM hN hn hsM hsN hds hap hown hgot cont

/-- `posix_memalign`'s contract as one post for both returns (`PosixMemalignBack`). -/
theorem memalign_back [Host] {S : Nat} (hpm : PosixMemalignSpec rt S) {X : MachineData → Prop} : SpecR (step1 Host.exe) (Kraken.label! "posix_memalign")
    (fun m ↦ (PosixMemalignPre rt S σ m ∧ CallRule m) ∧ X m) (fun m m' ↦ PosixMemalignBack rt S σ m m' ∧ m'.df = false) :=
  fun m h ↦ (hpm σ m h.1).mono fun st h ↦ ⟨h.1, h.2.1, by
    obtain ⟨⟨σ', h', hh⟩, hdf⟩ := h.2.2
    refine ⟨⟨σ', ?_⟩, hdf⟩
    rcases h' with ⟨h0, q, hr, hn, hw, hd, ha, hl⟩ | ⟨h0, hr, hl⟩
    · exact ⟨hr, hn, .inl ⟨h0, q, hw, hd, (hr.2.2.1.2.2 (q, _) (hl ▸ List.mem_cons_self)).2.2.1, ha, hl⟩, hh⟩
    · exact ⟨⟨hr.1, hr.2.1, hr.2.2.1, fun q hq ↦ hr.2.2.2.1 q fun h ↦ hq (h.imp_right (.imp_right (.imp_left False.elim))),
        fun q hq ↦ (hr.2.2.2.2.1 q hq).imp_right (.imp_right False.elim), hr.2.2.2.2.2⟩,
        fun q hq ↦ (hr.2.2.2.2.1 q hq).imp_right fun h ↦ h.resolve_right id, .inr ⟨h0, hl⟩, hh⟩⟩

/-- **A call of `posix_memalign`** with the out word at RDI off the runtime's memory, the callee's
stack and the GOT slots, an alignment `2 ^ k`, `k ≥ 3`: it returns, the callee-saved registers and
the direction flag kept, its effect a `Frame` from the entry that writes the out word and gives the
runtime nothing (`NoGift`); EAX `0`, the
out word a block of RDX's bytes handed out, aligned and live, or EAX not `0` and the live blocks
unchanged. -/
theorem posix_memalign_callR [Host] {tr : MachineState → (MachineState → Prop) → Prop} {X : MachineData → Prop} {S : Nat} 
    (hpm : SpecR tr (Kraken.label! "posix_memalign") (fun m ↦ (PosixMemalignPre rt S σ m ∧ CallRule m) ∧ X m) (fun m m' ↦ PosixMemalignBack rt S σ m m' ∧ m'.df = false)) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "posix_memalign") (hX : X st.data)
    (hpre : RtPre rt S σ st.data) (hdf : CallRule st.data)
    (hal : ∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k)
    (hM : Mapped st.data.dmem (reg st.data .rdi) 8) (hN : NoWrap (reg st.data .rdi) 8)
    (hout : ∀ i < 8, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i) ∧
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) 8) (hpos : 0 < (reg st.data .rdx).toNat)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      SavedOff σ.own st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (fun p ↦ scratch st.data S p ∨ InRange (reg st.data .rdi) 8 p) (fun _ ↦ False)
        st.data st'.data →
      ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64,
          WordAt st'.data.dmem (reg st.data .rdi) 8 q.toNat ∧
          Handed S σ σ' (fun _ ↦ False) st.data st'.data q (reg st.data .rdx).toNat ∧
          q.toNat % (reg st.data .rsi).toNat = 0 ∧
          σ'.live = (q, (reg st.data .rdx).toNat) :: σ.live) ∨
        ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ σ'.live = σ.live ∧ Host.refuses) →
      Eventually tr R st') :
    Eventually tr R st :=
  Eventually.bindR (SpecR.at hpm hpc ⟨⟨⟨hpre, hal, hM, hN, hout, hgot, hpos⟩, hdf⟩, hX⟩)
    fun st' ⟨h1, h2, ⟨σ', hpost, hng, ha, hh0⟩, h4⟩ ↦ by
      have hf := Frame.of_post hpost hh0
      refine cont st' σ' h1 h2 (saved_own hpost) h4 ⟨KeptOff.mono (saved_own hpost).2 fun _ h ↦ .inl h, hf.2.1, hf.2.2.1, fun p hp ↦
        hf.2.2.2.1 p fun h ↦ hp (by
          rcases h with h | h | h | h
          · exact .inl h
          · exact .inr (.inl (.inl h))
          · exact .inr (.inl (.inr h))
          · exact .inr (.inr (.inr h))), fun p hp ↦ (hng p hp).imp_right .inl, hf.2.2.2.2.2⟩ ?_
      exact ha.imp (fun ⟨he, q, hw, hh, _, hq, hl⟩ ↦ ⟨he, q, hw, hh, hq, hl⟩) id

/-- `posix_memalign_callR` in the program's own run. -/
theorem posix_memalign_call [Host] {S : Nat} (hpm : PosixMemalignSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "posix_memalign")
    (hpre : RtPre rt S σ st.data) (hdf : CallRule st.data)
    (hal : ∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k)
    (hM : Mapped st.data.dmem (reg st.data .rdi) 8) (hN : NoWrap (reg st.data .rdi) 8)
    (hout : ∀ i < 8, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i) ∧
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) 8) (hpos : 0 < (reg st.data .rdx).toNat)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      SavedOff σ.own st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (fun p ↦ scratch st.data S p ∨ InRange (reg st.data .rdi) 8 p) (fun _ ↦ False)
        st.data st'.data →
      ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64,
          WordAt st'.data.dmem (reg st.data .rdi) 8 q.toNat ∧
          Handed S σ σ' (fun _ ↦ False) st.data st'.data q (reg st.data .rdx).toNat ∧
          q.toNat % (reg st.data .rsi).toNat = 0 ∧
          σ'.live = (q, (reg st.data .rdx).toNat) :: σ.live) ∨
        ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ σ'.live = σ.live ∧ Host.refuses) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  posix_memalign_callR (X := fun _ ↦ True) (memalign_back hpm) hpc trivial hpre hdf hal hM hN hout hgot hpos cont

/-- **A call of `calloc`**: from `calloc`'s entry with the runtime's precondition, `calloc`
returns, the callee-saved registers and the direction flag kept, its effect a `Frame` from the
entry; RAX null with the live blocks unchanged, or a block of `RDI · RSI` zero bytes handed out and
live. -/
theorem calloc_callR [Host] {tr : MachineState → (MachineState → Prop) → Prop} {X : MachineData → Prop} {S : Nat} 
    (hca : SpecR tr (Kraken.label! "calloc") (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m) ∧ X m) (fun m m' ↦ CallocPost rt S σ m m' Host.refuses ∧ m'.df = false)) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "calloc") (hX : X st.data) (hpre : RtPre rt S σ st.data)
    (hpos : 0 < (reg st.data .rdi).toNat * (reg st.data .rsi).toNat) (hdf : CallRule st.data)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      SavedOff σ.own st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (fun _ ↦ False) st.data st'.data →
      ((reg st'.data .rax = 0 ∧ σ'.live = σ.live ∧ Host.refuses) ∨ (reg st'.data .rax ≠ 0 ∧
        Handed S σ σ' (fun _ ↦ False) st.data st'.data (reg st'.data .rax)
          ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ∧
        BytesAt st'.data.dmem (reg st'.data .rax)
          (List.replicate ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) 0) ∧
        σ'.live = (reg st'.data .rax, (reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ::
          σ.live)) →
      Eventually tr R st') :
    Eventually tr R st :=
  Eventually.bindR (SpecR.at hca hpc ⟨⟨hpre, hpos, hdf⟩, hX⟩)
    fun st' ⟨h1, h2, ⟨σ', ⟨hpost, ha, hh⟩, hz⟩, h4⟩ ↦ cont st' σ' h1 h2 (saved_own hpost) h4
      (Frame.of_post hpost hh) (ha.imp id fun ⟨a, b, _, c⟩ ↦ ⟨a, b, (hz a).2, c⟩)
/-- `calloc_callR` in the program's own run. -/
theorem calloc_call [Host] {S : Nat} (hca : CallocSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "calloc") (hpre : RtPre rt S σ st.data)
    (hpos : 0 < (reg st.data .rdi).toNat * (reg st.data .rsi).toNat) (hdf : CallRule st.data)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      SavedOff σ.own st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (fun _ ↦ False) st.data st'.data →
      ((reg st'.data .rax = 0 ∧ σ'.live = σ.live ∧ Host.refuses) ∨ (reg st'.data .rax ≠ 0 ∧
        Handed S σ σ' (fun _ ↦ False) st.data st'.data (reg st'.data .rax)
          ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ∧
        BytesAt st'.data.dmem (reg st'.data .rax)
          (List.replicate ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) 0) ∧
        σ'.live = (reg st'.data .rax, (reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ::
          σ.live)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  calloc_callR (X := fun _ ↦ True) (fun m h ↦ hca σ m h.1) hpc trivial hpre hpos hdf cont

end

end ProverX64V3Clmul.KeccakGkr.Skip
