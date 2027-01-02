module

public import ProverAsm.Runtime.LibcWitness.Threads.Cold
public import ProverAsm.Runtime.LibcWitness.Pinned.Kernel
public import ProverAsm.Runtime.X64.HoleOff
public import ProverAsm.Runtime.X64.EnvLookup.Env
import Elf.X64.Frame
import ProverAsm.Runtime.LibcWitness.Pinned.Drain
import ProverAsm.Runtime.RunKept
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# A library that owns bytes that no process maps (x86-64)

`Runtime.unmapped rt U` is the runtime `rt` that also owns the bytes `U`, none of which is data memory in any of its states. With the hole for `U` its states leave the hole alone (`holeOff_unmapped`), and each byte of `U`
is a fixed byte that is not mapped (`fixes_unmapped`), as `NoProcessBytes` asks of the hole and of the lowest page.

**The contracts of the C library hold for it if they hold for `rt`** (`CContracts.unmapped`), for every `U` and on every host. The reason is the machine: an instruction stores only to data memory, so no run maps a byte
(`eventually_none`). `cold_contracts_unmapped`: on each host of `cold_contracts_at`, all of `RuntimeContracts` hold for the witness's runtime with `U`, at the same stacks. `getenv`'s contract and those of the calls
for random bytes: `GetenvDbgProfSpec.unmapped`, `HrkCallsWith.unmapped`.

`rtAt_unmapped`, `rtPre_unmapped`: a state of `rt` in a memory without `U` is one of this runtime, `RtState.addOwn`.

**This is for a witness only.** The library is a model and not glibc. That a host's GOT slots are off `U` is a premise, by `GotSlots` of a state: a host with a slot in the lowest page has no state for a `U` with that page.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The state `σ` that also owns the bytes `U`. -/
def RtState.addOwn (σ : RtState) (U : BitVec 64 → Prop) : RtState := { σ with own := fun q ↦ σ.own q ∨ U q }

/-- None of the bytes `U` is data memory in `d`. -/
def NoneOf (U : BitVec 64 → Prop) (d : DataMem) : Prop := ∀ q, U q → d.get? q = none

set_option linter.dupNamespace false in
/-- **The runtime `rt` that also owns the bytes `U`**, none of which is mapped. -/
def Runtime.unmapped (rt : Runtime) (U : BitVec 64 → Prop) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := ∃ r : RtState, σ = r.addOwn U ∧ rt.Inv r d ∧ NoneOf U d
  inv_frame := by
    rintro _ d d' ⟨r, rfl, h, hU⟩ hd
    exact ⟨r, rfl, rt.inv_frame r d d' h fun p hp ↦ hd p (.inl hp), fun q hq ↦ (hd q (.inr hq)).trans (hU q hq)⟩
  inv_rec := by
    rintro _ d ⟨r, rfl, h, -⟩ i hi ht
    obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec r d h i hi ht
    exact ⟨fun q hq ↦ .inl (h1 q hq), v, h2, h3, fun hv ↦ ⟨fun q hq ↦ .inl ((h4 hv).1 q hq), (h4 hv).2⟩⟩
  inv_tls := by
    rintro _ _ d ⟨r, rfl, h, -⟩ ⟨r', rfl, h', -⟩
    exact rt.inv_tls r r' d h h'

end

public section

variable {rt : Runtime} {U : BitVec 64 → Prop}

/-- Each byte of `U` is a fixed byte that is not mapped. -/
theorem fixes_unmapped {q : BitVec 64} (h : U q) : (rt.unmapped U).Fixes q none := by
  rintro _ d ⟨r, rfl, -, hU⟩
  exact ⟨.inr h, hU q h⟩

/-- With the hole in `U`, no state has data in the hole. -/
theorem holeOff_unmapped (h : ∀ q, InHole q → U q) : HoleOff (rt.unmapped U) := by
  rintro _ d ⟨r, -, -, hU⟩ q hq
  rw [hU q (h q hq)]
  rfl

/-- The runtime with `U` fixes the bytes that it owns too. -/
theorem ownFixed_unmapped (h : OwnFixed rt) : OwnFixed (rt.unmapped U) := by
  rintro _ _ d ⟨r, rfl, h1, -⟩ ⟨r', rfl, h', -⟩ q ho
  exact ho.imp_left (h r r' d h1 h' q)

/-- A block can go out of the list of the live ones. -/
theorem erase_unmapped (h : ∀ (σ : RtState) d b, rt.Inv σ d → rt.Inv { σ with live := σ.live.erase b } d) (σ : RtState) (d : DataMem) (b : BitVec 64 × Nat) (hi : (rt.unmapped U).Inv σ d) : (rt.unmapped U).Inv { σ with live := σ.live.erase b } d := by
  obtain ⟨r, rfl, h1, hU⟩ := hi
  exact ⟨_, rfl, h r d b h1, hU⟩

/-- `errno` stays in the runtime's memory. -/
theorem errno_unmapped {e : BitVec 64} (h : ∀ σ d, rt.Inv σ d → Hrk.ErrnoOwned σ d e) (σ : RtState) (d : DataMem) (hi : (rt.unmapped U).Inv σ d) : Hrk.ErrnoOwned σ d e := by
  obtain ⟨r, rfl, h1, -⟩ := hi
  exact ⟨(h r d h1).1, (h r d h1).2.1, fun i hi ↦ .inl ((h r d h1).2.2 i hi)⟩

theorem NoneOf.absurd {d : DataMem} (h : NoneOf U d) {q : BitVec 64} (hs : (d.get? q).isSome) : ¬ U q := fun hq ↦ by
  rw [h q hq] at hs
  cases hs

/-! ## The machine maps nothing -/

section
variable [Host] {P : MachineState → Prop} {s : MachineState}

/-- An instruction maps no byte. -/
theorem step1_none (h : _root_.step1 Host.exe s P) : _root_.step1 Host.exe s fun s' ↦ ∀ q, s.data.dmem.get? q = none → s'.data.dmem.get? q = none :=
  step1_frame_dmem (m := s.data) (pc := s.pc) (d₂ := s.data.dmem) (NativeRustc.MemFrame.init (NativeRustc.MemSub.refl _)) h fun _ _ _ hf _ q hq ↦ (hf.out q hq).trans hq

/-- **A run maps no byte**, on a host with no library beside the program: a library's answer may map bytes. -/
theorem eventually_none (hL : ∀ a, ¬ Host.library.entry a) (h : Eventually (step1 Host.exe) P s) : Eventually (step1 Host.exe) (fun s' ↦ P s' ∧ ∀ q, s.data.dmem.get? q = none → s'.data.dmem.get? q = none) s := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ h ↦ h⟩
  | step s mid h _ ih =>
    exact .step _ _ (fun hb ↦ have h1 := ((h hb).resolve_left fun h ↦ hL _ h.1).2; .inr ⟨hL _, step1_and h1 (step1_none h1)⟩) fun s1 ⟨hm, hk⟩ ↦ (ih s1 hm).mono fun s2 ⟨hp, hk'⟩ ↦ ⟨hp, fun q hq ↦ hk' q (hk q hq)⟩

/-- The same of a contract. -/
theorem spec_none (hL : ∀ a, ¬ Host.library.entry a) {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec e P Q) {m : MachineData} (hm : P m) (hU : NoneOf U m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∧ NoneOf U st.data.dmem) ⟨m, e⟩ :=
  (eventually_none hL (h m hm)).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun q hq ↦ h2 q (hU q hq)⟩

end

/-! ## A call -/

section
variable [Kraken.Labels] {σ σ' : RtState} {d : DataMem} {m m' : MachineData} {S n : Nat} {G Rel : BitVec 64 → Prop} {p : BitVec 64} {al : BitVec 64 → Prop} {why : Prop}

omit [Kraken.Labels] in
theorem LiveApart.addOwn (h : LiveApart σ d) (hU : NoneOf U d) : LiveApart (σ.addOwn U) d :=
  ⟨fun b hb i hi ho ↦ ho.elim (h.1 b hb i hi) (hU.absurd ((h.2.2 b hb).1 i hi)), h.2⟩

theorem GotSlots.addOwn (h : GotSlots σ d) (hU : NoneOf U d) : GotSlots (σ.addOwn U) d :=
  ⟨fun l hl ↦ ⟨(h.1 l hl).1, (h.1 l hl).2.1, fun i hi ho ↦ ho.elim ((h.1 l hl).2.2 i hi) (hU.absurd ((h.1 l hl).1.1 i hi))⟩, h.2⟩

/-- **A state of `rt` in a memory without `U`.** -/
theorem rtAt_unmapped (h : RtAt rt σ d) (hU : NoneOf U d) : RtAt (rt.unmapped U) (σ.addOwn U) d := ⟨⟨σ, rfl, h.1, hU⟩, h.2.1.addOwn hU, h.2.2.addOwn hU⟩

/-- **A call's precondition**, in a memory without `U`. -/
theorem rtPre_unmapped (h : RtPre rt S σ m) (hU : NoneOf U m.dmem) : RtPre (rt.unmapped U) S (σ.addOwn U) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, ⟨σ, rfl, h2, hU⟩, h3.addOwn hU, fun q hq ho ↦ ho.elim (h4 q hq) (hU.absurd ?_), h5.addOwn hU, h6⟩
  have h := h1.2.2 (q - (rspOf m - BitVec.ofNat 64 S)).toNat hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h

/-- **Each state of this runtime at a call is one of `rt`.** -/
theorem rtPre_of_unmapped (h : RtPre (rt.unmapped U) S σ m) : ∃ r : RtState, σ = r.addOwn U ∧ RtPre rt S r m ∧ NoneOf U m.dmem := by
  obtain ⟨h1, ⟨r, rfl, h2, hU⟩, h3, h4, h5, h6⟩ := h
  exact ⟨r, rfl, ⟨h1, h2, ⟨fun b hb i hi ho ↦ h3.1 b hb i hi (.inl ho), h3.2⟩, fun q hq ho ↦ h4 q hq (.inl ho),
    ⟨fun l hl ↦ ⟨(h5.1 l hl).1, (h5.1 l hl).2.1, fun i hi ho ↦ (h5.1 l hl).2.2 i hi (.inl ho)⟩, h5.2⟩, h6⟩, hU⟩

theorem RtPostRel.addOwn (h : RtPostRel rt S σ σ' G Rel m m') (hU : NoneOf U m'.dmem) : RtPostRel (rt.unmapped U) S (σ.addOwn U) (σ'.addOwn U) G Rel m m' := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨⟨h1, fun q hq ↦ h2 q fun hx ↦ hq (hx.imp_left .inl)⟩, ⟨σ', rfl, h3, hU⟩, h4.addOwn hU, fun q hq ↦ h5 q fun hx ↦ hq (hx.imp_left .inl),
    fun q hx ↦ hx.elim (fun hx ↦ (h6 q hx).imp_left .inl) fun hx ↦ .inl (.inr hx), h7.addOwn hU, h8⟩

theorem RtPost.addOwn (h : RtPost rt S σ σ' G m m') (hU : NoneOf U m'.dmem) : RtPost (rt.unmapped U) S (σ.addOwn U) (σ'.addOwn U) G m m' := RtPostRel.addOwn h hU

omit [Kraken.Labels] in
theorem NoGift.addOwn (h : NoGift σ σ' m) : NoGift (σ.addOwn U) (σ'.addOwn U) m := fun q hq ↦ hq.elim (fun hq ↦ (h q hq).imp_left .inl) fun hq ↦ .inl (.inr hq)

omit [Kraken.Labels] in
theorem Handed.addOwn (h : Handed S σ σ' G m m' p n) (hU : NoneOf U m'.dmem) : Handed S (σ.addOwn U) (σ'.addOwn U) G m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_left .inl, fun ho ↦ ho.elim (h.2.2 i hi).2.1 (hU.absurd (h.1 i hi)), (h.2.2 i hi).2.2⟩⟩

theorem Allocated.addOwn (h : Allocated rt S σ σ' m m' p n al why) (hU : NoneOf U m'.dmem) : Allocated (rt.unmapped U) S (σ.addOwn U) (σ'.addOwn U) m m' p n al why :=
  ⟨h.1.addOwn hU, h.2.1.imp id fun ⟨a, b, c⟩ ↦ ⟨a, b.addOwn hU, c⟩, h.2.2⟩

end

/-! ## The contracts -/

section
variable [Host] {S : Nat} {tb : BitVec 64}

theorem MallocSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : MallocSpec rt S) : MallocSpec (rt.unmapped U) S := fun σ m ⟨hp, h1⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r) ⟨hr, h1⟩ hU).mono fun _ ⟨⟨a, b, ⟨σ', hA⟩, c⟩, k⟩ ↦ ⟨a, b, ⟨_, hA.addOwn k⟩, c⟩

theorem CallocSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : CallocSpec rt S) : CallocSpec (rt.unmapped U) S := fun σ m ⟨hp, h1⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r) ⟨hr, h1⟩ hU).mono fun _ ⟨⟨a, b, ⟨σ', hA, hz⟩, c⟩, k⟩ ↦ ⟨a, b, ⟨_, hA.addOwn k, hz⟩, c⟩

theorem ReallocSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : ReallocSpec rt S) : ReallocSpec (rt.unmapped U) S := fun σ n0 m ⟨hp, h1⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r n0) ⟨hr, h1⟩ hU).mono fun _ ⟨⟨a, b, ⟨σ', hA, hh⟩, c⟩, k⟩ ↦
    ⟨a, b, ⟨σ'.addOwn U, hA.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.addOwn k, a3⟩) fun ⟨a1, a2, a3, a4⟩ ↦ ⟨a1, a2.addOwn k, a3.addOwn k, a4⟩, hh⟩, c⟩

theorem PosixMemalignSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : PosixMemalignSpec rt S) : PosixMemalignSpec (rt.unmapped U) S := fun σ m ⟨⟨hp, h1, h2, h3, h4, h5⟩, h6⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r) ⟨⟨hr, h1, h2, h3, fun i hi ↦ ⟨fun ho ↦ (h4 i hi).1 (.inl ho), (h4 i hi).2⟩, h5⟩, h6⟩ hU).mono fun _ ⟨⟨a, b, ⟨σ', hA, hh⟩, c⟩, k⟩ ↦
    ⟨a, b, ⟨σ'.addOwn U, hA.imp (fun ⟨a1, q, a2, a3, a4, a5, a6⟩ ↦ ⟨a1, q, a2.addOwn k, a3.addOwn, a4, a5.addOwn k, a6⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.addOwn k, a3⟩, hh⟩, c⟩

theorem FreeSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : FreeSpec rt S) : FreeSpec (rt.unmapped U) S := fun σ n m ⟨⟨hp, h1⟩, h2⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r n) ⟨⟨hr, h1⟩, h2⟩ hU).mono fun _ ⟨⟨a, b, ⟨σ', hA, hh⟩, c⟩, k⟩ ↦
    ⟨a, b, ⟨σ'.addOwn U, hA.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.addOwn k, a3⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2.addOwn k, a3⟩, hh⟩, c⟩

theorem TlsGetAddrSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : TlsGetAddrSpec rt S tb) : TlsGetAddrSpec (rt.unmapped U) S tb := fun σ m ⟨hp, h1⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r) ⟨hr, h1⟩ hU).mono fun _ ⟨⟨a, b, ⟨σ', hA, hh⟩, c⟩, k⟩ ↦ ⟨a, b, ⟨σ'.addOwn U, hA.addOwn k, hh⟩, c⟩

theorem CxaThreadAtexitSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : CxaThreadAtexitSpec rt S) : CxaThreadAtexitSpec (rt.unmapped U) S := fun σ m hp h1 h2 ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (eventually_none hL (h r m hr h1 h2)).mono fun _ ⟨h3, k⟩ ↦ h3.imp_left fun ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ'.addOwn U, hA.addOwn fun q hq ↦ k q (hU q hq), hh⟩, c⟩

/-- The library's `__cxa_thread_atexit_impl` that always returns. -/
theorem CxaReturnsSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : CxaReturnsSpec rt S) : CxaReturnsSpec (rt.unmapped U) S := fun σ m ⟨hp, h1, h2⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r) ⟨hr, h1, h2⟩ hU).mono fun _ ⟨⟨a, b, ⟨⟨σ', hA, hl, hh⟩, h0⟩, c⟩, k⟩ ↦
    ⟨a, b, ⟨⟨σ'.addOwn U, hA.addOwn k, hl, hh⟩, h0⟩, c⟩

/-- `getenv`'s contract at `DBG_PROF`. -/
theorem GetenvDbgProfSpec.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : GetenvDbgProfSpec rt S) : GetenvDbgProfSpec (rt.unmapped U) S := fun σ m ⟨hp, h1, h2, h3, h4, h5⟩ ↦ by
  obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  exact (spec_none hL (h r) ⟨hr, h1, h2, h3, h4, fun i hi ↦ ⟨fun ho ↦ (h5 i hi).1 (.inl ho), (h5 i hi).2⟩⟩ hU).mono fun _ ⟨⟨a, b, ⟨σ', hA, hh⟩, c⟩, k⟩ ↦
    ⟨a, b, ⟨σ'.addOwn U, hA.addOwn k, hh⟩, c⟩

end

end

namespace LibcWitness

open ProverAsm.Runtime.Hrk

public section

variable {rt : Runtime} {U : BitVec 64 → Prop} [Host] {S : Nat} {tb : BitVec 64}

/-- **The 14 contracts of the C library.** -/
theorem CContracts.unmapped (hL : ∀ a, ¬ Host.library.entry a) (h : CContracts rt S tb) : CContracts (rt.unmapped U) S tb := by
  have hi : ∀ σ d, (rt.unmapped U).Inv σ d → ∃ r d1, rt.Inv r d1 ∧ ∀ q, r.own q → σ.own q ∧ d.get? q = d1.get? q := by
    rintro _ d ⟨r, rfl, h, -⟩
    exact ⟨r, d, h, fun _ hq ↦ ⟨.inl hq, rfl⟩⟩
  exact ⟨h.memcpy.of_inv hi, h.memmove.of_inv hi, h.memset.of_inv hi, h.bcmp, h.malloc.unmapped hL, h.calloc.unmapped hL, h.realloc.unmapped hL, h.memalign.unmapped hL, h.free.unmapped hL, h.futexWake, h.tls.unmapped hL, h.plt,
    h.log10.of_inv (by rintro _ d ⟨r, rfl, h, -⟩; exact ⟨r, h, fun _ hq ↦ .inl hq⟩), h.cxa.unmapped hL, h.cxaReturns.unmapped hL⟩

theorem callSpec_none (hL : ∀ a, ¬ Host.library.entry a) {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : CallSpec Comes l P Q) {m : MachineData} (hm : P m) (hU : NoneOf U m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∧ NoneOf U st.data.dmem) ⟨m, Kraken.label! l⟩   := spec_none hL (P := P) (Q := Q) h hm hU

/-- **The calls for random bytes.** -/
theorem HrkCallsWith.unmapped (hL : ∀ a, ¬ Host.library.entry a) {e : BitVec 64} {V : Seen} (h : HrkCalls rt S e V) : HrkCalls (rt.unmapped U) S e V := by
  have io : ∀ {r : RtState} {G : BitVec 64 → Prop} {ag : MachineData → Prop} {m m' : MachineData}, NoneOf U m'.dmem → IoPostWith rt (fun _ _ _ _ ↦ True) S r G ag m m' →
      IoPostWith (rt.unmapped U) (fun _ _ _ _ ↦ True) S (r.addOwn U) G ag m m' := fun k ⟨⟨σ', h1, h2, h3, h4, _⟩, h5⟩ ↦ ⟨⟨σ'.addOwn U, h1.addOwn k, h2.addOwn, h3, h4, fun _ ↦ trivial⟩, h5⟩
  have by_ : ∀ {r : RtState} {m : MachineData} {a : BitVec 64} {n : Nat}, CallerBytes (r.addOwn U) S m a n → CallerBytes r S m a n := fun h ↦ ⟨h.1, h.2.1, fun i hi ↦ ⟨fun ho ↦ (h.2.2 i hi).1 (.inl ho), (h.2.2 i hi).2⟩⟩
  refine ⟨fun σ m ⟨hp, h1⟩ ↦ ?_, fun σ m ⟨h0, ⟨hp, h1⟩, h2, h3, h4⟩ ↦ ?_, fun σ m ⟨⟨hp, h1⟩, h2, h3, h4, h5⟩ ↦ ?_, fun σ m ⟨⟨hp, h1⟩, h2, h3⟩ ↦ ?_, fun σ m ⟨⟨hp, h1⟩, h2, h3⟩ ↦ ?_⟩ <;>
    obtain ⟨r, rfl, hr, hU⟩ := rtPre_of_unmapped hp
  · exact (h.errno r m ⟨hr, h1⟩).mono fun _ ⟨a, b, c, e, ⟨f1, f2, f3⟩, g⟩ ↦ ⟨a, b, c, e, ⟨f1, f2, fun i hi ↦ .inl (f3 i hi)⟩, g⟩
  · exact (callSpec_none hL (h.getrandom r) ⟨h0, ⟨hr, h1⟩, h2, h3, by_ h4⟩ hU).mono fun _ ⟨⟨a, b, c, e⟩, k⟩ ↦ ⟨a, b, io k c, e⟩
  · exact (callSpec_none hL (h.syscall r) ⟨⟨hr, h1⟩, h2, h3, h4, by_ h5⟩ hU).mono fun _ ⟨⟨a, b, c, e⟩, k⟩ ↦ ⟨a, b, io k c, e⟩
  · exact (callSpec_none hL (h.read r) ⟨⟨hr, h1⟩, h2, by_ h3⟩ hU).mono fun _ ⟨⟨a, b, c, e⟩, k⟩ ↦ ⟨a, b, io k c, e⟩
  · exact (callSpec_none hL (h.open64 r) ⟨⟨hr, h1⟩, by_ h2, h3⟩ hU).mono fun _ ⟨⟨a, b, c, e⟩, k⟩ ↦ ⟨a, b, io k c, e⟩

/-- **The pinned `drain` meets its contract on a host of one thread.** -/
theorem drain_unmapped (hL : ∀ a, ¬ Host.library.entry a) (hR : Host.refuses) {k kc ks ko kd B off : Nat} {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks) (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (htn : NoWrap (addrOf topologyLabel) topoBytes) :
    DrainSpec ((wrt B).unmapped U) S (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hpre hce hrt _ _ hoff P _ hen hex hqo hq _ hsafe
  have htb : tbs 0 = BitVec.ofNat 64 tlsBase := by
    generalize addrOf workerIdDtpoffLabel = x at hce
    generalize BitVec.ofNat 64 tlsBase = y at hce ⊢
    bv_omega
  have C : CContracts ((wrt B).unmapped U) B (BitVec.ofNat 64 tlsBase) := (cContracts (B := B) (S := B) hp hno hc hs hR).unmapped hL
  have L : LoneLib ((wrt B).unmapped U) (BitVec.ofNat 64 tlsBase) := ⟨(loneLib_pinned (B := B) hp hno hc hs ho hR).mem.of_inv (by rintro _ d ⟨r, rfl, h, -⟩; exact ⟨r, d, h, fun _ hq ↦ ⟨.inl hq, rfl⟩⟩), C.plt, C.tls, C.cxa, C.memalign, C.malloc, C.calloc, C.free, C.realloc⟩
  refine (DrainWalk.drain_alone hd ho L C.futexWake ?_ htn htb hpre hce hrt hoff P hen hex hqo hq (hsafe Host.refuses)).mono ?_
  · exact ownFixed_unmapped (DrainWalk.ownFixed_witness B)
  rintro st (h | ⟨h1, h2, h3, γ, h4, h5⟩)
  · exact .inl ⟨_, id, h⟩
  · exact .inr ⟨h1, h2, ⟨0, by decide, h3⟩, _, h5 _ _ (Late.refl h4)⟩

end

namespace Threads

open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Runtime.LibcWitness.TopoStop (codeI codeC codeP codeO)

public section

variable [Host] {k : Nat} {U : BitVec 64 → Prop}

/-- **All of the runtime's contracts for the witness's runtime that owns `U`**, with the premises and the stacks of `cold_contracts_at`. What that theorem does not show this one does not either: with two threads the setup of the
pool never returns on this host, and `drain` is run by one thread. -/
theorem cold_contracts_unmapped (hL : ∀ a, ¬ Host.library.entry a) (hR : Host.refuses) (U : BitVec 64 → Prop) (hp : ColdPlaced k) (hcur : ∀ B, (wrt B).current = addrOf currentDtpoffLabel) (htn : NoWrap (addrOf topologyLabel) topoBytes) (hP : addrOf poolLabel ≠ 0)
    {Sl lib Sc B Sw : Nat} (h1 : Sl + 400 ≤ Sc) (h2 : 416 ≤ Sc) (h3 : Sc + 896 ≤ B) (h5 : B + 51888 ≤ Sw) (h6 : B = Sl + 1312)
    (hstk : ∀ rt : Runtime, rt.budget = B → ProverAsm.Runtime.Spawn.StackLeft rt Sc Sw lib) (off : Nat) :
    SpawnExternal ((wrt B).unmapped U) Sc Sl off refAttrs noKeys Sw lib StartRefused ∧
      RuntimeContracts ((wrt B).unmapped U) B Sw (BitVec.ofNat 64 tlsBase) (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off ∧
      ProverX64V3Clmul.DispKit.PoolInitIn (PoolEnd k StartRefused) ((wrt B).unmapped U) B (BitVec.ofNat 64 tlsBase) off := by
  obtain ⟨_, hon⟩ := hp.setup.once
  obtain ⟨_, hdr⟩ := hp.drain
  obtain ⟨⟨_, t1⟩, ⟨_, t2⟩, ⟨_, t3⟩, ⟨_, t4⟩⟩ := hp.topo
  obtain ⟨N, _, hlib, hno⟩ := hp.libc
  obtain ⟨_, hmc⟩ := hp.memcpy
  obtain ⟨_, hms⟩ := hp.memset
  obtain ⟨_, hge⟩ := hp.getenv
  obtain ⟨_, haf⟩ := hp.affinity
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, -, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩, ⟨_, a8⟩⟩ := hp.threads
  obtain ⟨_, hst⟩ := hp.start
  have CC : ∀ S, CContracts ((wrt B).unmapped U) S (BitVec.ofNat 64 tlsBase) := fun S ↦ (cContracts (B := B) (S := S) hlib hno hmc hms hR).unmapped hL
  have C := CC Sl
  have L : LibraryAt ((wrt B).unmapped U) Sl (BitVec.ofNat 64 tlsBase) := ⟨C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free, C.futexWake, C.tls, C.plt, C.log10, C.cxa⟩
  have hlc : SpawnLibc ((wrt B).unmapped U) refAttrs Sc := spawnLibc_threads a1 a2 a3 a5 a6 a7
  have H : SpawnExternal ((wrt B).unmapped U) Sc Sl off refAttrs noKeys Sw lib StartRefused := ⟨hlc, create_refuses a8, getenv_unset hge _, hstk _ rfl, start_refused hst⟩
  have st : ∀ {l : Label} {n : Nat}, NativeRustcX64.Placed (stopAt l) n → TopoStop.StopsAt l := fun h m ↦
    (stopAt_spec h (P := fun _ ↦ True) (Q := fun _ _ ↦ False) m trivial).mono fun _ h ↦ h.elim (fun h ↦ h.2.2.elim) id
  have hT : TopologyInitSpec ((wrt B).unmapped U) B (BitVec.ofNat 64 tlsBase) := by
    obtain ⟨Sa, hSa⟩ : ∃ Sa, B = 832 + 80 + Sa + 176 := ⟨B - 1088, by omega⟩
    have := TopoStop.topologyInit_stops (tb := BitVec.ofNat 64 tlsBase) t1 t2 t3 t4 (OnceWalk.onceCall_spec hon) (CC Sa).malloc (CC Sa).free hp.opens (st haf)
    rwa [← hSa] at this
  exact ⟨H, runtimeContracts_of_library hp.setup L h1 h2 h3 ⟨Nat.le_refl _, hcur B, fun _ ↦ trivial⟩ rfl hT (fun _ _ _ ↦ drain_unmapped hL hR hlib hno hmc hms hon hdr htn) (Nat.le_trans (Nat.le_add_right B 51888) h5) hP H,
    poolInitIn_of_library hp.setup L h1 h2 h3 hP H⟩

end

end Threads

end LibcWitness

#guard_axioms LibcWitness.CContracts.unmapped
#guard_axioms LibcWitness.HrkCallsWith.unmapped
#guard_axioms GetenvDbgProfSpec.unmapped
#guard_axioms LibcWitness.Threads.cold_contracts_unmapped
#guard_axioms rtAt_unmapped
#guard_axioms rtPre_unmapped

end ProverAsm.Runtime
