import ProverX64V3Clmul.Runtime.Threads.Site.MemCall

/-!
# A library call by its contract is a step within the rely (threads, a thread's start)

`stepAt_lib` is `stepAt_mem` (`Site/MemCall.lean`) for a call whose contract in the thread model is one
`LibCallAt` (`Design/X64.lean`): `ErrnoCalls`, and each entry of `StartCalls` and `AllocCalls` once the contract's
disjunction is cut to the entry's label. At the call's place `s`, from every view `d` that `R` relates to the thread's
memory and every library state of `Lg`:

- the call is `LibCallAt` at its label, with the contract's premises (`LibPre`) on the view;
- it writes `libWr`, within the listed bytes `Wr`, none of `F` and none the library owns;
- it returns (the contract's `returns` clause), and every return of the contract meets `P` and keeps the library's
  bytes (`Post` says the library owns after it every byte it owned before, as `StartCallIn`'s `keep` and `free`'s).

`R` is reflexive and ignores the library's bytes. The call's ends keep `F` outside the library's bytes, by the
contract's frame.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt EndIn Keeps)

/-- **The premises of `LibCallAt`** at the caller's data `m`, the library's state `g`: the library in order, the stack
budget mapped, the direction flag clear, RSP `8` modulo `16`, the call's stack and the caller's bytes `R` and `W` none
of the library's, and `Pre`. -/
def LibPre [Kraken.Labels] {G : Type} (rt : Runtime) (C : LibCalls G) (R W : MachineData → BitVec 64 → Prop)
    (Pre : MachineData → Prop) (g : G) (m : MachineData) : Prop :=
  C.ok g ∧ StackOk m rt.budget ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ q, scratchRet m rt.budget q ∨ R m q ∨ W m q → ¬ C.own g q) ∧ Pre m

/-- **A return of `LibCallAt`** from `m`, the library's state `g` to `g'`: its frame and `Post`. -/
def LibRet [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (W Rel : MachineData → BitVec 64 → Prop)
    (Post : G → MachineData → MachineData → Prop) (g g' : G) (m : MachineData) (st' : MachineState) : Prop :=
  RetOf (fun m m' ↦ SameOutside m.dmem m'.dmem (fun q ↦ libWr rt W m q ∨ C.own g q ∨ C.own g' q) ∧
    SavedOff (fun q ↦ C.own g' q ∨ Rel m q) m m' ∧ HoleKept m m' ∧ m'.df = false ∧ Post g' m m') m st'

section
variable [Host] {G : Type} {rt : Runtime} {C : LibCalls G} {l : Label}
  {Rl Wl Rel : MachineData → BitVec 64 → Prop} {Pre : MachineData → Prop} {Post : G → MachineData → MachineData → Prop}

/-- `StartCallIn`'s post of the calls that keep: every live block and key, and every byte the library owns. -/
def startKeep (C : LibCalls G) (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (g g' : G)
    (_ _ : MachineData) : Prop :=
  LiveKept B K (fun _ ↦ False) g g' ∧ ∀ q, C.own g q → C.own g' q

/-- No bytes. -/
def noBytes : MachineData → BitVec 64 → Prop := fun _ _ ↦ False

/-! The disjuncts of `StartCallIn`, one for each of `startLabels` (`stepAt_start`'s `hin`). -/

section
variable {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {g : G} {st : MachineState}
  {Q : G → MachineState → Prop} {lib : Int64 → Prop} {off tb : BitVec 64}

theorem startIn_atexit (h : LibCallAt rt C "__cxa_thread_atexit_impl" noBytes (fun _ ↦ InRange (tb + off) 4)
    noBytes (fun m ↦ reg m .rdx = addrOf dsoHandleWordLabel)
    (fun g' m m' ↦ startKeep C B K g g' m m' ∧ (reg m' .rax).setWidth 32 = 0) g st Q)
    (hf : FatalEnd rt C lib B K (fun _ ↦ InRange (tb + off) 4) g st Q) :
    StartCallIn rt C lib off tb B K g st Q := .inl ⟨h, hf⟩

theorem startIn_self (h : LibCallAt rt C "pthread_self" noBytes noBytes noBytes (fun _ ↦ True)
    (startKeep C B K g) g st Q) : StartCallIn rt C lib off tb B K g st Q := .inr (.inl h)

theorem startIn_setname (h : LibCallAt rt C "pthread_setname_np" (fun m ↦ InRange (reg m .rsi) 16) noBytes noBytes
    (fun m ↦ Mapped m.dmem (reg m .rsi) 16 ∧ NoWrap (reg m .rsi) 16 ∧
      ∃ i < 16, m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) = some 0) (startKeep C B K g) g st Q) :
    StartCallIn rt C lib off tb B K g st Q := .inr (.inr (.inl h))

theorem startIn_setspecific (h : LibCallAt rt C "pthread_setspecific" noBytes (fun _ ↦ InRange (tb + off) 4) noBytes
    (fun m ↦ K g (keyOf m)) (startKeep C B K g) g st Q) : StartCallIn rt C lib off tb B K g st Q :=
  .inr (.inr (.inr (.inl h)))

theorem startIn_keyDelete (h : LibCallAt rt C "pthread_key_delete" noBytes noBytes noBytes (fun m ↦ K g (keyOf m))
    (fun g' m m' ↦ LiveKept B K (· = keyOf m) g g' ∧ (∀ q, C.own g q → C.own g' q) ∧ (reg m' .rax).setWidth 32 = 0)
    g st Q) : StartCallIn rt C lib off tb B K g st Q := .inr (.inr (.inr (.inr (.inl h))))

theorem startIn_keyCreate (h : LibCallAt rt C "pthread_key_create" noBytes (fun m ↦ InRange (reg m .rdi) 4) noBytes
    (fun m ↦ Mapped m.dmem (reg m .rdi) 4 ∧ NoWrap (reg m .rdi) 4 ∧ GotApart (reg m .rdi) 4 ∧
      ∀ q, InRange (reg m .rdi) 4 q → ¬ scratchRet m rt.budget q)
    (fun g' m m' ↦ startKeep C B K g g' m m' ∧ ((reg m' .rax).setWidth 32 = 0 →
      ∃ n, WordAt m'.dmem (reg m .rdi) 4 n ∧ K g' n ∧ ¬ K g n)) g st Q) : StartCallIn rt C lib off tb B K g st Q :=
  .inr (.inr (.inr (.inr (.inr h))))

end

/-- `LibCallAt` from its premises: every return of the contract meets `P`. -/
theorem libCallAt_of {g : G} {st : MachineState} {P : G → MachineState → Prop} (hpc : st.pc = Kraken.label! l)
    (hpre : LibPre rt C Rl Wl Pre g st.data) (hP : ∀ g' st', LibRet rt C Wl Rel Post g g' st.data st' → P g' st') :
    LibCallAt rt C l Rl Wl Rel Pre Post g st P :=
  ⟨hpc, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2, fun g' st' h ↦ hP g' st' h⟩

/-- A return of a `LibCallAt` call meets the contract's guarantee. -/
theorem libCallAt_ret {g : G} {st : MachineState} {P : G → MachineState → Prop}
    (h : LibCallAt rt C l Rl Wl Rel Pre Post g st P) {g' : G} {st' : MachineState}
    (hr : LibRet rt C Wl Rel Post g g' st.data st') : P g' st' :=
  h.2.2.2.2.2.2.2 g' st' hr

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- **A call of the C library by its `LibCallAt` contract is a step within `R`** (`stepAt_mem` for the calls of
`StartCalls`, `AllocCalls` and `ErrnoCalls`). At the place `s` of the library (not `syscall`), for every library state
`g` of `Lg` and every view `d` that `R` relates to the thread's memory: no `pthread_create` starts there; the call is
`LibCallAt … l (Rl g) (Wl g) (Rel g) (Pre g) (Post g)` (`hcall`, the trusted contract cut to its label; its pieces
may name `g`, as a live key or block), with its premises on the view (`hpre`); it returns (`hcall`'s last clause); its
footprint and `libWr` are within the listed `Wr`, none of `F` and none the library owns; each return meets `P` (`hP`)
and keeps the library's bytes (`hown`). `R` is reflexive and ignores the library's bytes. -/
theorem stepAt_lib {rt : Runtime} {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop} {l : Label} {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {s : MachineState} {P : MachineState → Prop}
    (hl : lib s.pc) (hsys : s.pc ≠ Kraken.label! "syscall") (hpc : s.pc = Kraken.label! l)
    (hsp : ∀ g d g' st' o, Lg g → R s.data.dmem d → ¬ Spawn tb g (view s d) g' st' o)
    (hcall : ∀ g d, Lg g → R s.data.dmem d → (∀ q, Call.wr tb g (view s d) q → Wr q) ∧
      (∀ Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g (view s d) Q →
        Call.call tb g (view s d) Q) ∧
      (Call.call tb g (view s d) (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = (view s d).data.fsBase ∧
        ∀ Q, Call.call tb g (view s d) Q → Q g' st'))
    (hpre : ∀ g d, Lg g → R s.data.dmem d → LibPre rt Call (Rl g) (Wl g) (Pre g) g (view s d).data)
    (hWr : ∀ g d, Lg g → R s.data.dmem d → ∀ q, libWr rt (Wl g) (view s d).data q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hown : ∀ g d g' m', Lg g → R s.data.dmem d → Post g g' (view s d).data m' →
      ∀ q, Call.own g q → Call.own g' q)
    (hP : ∀ g d g' st', Lg g → R s.data.dmem d →
      LibRet rt Call (Wl g) (Rel g) (Post g) g g' (view s d).data st' → P st')
    (hrefl : ∀ d, R d d)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) :
    StepAt lib Call Spawn tb F R Lg s P := by
  refine .inr ⟨hl, hsys, fun g d hg hd ↦ ?_⟩
  obtain ⟨hwv, hiff, hret⟩ := hcall g d hg hd
  have hvpc : (view s d).pc = Kraken.label! l := hpc
  -- the contract, with every return's guarantee
  have hlc : ∀ Q : G → MachineState → Prop,
      (∀ g' st', LibRet rt Call (Wl g) (Rel g) (Post g) g g' (view s d).data st' → Q g' st') →
      Call.call tb g (view s d) Q := fun Q hQ ↦ hiff Q (libCallAt_of hvpc (hpre g d hg hd) hQ)
  refine ⟨fun g' st' o ↦ hsp g d g' st' o hg hd, fun q hq hFq ↦ hF q hFq (hwv q hq),
    fun q hq ↦ hM g hg q (hwv q hq), ?_, ⟨wl, fun q hq ↦ hwl q (hwv q hq)⟩, hRo, fun Q hQ ↦ hlc Q ?_⟩
  · -- a return, which keeps the library's bytes
    obtain ⟨g', st', hfs, h⟩ := hret (hlc _ fun _ _ _ ↦ trivial)
    have hr := h _ (hlc (fun g' st' ↦ LibRet rt Call (Wl g) (Rel g) (Post g) g g' (view s d).data st') fun _ _ h ↦ h)
    exact ⟨g', st', hfs, hown g d g' _ hg hd hr.2.2.2.2.2.2, h⟩
  · intro g' st' hr
    have hso := hr.2.2.1
    refine hQ g' st' (fun q _ hq ↦ hown g d g' _ hg hd hr.2.2.2.2.2.2 q hq)
      ⟨st'.data, hP g d g' st' hg hd hr, hrefl _, rfl⟩ fun q hq ↦ hso q ?_
    rintro (hw' | ho | ho)
    · exact hF q hq.1 (hWr g d hg hd q hw')
    · exact hq.2.1 ho
    · exact hq.2.2 ho

/-- **A call of `StartCalls`** at the place `s` (one of `startLabels`), by the disjunct `LibCallAt … l …` of
`StartCallIn` (`hin`): `stepAt_lib` with the footprint `libWr rt (startW (tb + off) s.pc)` and the contract's
`returns`. -/
theorem stepAt_start {rt : Runtime} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop} {l : Label} {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {s : MachineState} {P : MachineState → Prop} (hS : StartCalls rt Call lib off B K) (hst : StartPc s.pc)
    (hl : lib s.pc) (hsys : s.pc ≠ Kraken.label! "syscall") (hpc : s.pc = Kraken.label! l)
    (hin : ∀ g st Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g st Q →
      StartCallIn rt Call lib off tb B K g st Q)
    (hsp : ∀ g d g' st' o, Lg g → R s.data.dmem d → ¬ Spawn tb g (view s d) g' st' o)
    (hpre : ∀ g d, Lg g → R s.data.dmem d → LibPre rt Call (Rl g) (Wl g) (Pre g) g (view s d).data)
    (hW0 : ∀ q, libWr rt (startW (tb + off) s.pc) s.data q → Wr q)
    (hWl : ∀ g d, Lg g → R s.data.dmem d → ∀ q, libWr rt (Wl g) (view s d).data q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hown : ∀ g d g' m', Lg g → R s.data.dmem d → Post g g' (view s d).data m' →
      ∀ q, Call.own g q → Call.own g' q)
    (hP : ∀ g d g' st', Lg g → R s.data.dmem d →
      LibRet rt Call (Wl g) (Rel g) (Post g) g g' (view s d).data st' → P st')
    (hrefl : ∀ d, R d d)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) :
    StepAt lib Call Spawn tb F R Lg s P :=
  stepAt_lib hl hsys hpc hsp (fun g d _ _ ↦
    have h := hS tb g (view s d) hst
    ⟨fun q hq ↦ hW0 q (by rw [h.2.1] at hq; exact hq), fun Q hQ ↦ (h.2.2.1 Q).2 (hin g _ Q hQ), h.2.2.2⟩)
    hpre hWl hwl hF hM hown hP hrefl hRo

/-- **A call of the C library whose contract may end the process is a step within `R`** (`stepAt_lib` for
`__cxa_thread_atexit_impl`, whose contract is `LibCallAt … ∧ FatalEnd …`): as `stepAt_lib`, and each fatal end that
`FatalEnd` covers (its writes within `libWr` with the same named writes `Wl g`) meets `P` too (`hPf`). The end the
thread can always step to keeps the library's bytes: a return by `hown`, a fatal end by `FatalEnd`'s premise. -/
theorem stepAt_libF {rt : Runtime} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop} {l : Label} {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {s : MachineState} {P : MachineState → Prop}
    (hl : lib s.pc) (hsys : s.pc ≠ Kraken.label! "syscall") (hpc : s.pc = Kraken.label! l)
    (hsp : ∀ g d g' st' o, Lg g → R s.data.dmem d → ¬ Spawn tb g (view s d) g' st' o)
    (hcall : ∀ g d, Lg g → R s.data.dmem d → (∀ q, Call.wr tb g (view s d) q → Wr q) ∧
      (∀ Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g (view s d) Q ∧
          FatalEnd rt Call lib B K (Wl g) g (view s d) Q → Call.call tb g (view s d) Q) ∧
      (Call.call tb g (view s d) (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = (view s d).data.fsBase ∧
        ∀ Q, Call.call tb g (view s d) Q → Q g' st'))
    (hpre : ∀ g d, Lg g → R s.data.dmem d → LibPre rt Call (Rl g) (Wl g) (Pre g) g (view s d).data)
    (hWr : ∀ g d, Lg g → R s.data.dmem d → ∀ q, libWr rt (Wl g) (view s d).data q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hown : ∀ g d g' m', Lg g → R s.data.dmem d → Post g g' (view s d).data m' →
      ∀ q, Call.own g q → Call.own g' q)
    (hP : ∀ g d g' st', Lg g → R s.data.dmem d →
      LibRet rt Call (Wl g) (Rel g) (Post g) g g' (view s d).data st' → P st')
    (hPf : ∀ g d st', Lg g → R s.data.dmem d → FatalStop lib st' →
      (∀ j < 8, scratchRet (view s d).data rt.budget (rspOf st'.data + BitVec.ofNat 64 j)) → P st')
    (hrefl : ∀ d, R d d)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) :
    StepAt lib Call Spawn tb F R Lg s P := by
  refine .inr ⟨hl, hsys, fun g d hg hd ↦ ?_⟩
  obtain ⟨hwv, hiff, hret⟩ := hcall g d hg hd
  have hvpc : (view s d).pc = Kraken.label! l := hpc
  -- the contract, with every return's and every fatal end's guarantee
  have hlc : ∀ Q : G → MachineState → Prop,
      (∀ g' st', LibRet rt Call (Wl g) (Rel g) (Post g) g g' (view s d).data st' → Q g' st') →
      FatalEnd rt Call lib B K (Wl g) g (view s d) Q → Call.call tb g (view s d) Q := fun Q hQ hQf ↦
    hiff Q ⟨libCallAt_of hvpc (hpre g d hg hd) hQ, hQf⟩
  -- an end keeps what the caller's bytes outside the library's were, on `F`
  have hkeep : ∀ g' (st' : MachineState),
      SameOutside (view s d).data.dmem st'.data.dmem (fun q ↦ libWr rt (Wl g) (view s d).data q ∨
        Call.own g q ∨ Call.own g' q) →
      Keeps (fun q ↦ F q ∧ ¬ Call.own g q ∧ ¬ Call.own g' q) d st'.data.dmem := fun g' st' hso q hq ↦
    hso q fun h ↦ by
      rcases h with hw' | ho | ho
      · exact hF q hq.1 (hWr g d hg hd q hw')
      · exact hq.2.1 ho
      · exact hq.2.2 ho
  refine ⟨fun g' st' o ↦ hsp g d g' st' o hg hd, fun q hq hFq ↦ hF q hFq (hwv q hq),
    fun q hq ↦ hM g hg q (hwv q hq), ?_, ⟨wl, fun q hq ↦ hwl q (hwv q hq)⟩, hRo,
    fun Q hQ ↦ hlc Q (fun g' st' hr ↦ ?_) fun g' st' ho _ hfs hsr hso _ _ ↦ ?_⟩
  · -- an end that keeps the library's bytes: a return by `hown`, a fatal end by `FatalEnd`'s fence
    obtain ⟨g', st', hfs, h⟩ := hret (hlc _ (fun _ _ _ ↦ trivial) fun _ _ _ _ _ _ _ _ _ ↦ trivial)
    exact ⟨g', st', hfs, h _ (hlc (fun g' _ ↦ ∀ q, Call.own g q → Call.own g' q)
      (fun g' _ hr ↦ hown g d g' _ hg hd hr.2.2.2.2.2.2) fun _ _ ho _ _ _ _ _ _ ↦ ho), h⟩
  · exact hQ g' st' (fun q _ hq ↦ hown g d g' _ hg hd hr.2.2.2.2.2.2 q hq)
      ⟨st'.data, hP g d g' st' hg hd hr, hrefl _, rfl⟩ (hkeep g' st' hr.2.2.1)
  · exact hQ g' st' (fun q _ hq ↦ ho q hq) ⟨st'.data, hPf g d st' hg hd hfs hsr, hrefl _, rfl⟩
      (hkeep g' st' hso)

/-- **A call of `__errno_location`** by `ErrnoCalls`: `stepAt_lib` with the footprint the call's stack; the
library's state is unchanged. -/
theorem stepAt_errno {rt : Runtime} {off : BitVec 64} {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {s : MachineState} {P : MachineState → Prop} (hE : ErrnoCalls rt Call off)
    (hl : lib s.pc) (hsys : s.pc ≠ Kraken.label! "syscall") (hpc : s.pc = Kraken.label! "__errno_location")
    (hsp : ∀ g d g' st' o, Lg g → R s.data.dmem d → ¬ Spawn tb g (view s d) g' st' o)
    (hpre : ∀ g d, Lg g → R s.data.dmem d →
      LibPre rt Call (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ ↦ True) g (view s d).data)
    (hW0 : ∀ q, scratch s.data rt.budget q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hP : ∀ g d g' st', Lg g → R s.data.dmem d → LibRet rt Call (fun _ _ ↦ False) (fun _ _ ↦ False)
      (fun g' _ m' ↦ g' = g ∧ reg m' .rax = tb + off) g g' (view s d).data st' → P st')
    (hrefl : ∀ d, R d d)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) :
    StepAt lib Call Spawn tb F R Lg s P :=
  stepAt_lib (Rl := fun _ _ _ ↦ False) (Wl := fun _ _ _ ↦ False) (Rel := fun _ _ _ ↦ False) (Pre := fun _ _ ↦ True)
    (Post := fun g g' _ m' ↦ g' = g ∧ reg m' .rax = tb + off) hl hsys hpc hsp
    (fun g d _ _ ↦
      have h := hE tb g (view s d) hpc
      ⟨fun q hq ↦ hW0 q (by rw [h.2.1] at hq; exact hq.elim id False.elim), fun Q hQ ↦ (h.2.2.1 Q).2 hQ, h.2.2.2⟩)
    hpre (fun _ _ _ _ q hq ↦ hW0 q (hq.elim id False.elim)) hwl hF hM
    (fun _ _ _ _ _ _ h q hq ↦ h.1 ▸ hq) hP hrefl hRo

/-- **A call of `free`** by `AllocCalls A`, the block at RDI live or RDI null: `stepAt_lib` with the footprint
`libWr rt (heapW A B g (tb + off) s.pc)`, within `Wr` for each state of `Lg`. -/
theorem stepAt_free {rt : Runtime} {A : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop} {Img : BitVec 64 → Prop} {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)} {s : MachineState}
    {P : MachineState → Prop} (hAl : AllocCalls rt A Call off B K Img) (hl : lib s.pc)
    (hsys : s.pc ≠ Kraken.label! "syscall")
    (hpc : s.pc = Kraken.label! A.free)
    (hsp : ∀ g d g' st' o, Lg g → R s.data.dmem d → ¬ Spawn tb g (view s d) g' st' o)
    (hpre : ∀ g d, Lg g → R s.data.dmem d →
      LibPre rt Call (oldBlk B g) (oldBlk B g) (fun m ↦ reg m .rdi = 0 ∨ ∃ n, B g (reg m .rdi) n ∧
        Mapped m.dmem (reg m .rdi) n ∧ NoWrap (reg m .rdi) n ∧ ∀ i < n,
          ¬ scratchRet m rt.budget (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ Call.own g (reg m .rdi + BitVec.ofNat 64 i))
        g (view s d).data)
    (hW0 : ∀ g, Lg g → ∀ q, libWr rt (heapW A B g (tb + off) s.pc) s.data q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hP : ∀ g d g' st', Lg g → R s.data.dmem d → LibRet rt Call (oldBlk B g) (fun _ _ ↦ False)
      (fun g' m _ ↦ ((∀ p n, B g p n → ¬ p = reg m .rdi → B g' p n) ∧ ∀ n, K g n → K g' n) ∧
        (∀ q, Call.own g q → Call.own g' q) ∧ (reg m .rdi ≠ 0 → ∀ n, B g (reg m .rdi) n →
          (∀ n', ¬ B g' (reg m .rdi) n') ∧ ∀ i < n, Call.own g' (reg m .rdi + BitVec.ofNat 64 i)))
      g g' (view s d).data st' → P st')
    (hrefl : ∀ d, R d d)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) :
    StepAt lib Call Spawn tb F R Lg s P :=
  stepAt_lib (Rl := fun g ↦ oldBlk B g) (Wl := fun g ↦ oldBlk B g) (Rel := fun _ _ _ ↦ False)
    (Post := fun g g' m _ ↦ ((∀ p n, B g p n → ¬ p = reg m .rdi → B g' p n) ∧ ∀ n, K g n → K g' n) ∧
      (∀ q, Call.own g q → Call.own g' q) ∧ (reg m .rdi ≠ 0 → ∀ n, B g (reg m .rdi) n →
        (∀ n', ¬ B g' (reg m .rdi) n') ∧ ∀ i < n, Call.own g' (reg m .rdi + BitVec.ofNat 64 i)))
    hl hsys hpc hsp
    (fun g d hg _ ↦
      have h := hAl.2.2 tb g (view s d) (.inr hpc)
      ⟨fun q hq ↦ hW0 g hg q (by rw [h.2.1] at hq; exact hq), fun Q hQ ↦ (h.2.2.1 Q).2 (.inl hQ), h.2.2.2⟩)
    hpre (fun g _ hg _ q hq ↦ hW0 g hg q (hq.imp id fun h ↦ .inl ⟨.inr hpc, h⟩)) hwl hF hM
    (fun _ _ _ _ _ _ h ↦ h.2.1) hP hrefl hRo

/-- `Site.retWith` with the direction flag clear: a return of `TlsCall`. -/
def retWithF (m : MachineData) (rax : BitVec 64) : MachineState := Site.retWith { m with df := false } rax m.dmem

omit [Host] in
theorem retWithF_fs (m : MachineData) (rax : BitVec 64) : (retWithF m rax).data.fsBase = m.fsBase := rfl

/-- **A call of `__tls_get_addr`** by `TlsCalls`, the library's state unchanged: entered as `TlsPre` asks (`hpre`),
it writes its stack and the thread's `errno` word alone, returns RAX the thread's block plus the `tls_index`'s offset
(`retWithF` is a return), and each return meets `P`. -/
theorem stepAt_tls {rt : Runtime} {off : BitVec 64} {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)}
    {s : MachineState} {P : MachineState → Prop} (hT : TlsCalls rt Call off)
    (hl : lib s.pc) (hsys : s.pc ≠ Kraken.label! "syscall") (hpc : s.pc = Kraken.label! "__tls_get_addr")
    (hsp : ∀ g d g' st' o, Lg g → R s.data.dmem d → ¬ Spawn tb g (view s d) g' st' o)
    (hpre : ∀ g d, Lg g → R s.data.dmem d → TlsPre rt (Call.ok g) (Call.own g) (view s d).data)
    (hW0 : ∀ q, libWr rt (fun _ ↦ InRange (tb + off) 4) s.data q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hP : ∀ g d st', Lg g → R s.data.dmem d → RetOf (fun m m' ↦
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (tb + off) 4) m q ∨ Call.own g q) ∧
      SavedOff (Call.own g) m m' ∧ HoleKept m m' ∧ m'.df = false) (view s d).data st' → P st')
    (hrefl : ∀ d, R d d)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) :
    StepAt lib Call Spawn tb F R Lg s P := by
  refine .inr ⟨hl, hsys, fun g d hg hd ↦ ?_⟩
  obtain ⟨-, hw, hiff⟩ := hT tb g (view s d) hpc
  have hwv : ∀ q, Call.wr tb g (view s d) q → Wr q := fun q hq ↦ by
    rw [hw] at hq
    exact hW0 q hq
  refine ⟨fun g' st' o ↦ hsp g d g' st' o hg hd, fun q hq hFq ↦ hF q hFq (hwv q hq),
    fun q hq ↦ hM g hg q (hwv q hq), ⟨g, retWithF (view s d).data
      (tb + BitVec.ofNat 64 (wordOf d (reg s.data .rdi + 8#64) 8)), retWithF_fs _ _, fun _ h ↦ h, fun Q hQ ↦
        ((hiff Q).1 hQ).2.2 _ ⟨rfl, Site.retWith_rsp _ _ _, Site.retWith_rax _ _ _, fun _ _ ↦ rfl,
          ⟨(Site.retWith_saved _ _ (dm := d) fun _ h ↦ h).1, fun _ _ h ↦ h⟩, fun _ _ h ↦ h, rfl⟩⟩,
    ⟨wl, fun q hq ↦ hwl q (hwv q hq)⟩, hRo, fun Q hQ ↦ (hiff Q).2 ⟨hpc, hpre g d hg hd, fun st' hr ↦ ?_⟩⟩
  refine hQ g st' (fun q _ h ↦ h) ⟨st'.data, hP g d st' hg hd hr, hrefl _, rfl⟩ fun q hq ↦ hr.2.2.2.1 q ?_
  rintro (hw | ho)
  · exact hF q hq.1 (hW0 q hw)
  · exact hq.2.1 ho

end

end ProverAsm.Threads.Start

