import ProverX64V3Clmul.Runtime.Threads.Inv.ClaimRun
import ProverX64V3Clmul.Runtime.Threads.Inv.ClaimCallStep

/-!
# `WinInst.safe` at a claim's segment end

`prog_enabled` gives `safe` inside a claim's segment. At its end the claimer stands at a call, a stop or its return.
Here: at a call of the library the thread has a move, whatever the other buffers hold.

`Step.exec` holds a library call back while another thread's buffer holds an entry on a byte the call takes from the
library (`gives`). Such entries can exist: a claim that wrote its block and freed it leaves its entries on bytes the
library now owns. The allocator's sure end may hand out such a block. But every allocation may fail, and its null
return takes no byte. So the thread steps there.

- `step_of_noTake`: a call at a place of the library, with an end at which the library owns every byte it owned before
  (`NoTakeEnd`), is a step of a running thread with an empty buffer;
- `callRet`: a call's return with RAX `v` that changes nothing else; `alloc_end0` (`malloc`, `calloc`, `realloc`
  returning null) and `alloc_end12` (`posix_memalign` returning `ENOMEM`) are such ends, at the library's state
  unchanged; so are `dtor_end` (`__cxa_thread_atexit_impl` returning `0`) and `free`'s sure end (`free_noTake`,
  `free` keeps every byte the library owned);
- `noTake_malloc`, `noTake_calloc`, `noTake_memalign`, `noTake_realloc`, `noTake_free`, `noTake_dtor`: the call at
  the thread's view, from the walk's facts at the call (as the `moves_*` lemmas take them);
- `endStop_view`: a stop of the walk's state is one of the thread's, the return slot read alike.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (At)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

local notation "A" => arch lib Call Spawn

variable (Call) in
/-- **A call with an end that takes no byte from the library**: the call is defined at `st`, and some end of it,
reached from every post the call guarantees, leaves the library owning every byte it owned (`StepAt`'s library
clause, without the rely). -/
def NoTakeEnd (tb : BitVec 64) (g : G) (st : MachineState) : Prop :=
  Call.call tb g st (fun _ _ ↦ True) ∧
    ∃ g' st', st'.data.fsBase = st.data.fsBase ∧ (∀ q, Call.own g q → Call.own g' q) ∧
      ∀ P, Call.call tb g st P → P g' st'

/-- **A running thread with an empty buffer at a call with an end that takes no byte steps**: the end is a successor
(`Moves`), and no entry of another buffer is on a byte it takes (`gives`). -/
theorem step_of_noTake {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState}
    (ht : S.thr i = some t) (hr : t.mode = .run) (hb : S.buf i = []) (hl : lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall") (h : NoTakeEnd Call t.tb S.lib (view t.st S.mem)) :
    ∃ S', Step A i S S' := by
  obtain ⟨hdef, g', st', hfs, hown, hend⟩ := h
  obtain ⟨es, hes⟩ := libEntries_of
    (W := fun q ↦ Call.wr t.tb S.lib (view t.st S.mem) q ∨ Call.own S.lib q ∨ Call.own g' q)
    (fd := Call.fenced t.tb S.lib (view t.st S.mem)) (m := S.mem) (m' := st'.data.dmem)
    (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) fun a _ ↦
    List.mem_map.mpr ⟨a.toNat, List.mem_range.mpr a.isLt, by simp⟩
  have hv : S.view A i = S.mem := by simp [Sys.view, Arch.view, hb]
  have hm : Moves A t.tb S.lib (t.st, S.mem) g' (st', es) :=
    ⟨.inl ⟨hl, Call.mono _ _ _ _ _ (fun _ _ _ _ _ _ ↦ trivial) hdef⟩, fun P hP ↦ by
      rcases hP with ⟨-, hP⟩ | ⟨hl', -⟩
      · exact hend _ hP hfs es hes
      · exact absurd hl hl'⟩
  have hwk : (A).wake t.st = none := by simp [arch, hns]
  have hwt : (A).wait t.st = none := by simp [arch, hns]
  by_cases hd : (A).direct t.st
  · exact ⟨_, .execD ht hr hwk (fun a v e ↦ by rw [hwt] at e; cases e) hb hd hm rfl⟩
  · exact ⟨_, .exec ht hr hwk hwt trivial hd (by rw [hv]; exact hm) fun _ _ _ _ ⟨x, _, ho, hno⟩ ↦
      hno (hown x.1 ho)⟩

omit [Host] in
/-- **A call's return with RAX `v`**, nothing else changed: at the return address, RSP `8` higher, the direction
flag clear. -/
def callRet (st : MachineState) (v : BitVec 64) : MachineState :=
  ⟨{ st.data with regs := (st.data.regs.set64 .rax v).set64 .rsp (rspOf st.data + 8#64), df := false },
    retOf st.data⟩

omit [Host] in
theorem callRet_rax (st : MachineState) (v : BitVec 64) : reg (callRet st v).data .rax = v :=
  (get64_set64_ne (st.data.regs.set64 .rax v) (r := .rsp) (r' := .rax) _ (by decide)).trans
    (get64_set64_self _ _ _)

omit [Host] in
/-- **`callRet` is a return `LibCallAt` allows**, for every footprint and whatever its `Post` asks of it. -/
theorem callRet_ret (st : MachineState) (v : BitVec 64) {X Y : MachineData → BitVec 64 → Prop}
    {Q : MachineData → MachineData → Prop} (hQ : Q st.data (callRet st v).data) :
    RetOf (fun m m' ↦ SameOutside m.dmem m'.dmem (X m) ∧ SavedOff (Y m) m m' ∧ HoleKept m m' ∧ m'.df = false ∧
      Q m m') st.data (callRet st v) :=
  ⟨rfl, get64_set64_self (st.data.regs.set64 .rax v) .rsp _, fun _ _ ↦ rfl,
    ⟨fun r hr ↦ by cases r <;> first | rfl | (simp [calleeSaved] at hr), fun _ _ h ↦ h⟩, fun _ _ h ↦ h, rfl, hQ⟩

/-- **`malloc`, `calloc` and `realloc` may fail, taking no byte**: at the library's state unchanged, the return
with RAX `0` is an end of each of them (not of `free` or `posix_memalign`, whose posts it does not meet). -/
theorem alloc_end0 {rt : Runtime} {Al : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt Al Call off B K Img) {tb : BitVec 64} {g : G}
    {st : MachineState} (hheap : HeapPc Al st.pc) (hf : st.pc ≠ Kraken.label! Al.free)
    (hm : st.pc ≠ Kraken.label! Al.posixMemalign) : ∀ P, Call.call tb g st P → P g (callRet st 0) := by
  intro P hP
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g st hheap
  have hr := callRet_rax st 0
  have ho : (∀ p n, B g p n → ¬ False → B g p n) ∧ ∀ n, K g n → K g n := ⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩
  rcases (hiff P).1 hP with h | h | h | h | h
  · exact absurd h.1 hf
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret st 0 ⟨ho, fun h ↦ absurd hr h⟩)
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret st 0 ⟨ho, fun h ↦ absurd hr h⟩)
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret st 0 fun _ _ ↦ ⟨fun _ ↦ ⟨ho, fun _ _ ↦ rfl⟩, fun h ↦ absurd hr h⟩)
  · exact absurd h.1 hm

/-- **`posix_memalign` may fail, taking no byte**: the return with EAX `ENOMEM` (12) at the library's state
unchanged is an end of it (of no other allocator entry, whose posts it does not meet at a nonzero RAX). -/
theorem alloc_end12 {rt : Runtime} {Al : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt Al Call off B K Img) {tb : BitVec 64} {g : G}
    {st : MachineState} (hheap : HeapPc Al st.pc) (hf : st.pc ≠ Kraken.label! Al.free)
    (hm : st.pc ≠ Kraken.label! Al.malloc) (hc : st.pc ≠ Kraken.label! Al.calloc)
    (hre : st.pc ≠ Kraken.label! Al.realloc) : ∀ P, Call.call tb g st P → P g (callRet st 12#64) := by
  intro P hP
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g st hheap
  have hr : (reg (callRet st 12#64).data .rax).setWidth 32 ≠ 0 := by rw [callRet_rax]; decide
  rcases (hiff P).1 hP with h | h | h | h | h
  · exact absurd h.1 hf
  · exact absurd h.1 hm
  · exact absurd h.1 hc
  · exact absurd h.1 hre
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret st 12#64 ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun h ↦ absurd h hr⟩)

/-- **The allocator's and the start calls' entries are distinct** (`StartApart`), as the ends above need them. -/
theorem apart_labels (h : StartApart glibcAlloc) :
    let l := fun s ↦ Kraken.label! s
    l "malloc" ≠ l "free" ∧ l "malloc" ≠ l "posix_memalign" ∧ l "calloc" ≠ l "free" ∧
      l "calloc" ≠ l "posix_memalign" ∧ l "realloc" ≠ l "free" ∧ l "realloc" ≠ l "posix_memalign" ∧
      l "posix_memalign" ≠ l "free" ∧ l "posix_memalign" ≠ l "malloc" ∧ l "posix_memalign" ≠ l "calloc" ∧
      l "posix_memalign" ≠ l "realloc" ∧ l "pthread_key_create" ≠ l "__cxa_thread_atexit_impl" ∧
      ∀ s ∈ ["__cxa_thread_atexit_impl", "free", "malloc", "calloc", "realloc", "posix_memalign"],
        l s ≠ l "syscall" := by
  obtain ⟨hnd, hsys⟩ := h
  simp only [startHeapAddrs, glibcAlloc, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil] at hnd
  simp only [startHeapAddrs, glibcAlloc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hsys
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The stack of a call into the library from the walk's state `st` at the view `d` agreeing on the claim's bytes:
`StackOk` of the budget, aligned, the direction flag clear, its bytes the claim's. -/
theorem heap_view {rt : Runtime} {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData}
    {bs : List (BitVec 64 × Nat)} {st : MachineState} {d : DataMem} (hh : HeapCall rt S S' m st)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q) :
    StackOk (view st d).data rt.budget ∧ (view st d).data.df = false ∧ (rspOf (view st d).data).toNat % 16 = 8 ∧
      ∀ q, scratchRet (view st d).data rt.budget q → AllocRd S R W m bs q := by
  have hst : StackOk st.data rt.budget := ProverX64V3Clmul.Runtime.StackOk.mono hh.stack hh.budget
  have hsc : ∀ q, scratchRet st.data rt.budget q → AllocRd S R W m bs q := fun q hq ↦
    .inr (.inr (.inl (hh.sub q ((Site.stackOk_scr hh.stack hh.budget).2 q hq))))
  refine ⟨⟨hst.1, hst.2.1, fun i hi ↦ ?_⟩, hh.df.2, hh.df.1, hsc⟩
  show (d.get? (rspOf st.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i)).isSome
  rw [hag _ (hsc _ (inRange_of_lt hi))]
  exact hst.2.2 i hi

omit [Host] in
/-- **The old block of `free` and `realloc` is the held block `b`** at RDI, live in the library's state (a block's
size is told by its address). -/
theorem oldBlk_iff {B : G → BitVec 64 → Nat → Prop} (hsz : ∀ g p n n', B g p n → B g p n' → n = n') {g : G}
    {st : MachineState} {d : DataMem} {b : BitVec 64 × Nat} (hlive : B g b.1 b.2) (hrdi : reg st.data .rdi = b.1)
    (q : BitVec 64) : oldBlk B g (view st d).data q ↔ InRange b.1 b.2 q := by
  refine ⟨fun ⟨n, hn, hq⟩ ↦ ?_, fun hq ↦ ⟨b.2, hrdi ▸ hlive, hrdi ▸ hq⟩⟩
  have hrdi' : reg (view st d).data .rdi = b.1 := hrdi
  rw [hrdi'] at hn hq
  rwa [hsz g b.1 n b.2 hn hlive] at hq

section
variable {rt : Runtime} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
  {Img : BitVec 64 → Prop} (hA : AllocCalls rt glibcAlloc Call off B K Img) (hSA : StartApart glibcAlloc)
  {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {tb : BitVec 64}
  {st : MachineState} {g : G} {d : DataMem} (hh : HeapCall rt S S' m st) (hok : Call.ok g)
  (hnot : ∀ q, AllocRd S R W m bs q → ¬ Call.own g q) (herr : ∀ q, InRange (tb + off) 4 q → ¬ Call.own g q)
  (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q)
include hA hSA hh hok hnot herr hag

/-- **A claim's `malloc` at the thread's view has an end that takes no byte**: its null return. -/
theorem noTake_malloc (hpc : st.pc = Kraken.label! "malloc") (hpos : 0 < (reg st.data .rdi).toNat) :
    NoTakeEnd Call tb g (view st d) := by
  obtain ⟨hv1, hv2, hv3, hsc⟩ := heap_view hh hag
  have hl := apart_labels hSA
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g (view st d) (.inl (.inl hpc))
  exact ⟨(hiff _).2 (.inr (.inl ⟨hpc, hok, hv1, hv2, hv3, fun q h ↦
      h.elim (fun h ↦ hnot q (hsc q h)) (Or.elim · False.elim (herr q)), hpos, fun _ _ _ ↦ trivial⟩)),
    g, callRet (view st d) 0, rfl, fun _ h ↦ h, alloc_end0 hA (.inl (.inl hpc)) (hpc ▸ hl.1) (hpc ▸ hl.2.1)⟩

/-- **A claim's `calloc` at the thread's view has an end that takes no byte**: its null return. -/
theorem noTake_calloc (hpc : st.pc = Kraken.label! "calloc")
    (hpos : 0 < (reg st.data .rdi).toNat * (reg st.data .rsi).toNat) : NoTakeEnd Call tb g (view st d) := by
  obtain ⟨hv1, hv2, hv3, hsc⟩ := heap_view hh hag
  have hl := apart_labels hSA
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g (view st d) (.inl (.inr (.inl hpc)))
  exact ⟨(hiff _).2 (.inr (.inr (.inl ⟨hpc, hok, hv1, hv2, hv3, fun q h ↦
      h.elim (fun h ↦ hnot q (hsc q h)) (Or.elim · False.elim (herr q)), hpos, fun _ _ _ ↦ trivial⟩))),
    g, callRet (view st d) 0, rfl, fun _ h ↦ h, alloc_end0 hA (.inl (.inr (.inl hpc))) (hpc ▸ hl.2.2.1) (hpc ▸ hl.2.2.2.1)⟩

/-- **A claim's `posix_memalign` at the thread's view has an end that takes no byte**: its `ENOMEM` return. -/
theorem noTake_memalign (hpc : st.pc = Kraken.label! "posix_memalign")
    (halign : ∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k) (hpos : 0 < (reg st.data .rdx).toNat)
    (hnw : NoWrap (reg st.data .rdi) 8)
    (hout : ∀ q, InRange (reg st.data .rdi) 8 q → AllocWr S W m bs q ∧ ¬ scratchRet st.data S' q)
    (hmap : Mapped st.data.dmem (reg st.data .rdi) 8) (hga : GotApart (reg st.data .rdi) 8) :
    NoTakeEnd Call tb g (view st d) := by
  obtain ⟨hv1, hv2, hv3, hsc⟩ := heap_view hh hag
  have hl := apart_labels hSA
  have hwr : ∀ q, InRange (reg st.data .rdi) 8 q → AllocRd S R W m bs q := fun q hq ↦ by
    rcases (hout q hq).1 with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g (view st d) (.inl (.inr (.inr (.inr hpc))))
  refine ⟨(hiff _).2 (.inr (.inr (.inr (.inr ⟨hpc, hok, hv1, hv2, hv3, ?_, ⟨halign, fun i hi ↦ ?_, hnw,
      fun q hq hs ↦ (hout q hq).2 ((Site.stackOk_scr hh.stack hh.budget).2 q hs), hga, hpos⟩,
      fun _ _ _ ↦ trivial⟩)))), g, callRet (view st d) 12#64, rfl, fun _ h ↦ h,
    alloc_end12 hA (.inl (.inr (.inr (.inr hpc)))) (hpc ▸ hl.2.2.2.2.2.2.1) (hpc ▸ hl.2.2.2.2.2.2.2.1)
      (hpc ▸ hl.2.2.2.2.2.2.2.2.1) (hpc ▸ hl.2.2.2.2.2.2.2.2.2.1)⟩
  · rintro q (h | h | h)
    · exact hnot q (hsc q h)
    · exact h.elim
    · exact h.elim (fun h ↦ hnot q (hwr q h)) (herr q)
  · show (d.get? (reg st.data .rdi + BitVec.ofNat 64 i)).isSome
    rw [hag _ (hwr _ (inRange_of_lt hi))]
    exact hmap i hi

/-- **A claim's `realloc` at the thread's view has an end that takes no byte**: its null return, the old block
kept. -/
theorem noTake_realloc (hpc : st.pc = Kraken.label! "realloc") {b : BitVec 64 × Nat} (hmem : b ∈ bs)
    (hrdi : reg st.data .rdi = b.1) (hpos : 0 < (reg st.data .rsi).toNat) (hlive : B g b.1 b.2)
    (hmap : Mapped st.data.dmem b.1 b.2) (hnw : NoWrap b.1 b.2)
    (hoff : ∀ q, InRange b.1 b.2 q → ¬ scratchRet m S q) : NoTakeEnd Call tb g (view st d) := by
  obtain ⟨hv1, hv2, hv3, hsc⟩ := heap_view hh hag
  have hl := apart_labels hSA
  have hb : ∀ q, InRange b.1 b.2 q → AllocRd S R W m bs q := fun q hq ↦ .inr (.inr (.inr (.inr ⟨b, hmem, hq⟩)))
  have hob := oldBlk_iff hA.1 hlive hrdi (d := d)
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g (view st d) (.inl (.inr (.inr (.inl hpc))))
  refine ⟨(hiff _).2 (.inr (.inr (.inr (.inl ⟨hpc, hok, hv1, hv2, hv3, ?_, ⟨hpos, b.2, hrdi ▸ hlive,
      fun i hi ↦ ?_, hrdi ▸ hnw, fun i hi hs ↦ hoff _ (inRange_of_lt hi)
        (hh.sub _ ((Site.stackOk_scr hh.stack hh.budget).2 _ (by rw [← hrdi]; exact hs)))⟩,
      fun _ _ _ ↦ trivial⟩)))), g, callRet (view st d) 0, rfl, fun _ h ↦ h,
    alloc_end0 hA (.inl (.inr (.inr (.inl hpc)))) (hpc ▸ hl.2.2.2.2.1) (hpc ▸ hl.2.2.2.2.2.1)⟩
  · rintro q (h | h | h | h)
    · exact hnot q (hsc q h)
    · exact hnot q (hb q ((hob q).1 h))
    · exact hnot q (hb q ((hob q).1 h))
    · exact herr q h
  · show (d.get? (reg st.data .rdi + BitVec.ofNat 64 i)).isSome
    rw [hrdi, hag _ (hb _ (inRange_of_lt hi))]
    exact hmap i hi

omit hSA herr in
/-- **A claim's `free` at the thread's view has an end that takes no byte**: `free` keeps every byte the library
owned, so its sure end (`AllocCalls`' last clause) does. -/
theorem noTake_free (hpc : st.pc = Kraken.label! "free") {b : BitVec 64 × Nat} (hmem : b ∈ bs)
    (hrdi : reg st.data .rdi = b.1) (hlive : B g b.1 b.2) (hmap : Mapped st.data.dmem b.1 b.2)
    (hnw : NoWrap b.1 b.2) (hoff : ∀ q, InRange b.1 b.2 q → ¬ scratchRet m S q) :
    NoTakeEnd Call tb g (view st d) := by
  obtain ⟨hv1, hv2, hv3, hsc⟩ := heap_view hh hag
  have hb : ∀ q, InRange b.1 b.2 q → AllocRd S R W m bs q := fun q hq ↦ .inr (.inr (.inr (.inr ⟨b, hmem, hq⟩)))
  have hob := oldBlk_iff hA.1 hlive hrdi (d := d)
  obtain ⟨-, -, hiff, hret⟩ := hA.2.2 tb g (view st d) (.inr hpc)
  have hcall : ∀ P : G → MachineState → Prop, (∀ g' st', (∀ q, Call.own g q → Call.own g' q) → P g' st') →
      Call.call tb g (view st d) P := fun P hP ↦ by
    refine (hiff P).2 (.inl ⟨hpc, hok, hv1, hv2, hv3, ?_, .inr ⟨b.2, hrdi ▸ hlive, fun i hi ↦ ?_, hrdi ▸ hnw,
      fun i hi ↦ ⟨fun hs ↦ hoff _ (inRange_of_lt hi)
        (hh.sub _ ((Site.stackOk_scr hh.stack hh.budget).2 _ (by rw [← hrdi]; exact hs))),
        hnot _ (hb _ (hrdi ▸ inRange_of_lt hi))⟩⟩, fun g' st' h ↦ hP g' st' h.2.2.2.2.2.2.2.1⟩)
    · rintro q (h | h | h)
      · exact hnot q (hsc q h)
      · exact hnot q (hb q ((hob q).1 h))
      · exact hnot q (hb q ((hob q).1 h))
    · show (d.get? (reg st.data .rdi + BitVec.ofNat 64 i)).isSome
      rw [hrdi, hag _ (hb _ (inRange_of_lt hi))]
      exact hmap i hi
  have hdef := hcall _ fun _ _ _ ↦ trivial
  obtain ⟨g', st', hend⟩ := hret hdef
  exact ⟨hdef, g', st', hend.1, hend.2 _ (hcall _ fun _ _ h ↦ h), hend.2⟩

end

/-- **A claim's `__cxa_thread_atexit_impl` at the thread's view has an end that takes no byte**: its return with
EAX `0` at the library's state unchanged. -/
theorem noTake_dtor {rt : Runtime} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hSC : StartCalls rt Call lib off B K) (hSA : StartApart glibcAlloc) {S S' : Nat} {R W : BitVec 64 → Prop}
    {m : MachineData} {bs : List (BitVec 64 × Nat)} {tb : BitVec 64} {st : MachineState} {g : G} {d : DataMem}
    (hh : HeapCall rt S S' m st) (hok : Call.ok g) (hnot : ∀ q, AllocRd S R W m bs q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ Call.own g q)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q)
    (hpc : st.pc = Kraken.label! "__cxa_thread_atexit_impl") (hdso : reg st.data .rdx = addrOf dsoHandleWordLabel) :
    NoTakeEnd Call tb g (view st d) := by
  obtain ⟨hv1, hv2, hv3, hsc⟩ := heap_view hh hag
  have hl := apart_labels hSA
  obtain ⟨-, -, hiff, -⟩ := hSC tb g (view st d) ⟨_, by simp [startLabels], hpc⟩
  have hr : (reg (callRet (view st d) 0).data .rax).setWidth 32 = 0#32 := by rw [callRet_rax]; rfl
  have hk : LiveKept B K (fun _ ↦ False) g g ∧ ∀ q, Call.own g q → Call.own g q :=
    ⟨⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩, fun _ h ↦ h⟩
  refine ⟨(hiff _).2 (.inl ⟨⟨hpc, hok, hv1, hv2, hv3, ?_, hdso, fun _ _ _ ↦ trivial⟩,
      fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩), g, callRet (view st d) 0, rfl, fun _ h ↦ h, fun P hP ↦ ?_⟩
  · rintro q (h | h | h)
    · exact hnot q (hsc q h)
    · exact h.elim
    · exact herr q h
  rcases (hiff P).1 hP with h | h | h | h | h | h
  · exact h.1.2.2.2.2.2.2.2 g _ (callRet_ret _ 0 ⟨hk, hr⟩)
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret _ 0 hk)
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret _ 0 hk)
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret _ 0 hk)
  · exact h.2.2.2.2.2.2.2 g _ (callRet_ret _ 0 ⟨⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩, fun _ h ↦ h, hr⟩)
  · exact absurd (hpc.symm.trans h.1) (Ne.symm hl.2.2.2.2.2.2.2.2.2.2.1)

/-! ## At a segment's end -/

/-- **A stop of the walk's state is one of the thread's**, the two with the same registers and place (`view`) and
the return slot read alike (`FatalStop` reads it). -/
theorem endStop_view {s t : MachineState} {d : DataMem} (h : EndStop lib s) (hv : view t d = view s d)
    (hret : ∀ j < 8, t.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 j) =
      s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 j)) : EndStop lib t := by
  have hpc : t.pc = s.pc := congrArg (·.pc) hv
  have hregs : t.data.regs = s.data.regs := congrArg (·.data.regs) hv
  have hr : retOf t.data = retOf s.data := ProverX64V3Clmul.Runtime.retOf_congr (by simp [rspOf, hregs]) hret
  simp only [EndStop, ProcAbort, AbortStop, FatalStop, ProverAsm.Runtime.Spawn.StartRefused, NativeRustcX64.reg,
    LibAbort, hpc, hregs, hr] at h ⊢
  exact h

/-- **The segment ends whose move is an instruction of the program**: the jump of the stub `__tls_get_addr@PLT` and
an atomic instruction. -/
def InstrEnd (st : MachineState) : Prop :=
  st.pc = Kraken.label! "__tls_get_addr@PLT" ∨ ∃ a, AtomicAt Host.exe [a] st

/-- **Not in `Once::call`'s code**: neither at its entry nor at the closure's return into it (of the open run `on`).
`ClaimCall`'s `Once` ends are there: `Once::call` is the program's code, many moves, so the run within the rely goes
through them (`claimSteps_stepA`'s `honce`) and no segment of the run ends at one. -/
def NotOnce (on : Option OnceRun) (st : MachineState) : Prop :=
  st.pc ≠ Kraken.label! onceCallLabel ∧ ∀ o, on = some o → st.pc ≠ retOf o.m1

/-- **At a call of the library the claimer moves** (`ClaimCall`'s allocator and destructor ends, at the thread's
view `S.mem` agreeing with the walk's state `st` on the claim's bytes): the call has an end that takes no byte. At
a `pause` the walk goes on from the thread's own state, and the other ends are instructions (`InstrEnd`), but for
`Once::call`'s, which are not where a run's segment ends (`NotOnce`). The
library's state is in order and owns none of the claim's bytes nor the thread's `errno` word; the blocks the claim
holds are live there, mapped, not wrapping and off the claim's stack (`hblk`). -/
theorem claimCall_step {rt : Runtime} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Img : BitVec 64 → Prop} (hA : AllocCalls rt glibcAlloc Call off B K Img) (hSC : StartCalls rt Call lib off B K)
    (hSA : StartApart glibcAlloc)
    (hlibE : ∀ s ∈ ["__cxa_thread_atexit_impl", "free", "malloc", "calloc", "realloc", "posix_memalign"],
      lib (Kraken.label! s))
    {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hb : S.buf i = []) (hok : Call.ok S.lib) {Sz : Nat} {R W : BitVec 64 → Prop}
    {m : MachineData} {oR oW held Sh : BitVec 64 → Prop} {short : Prop} {stop : MachineState → Prop}
    {bs : List (BitVec 64 × Nat)} {on : Option OnceRun} {st : MachineState}
    {Gc : List (BitVec 64 × Nat) → Option OnceRun → MachineState → Prop} (hv : view t.st S.mem = view st S.mem)
    (hag : ∀ q, AllocRd Sz R W m bs q → S.mem.get? q = st.data.dmem.get? q)
    (hnot : ∀ q, AllocRd Sz R W m bs q → ¬ Call.own S.lib q)
    (herr : ∀ q, InRange (t.tb + off) 4 q → ¬ Call.own S.lib q)
    (hblk : ∀ b ∈ bs, B S.lib b.1 b.2 ∧ Mapped st.data.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      ∀ q, InRange b.1 b.2 q → ¬ scratchRet m Sz q)
    (hout : st.pc = Kraken.label! "posix_memalign" →
      Mapped st.data.dmem (reg st.data .rdi) 8 ∧ GotApart (reg st.data .rdi) 8)
    (hno : NotOnce on st) (h : ClaimCall rt Sz t.tb R W m oR oW held Sh short stop bs on st Gc) :
    (∃ S', Step A i S S') ∨ (∃ bs' on', Gc bs' on' (view st S.mem)) ∨ InstrEnd st := by
  have hpc : t.st.pc = st.pc := congrArg (·.pc) hv
  have hl := apart_labels hSA
  -- a call of the library at one of `hlibE`'s entries, with an end that takes no byte, is a step
  have go : ∀ s ∈ ["__cxa_thread_atexit_impl", "free", "malloc", "calloc", "realloc", "posix_memalign"],
      st.pc = Kraken.label! s → NoTakeEnd Call t.tb S.lib (view st S.mem) → ∃ S', Step A i S S' :=
    fun s hs hps hn ↦ step_of_noTake ht hr hb (hpc ▸ hps ▸ hlibE s hs) (hpc ▸ hps ▸ hl.2.2.2.2.2.2.2.2.2.2.2 s hs)
      (hv ▸ hn)
  cases h with
  | alloc h =>
    cases h with
    | pause h =>
      refine .inr (.inl ⟨_, _, h S.mem hag fun hn ↦ absurd hn.1 ?_⟩)
      show rspOf st.data ≠ rspOf st.data + 8#64
      bv_omega
    | tls _ hpc => exact .inr (.inr (.inl hpc))
    | malloc hh hpc hpos => exact .inl (go "malloc" (by simp) hpc (noTake_malloc hA hSA hh hok hnot herr hag hpc hpos))
    | calloc hh hpc hpos => exact .inl (go "calloc" (by simp) hpc (noTake_calloc hA hSA hh hok hnot herr hag hpc hpos))
    | memalign hh hpc halign hpos hnw hou =>
      exact .inl (go "posix_memalign" (by simp) hpc (noTake_memalign hA hSA hh hok hnot herr hag hpc halign hpos hnw
        hou (hout hpc).1 (hout hpc).2))
    | free hh hpc hmem harg =>
      exact .inl (go "free" (by simp) hpc (noTake_free hA hh hok hnot hag hpc hmem harg (hblk _ hmem).1
        (hblk _ hmem).2.1 (hblk _ hmem).2.2.1 (hblk _ hmem).2.2.2))
    | realloc hh hpc hmem harg hpos =>
      exact .inl (go "realloc" (by simp) hpc (noTake_realloc hA hSA hh hok hnot herr hag hpc hmem harg hpos
        (hblk _ hmem).1 (hblk _ hmem).2.1 (hblk _ hmem).2.2.1 (hblk _ hmem).2.2.2))
  | dtor hh hpc hdso =>
    exact .inl (go "__cxa_thread_atexit_impl" (by simp) hpc (noTake_dtor hSC hSA hh hok hnot herr hag hpc hdso))
  | atomic a _ _ hat => exact .inr (.inr (.inr ⟨_, hat⟩))
  | onceBegin _ _ _ h => exact absurd h.choose_spec.choose_spec.choose_spec.1 hno.1
  | onceEnd o hon _ _ _ h => exact absurd h.1 (hno.2 o hon)
  | onceDone _ h => exact absurd h.choose_spec.choose_spec.choose_spec.1 hno.1
  | onceWait _ _ _ hpc => exact absurd hpc hno.1

variable (lib) in
/-- **A segment's end of a claim's walk with fewer than `n` segment ends left after it** (`claimsB_of`'s `Qc` on
x86): a stop, a `ClaimCall` out of `Once::call`'s code after which the walk goes on with `k < n`, or the claim's end.
The run to it goes through `Once::call`'s ends (`NotOnce`), so the count may fall by more than one. -/
def ClaimEnd (rt : Runtime) (Sz : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData)
    (oR oW held Sh : BitVec 64 → Prop) (short : Prop) (stop : Prop → MachineState → Prop)
    (End : List (BitVec 64 × Nat) → MachineState → Prop) (n : Nat) (bs : List (BitVec 64 × Nat))
    (st : MachineState) : Prop :=
  stop short st ∨ (∃ k on, k < n ∧ NotOnce on st ∧ ClaimCall rt Sz tb R W m oR oW held Sh short (stop short) bs on
    st (ClaimGo lib rt Sz tb R W m oR oW held Sh short stop End k)) ∨ End bs st

/-- **`WinInst.safe` at a claim** (`prog_enabled` and `claimCall_step`): a claimer running with an empty buffer, in
its walk's run within the rely to `ClaimEnd` (`ClaimProg`), steps, or stands where the walk's state is at a stop, at
the claim's end (its return) or at an end whose move is an instruction (`InstrEnd`). A `pause` goes on in the next
segment's run (`hrun`: the instance's conversion of a walk to a run within the rely, through `Once::call`'s ends
as `claimSteps_stepA`'s `honce`; `claimsB_of`'s `hcallRun` is asked at the ends this run stops at, none of them in
`Once::call`).
What `claimCall_step` asks of the library and the held blocks, asked where the walk's state stands. -/
theorem claim_safe (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {rt : Runtime} {off : BitVec 64}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Img : BitVec 64 → Prop}
    (hA : AllocCalls rt glibcAlloc Call off B K Img) (hSC : StartCalls rt Call lib off B K)
    (hSA : StartApart glibcAlloc)
    (hlibE : ∀ s ∈ ["__cxa_thread_atexit_impl", "free", "malloc", "calloc", "realloc", "posix_memalign"],
      lib (Kraken.label! s))
    {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hb : S.buf i = []) (hok : Call.ok S.lib) {Sz : Nat} {R W : BitVec 64 → Prop}
    {m : MachineData} {oR oW held Sh : BitVec 64 → Prop} {short : Prop} {stop : Prop → MachineState → Prop}
    {End : List (BitVec 64 × Nat) → MachineState → Prop} {Lg : G → Prop} (hg : Lg S.lib)
    {Fc Wc Rdc : List (BitVec 64 × Nat) → BitVec 64 → Prop}
    {Rel : List (BitVec 64 × Nat) → DataMem → DataMem → Prop}
    (hrun : ∀ n bs on st, ClaimGo lib rt Sz t.tb R W m oR oW held Sh short stop End n bs on st →
      Eventually (Lift.StepA lib Call Spawn t.tb (Fc bs) (Wc bs) (Rdc bs) (Rel bs) Lg)
        (ClaimEnd lib rt Sz t.tb R W m oR oW held Sh short stop End n bs) st)
    (hrefl : ∀ bs d, Rel bs d d) (hRag : ∀ bs d₁ d₂, Rel bs d₁ d₂ → ∀ q, AllocRd Sz R W m bs q → d₂.get? q = d₁.get? q)
    (hnot : ∀ bs q, AllocRd Sz R W m bs q → ¬ Call.own S.lib q)
    (herr : ∀ q, InRange (t.tb + off) 4 q → ¬ Call.own S.lib q)
    (hblk : ∀ bs s, At (Rel bs) t S.mem s → ∀ b ∈ bs, B S.lib b.1 b.2 ∧ Mapped s.data.dmem b.1 b.2 ∧
      NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → ¬ scratchRet m Sz q)
    (hout : ∀ bs s, At (Rel bs) t S.mem s → s.pc = Kraken.label! "posix_memalign" →
      Mapped s.data.dmem (reg s.data .rdi) 8 ∧ GotApart (reg s.data .rdi) 8) :
    ∀ n bs, ClaimProg lib Call Spawn t.tb (Fc bs) (Wc bs) (Rdc bs) (Rel bs) Lg
        (ClaimEnd lib rt Sz t.tb R W m oR oW held Sh short stop End n bs) t.st (S.view A i) →
      (∃ S', Step A i S S') ∨ ∃ bs s, At (Rel bs) t S.mem s ∧ (stop short s ∨ End bs s ∨ InstrEnd s) := by
  have hd : S.view A i = S.mem := by simp [Sys.view, Arch.view, hb]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro bs h
    rcases prog_enabled hsys hsp ht hr hb hg h with ⟨s, hat, hq⟩ | hS
    · rw [hd] at hat
      rcases hq with hst | ⟨k, on, hk, hno, hc⟩ | he
      · exact .inr ⟨bs, s, hat, .inl hst⟩
      · rcases claimCall_step hA hSC hSA hlibE ht hr hb hok hat.1 (hRag bs _ _ hat.2) (hnot bs) herr
            (hblk bs s hat) (hout bs s hat) hno hc with hS | ⟨bs', on', hgo⟩ | hI
        · exact .inl hS
        · refine ih k hk bs' ⟨view s S.mem, ⟨?_, ?_⟩, hrun k bs' on' _ hgo⟩
          · rw [hd]; exact hat.1
          · rw [hd]; exact hrefl bs' S.mem
        · exact .inr ⟨bs, s, hat, .inr (.inr hI)⟩
      · exact .inr ⟨bs, s, hat, .inr (.inl he)⟩
    · exact .inl hS

end

end ProverAsm.Threads.Inv
