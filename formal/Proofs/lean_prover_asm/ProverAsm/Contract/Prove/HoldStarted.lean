module

public import ProverAsm.Contract.Prove.PoolStays
public import ProverAsm.Contract.Prove.ReadyStart
public import ProverAsm.Contract.Prove.StartStaticsAt
public import ProverAsm.Contract.Prove.HoldExtra
public meta import ProverX64V3Clmul.Shim.Main
import ProverX64V3Clmul.Shim.ProgramNew.Valid.Facts
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap
public meta import ProverX64V3Clmul.Shim.Start

/-!
# From Prove's entry through `start` to `cpu::prove`'s entry, with the statics that `start` writes

`start` writes `KEYS`, what draws them, and `TABLES` (`StartSpecK`). So no set with these bytes is held from Prove's
entry on. The entry's walk is done in two parts:

1. from the entry to `start`'s return (`entry_started`), with `start`'s contract at the one call that the run makes, for any set `S` of stops (`StartEnds`);
2. from there to `cpu::prove`'s entry (`started_held`), at an entry **restarted** at `start`'s return (`Restart`): its
   memory is what `start` left, without the blocks that the call made for its caller. No byte of `startWrites` is taken
   from Prove's entry. There the ready state is the one of `ReadyCall.start`: with the buffers of `TABLES` that the call
   published.

**`prove_to_cpu_prove_k`**: `cpu::prove`'s entry with `SharedCall`, for the same reference as before (Prove's entry),
and `TABLES` built. **`prove_to_cpu_prove_kept`** says it also of more bytes of the program, which the call keeps.

Prove's own code allocates nothing before `cpu::prove`'s call, so each end but the return (`ReturnK`) is a stop of `start`: `S` for `StartEnds S`. `FinalK` is the end for `StartSpecK`, whose
stops do not tell a failed allocation from a capacity overflow.

**Open premises.** `StartEnds`, the contract of `start`, whose proof is a package of its own. For the actual caller of
Prove: `StackOffLive`, the stack off the live blocks; `hkeys`, that the ready state's memory has no byte of `KEYS`;
`hRm`, that the input's areas are data memory; and `hpath`, for the linked file.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim.StartK (StartSpecK StartPreK StartPostK StartLeaves startWrites startBlocks keysCell)
open EntryImage

@[expose] public section

/-- **The state `m` at `start`'s call** in the run of `leanvm_prover_prove` from `b.m0`: the arguments, and memory as at
the entry but for the entry's own stack. -/
structure AtStart (b : ProverX64V3Clmul.Shim.Ctx) (m : MachineData) : Prop where
  rsp : rspOf m = b.base
  rdi : reg m .rdi = b.res
  rsi : reg m .rsi = b.inp
  rdx : reg m .rdx = b.outp
  same : ∀ q, ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q → m.dmem.get? q = b.m0.dmem.get? q

/-- **The entry's return where `start` also writes its statics**: `EntryReturn`, and `startWrites` may change. -/
def ReturnK [Host] {Trace Block : Type} (C : Callees (EntryTypes Trace Block)) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb : BitVec 64) (x : Input)
    (st : MachineState) : Prop :=
  st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64 ∧ SavedOff b.σ₀.own b.m0 st.data ∧
    st.data.df = false ∧ EntryPost C x b.outp b.buf b.cap st.data ∧
    SameOutside b.m0.dmem st.data.dmem (fun a ↦ (OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨
      b.σ₀.own a ∨ Unm b.m0 a) ∨ InRegions (startWrites tb) a)

/-- **The entry's end where `start` also writes its statics**: `ReturnK`, or `AtAllocFailure`. -/
def FinalK [Host] {Trace Block : Type} (C : Callees (EntryTypes Trace Block)) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb : BitVec 64) (x : Input)
    (st : MachineState) : Prop := ReturnK C b tb x st ∨ AtAllocFailure st

/-- **`start`'s contract at the call that the run from `b` makes**, with the stops `S`: it returns as `StartSpecK` says, or it is in `S`. Nothing is asked of another call. -/
def StartEnds [Host] (S : MachineState → Prop) (PR : ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : Input) (R : BitVec 64 → Prop) : Prop :=
  ∀ m, AtStart b m → StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      StartPostK PR b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m st.data) ∨ S st) ⟨m, Kraken.label! startLabel⟩

/-- **`start`'s contract at that call, with what follows its return**: if from each state in which it can return the run comes to `Q`, then from its entry too. A set `Q` that is made from one given
execution can say what this execution met inside the call; `StartEnds` forgets it at the return. -/
def StartCont [Host] (Q : MachineState → Prop) (PR : ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : Input) (R : BitVec 64 → Prop) : Prop :=
  ∀ m, AtStart b m → StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m →
    (∀ r, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK PR b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → Eventually (step1 Host.exe) Q r) →
    Eventually (step1 Host.exe) Q ⟨m, Kraken.label! startLabel⟩

/-- What the cut after `start`'s call says: the output's two words are `0`, and `start`'s post-state since the call
`m1`. -/
def QLeaves [Host] (PR : ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : Input) (m1 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 66 = 0#64 ∧ g 67 = 0#64 ∧ ∃ σ', RtPostW b.rt b.S b.σ₀ σ'
      (fun p ↦ InRange b.res 296 p ∨ InRange (at' b.outp 16) 16 p ∨ InRegions (startWrites tb) p) m1 d ∧
    StartPost PR x b.outp b.res b.σ₀ m1 σ' d.dmem ∧ StartLeaves b.S tb b.σ₀ σ' b.res m1 d

/-- **No block of `l` has a byte of the entry's stack object**: the frame of `leanvm_prover_prove` and the stack below.
-/
def OffFrame (b : ProverX64V3Clmul.Shim.Ctx) (l : List HeapBlock) : Prop :=
  ∀ c ∈ l, ∀ q, InRange c.1 c.2 q → ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q

/-- The entry's outer memory, with the statics that `start` writes. -/
def outK [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (a : BitVec 64) : Prop := b.Out a ∨ InRegions
    (startWrites tb) a

/-- **The entry restarted**: in the memory `d` with the runtime's state `σ`. -/
def _root_.ProverX64V3Clmul.Shim.Ctx.restart (b : ProverX64V3Clmul.Shim.Ctx) (d : DataMem) (σ : RtState) :
    ProverX64V3Clmul.Shim.Ctx :=
  { b with m0 := { b.m0 with dmem := d }, σ₀ := σ }

/-- **The caller's blocks at a later state** `m` of the run from the entry `b`, with the runtime at `σ`. `H` and `H'` are the shared memory at the two. Each block that is live at the entry is
live; it has no byte of `H'` if it has none of `H`; and its bytes are as at the entry, but for the output and its buffer. -/
def EntryBlocks (b : ProverX64V3Clmul.Shim.Ctx) (H H' : BitVec 64 → Prop) (σ : RtState) (m : MachineData) : Prop :=
  ∀ c ∈ b.σ₀.live, c ∈ σ.live ∧ (¬ Meets H c → ¬ Meets H' c) ∧
    ∀ q, InRange c.1 c.2 q → ¬ InRange b.outp 32 q → ¬ InRange b.buf b.cap q → m.dmem.get? q = b.m0.dmem.get? q

open Classical in
/-- The runtime's state `σ` without the live blocks `L`. -/
noncomputable def _root_.ProverAsm.Runtime.RtState.without (σ : RtState) (L : List HeapBlock) : RtState :=
  { σ with live := σ.live.filter fun b ↦ decide (b ∉ L) }

end

public section

theorem mem_without {σ : RtState} {L : List HeapBlock} {b : HeapBlock} :
    b ∈ (σ.without L).live ↔ b ∈ σ.live ∧ b ∉ L := by
  classical
  simp [RtState.without]

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off n unit : Nat}
    {q : BitVec 64}

/-! ## The bytes that `start` writes -/

omit [Host] in
theorem entry_jump : (jumpTableLabel, 20) ∈ proveImageAll.jumps.map fun j ↦ (j.1, 4 * j.2.length) := by decide +kernel

/-- Two lists of words that are the input's: its first 192 bytes are in its areas and data memory. -/
theorem inp_area (he : EntryBase b x R) {i : Nat} (hi : i < 192) :
    R (b.inp + BitVec.ofNat 64 i) ∧ (b.m0.dmem.get? (b.inp + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, -, hw, -⟩ := he.input
  refine words_area hw ?_
  have h6 : (ProverAsm.Statement.publicInputWords x.input).length = 6 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil, h6]
  exact hi

/-- **The bytes that `start` writes are the program's**: data memory, not the runtime's, and none of the call's
objects, of the GOT, of the image's fixed bytes. -/
theorem writes_facts (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hq : InRegions (startWrites tb) q) : (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q ∧ GotApart q 1 ∧
      ¬ InRegions proveImageAll.fixed q ∧ ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q := by
  have hs := stat_image (written_stat hq)
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := writable_facts himg hs
  refine ⟨h1, h2, h3, h4, ?_⟩
  obtain ⟨r, hr, hx⟩ := hs
  rcases List.mem_append.mp hr with hr | hr
  · exact ((himg.held.held r (List.mem_append_right _ hr)).2 q hx).2.2
  · exact ((himg.held.cells r hr).2 q hx).2.2

/-- They are in no live block. -/
theorem writes_live (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hq : InRegions (startWrites tb) q) : ∀ c ∈ b.σ₀.live, ¬ InRange c.1 c.2 q := by
  obtain ⟨r, hr, hx⟩ := stat_image (written_stat hq)
  rcases List.mem_append.mp hr with hr | hr
  · exact ((himg.held.held r (List.mem_append_right _ hr)).2 q hx).2.1
  · exact ((himg.held.cells r hr).2 q hx).2.1

/-- The entry's stack object is the call's stack. -/
theorem stack_call : InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q ↔
    scratchRet b.m0 (frameSize + b.S) q := by
  rw [scratchRet, show rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) = b.base - BitVec.ofNat 64 b.S by
    rw [ProverX64V3Clmul.Shim.Ctx.base, BitVec.ofNat_add, BitVec.sub_sub], Nat.add_comm frameSize]

/-- A byte of the entry's stack object, of the output or of the buffer is data memory and not the runtime's. -/
theorem obj_byte (he : EntryBase b x R) (hq : InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q ∨
    InRange b.outp 32 q ∨ InRange b.buf b.cap q) : (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q := by
  rcases hq with hq | hq | hq
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    refine ⟨?_, he.notOwn (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8) (by simp [Ctx.objs]) i hi⟩
    exact (stack_byte he hi).1
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    refine ⟨?_, he.notOwn (b.outp, 32) (by simp [Ctx.objs]) i hi⟩
    exact (held_outp he hi).1
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    refine ⟨?_, he.notOwn (b.buf, b.cap) (by simp [Ctx.objs]) i hi⟩
    have hcap : b.cap ≠ 0 := by omega
    exact (he.output.2.2.2.2 hcap).2.2.1 i (by rw [Nat.one_mul]; exact hi)

/-- **`start` writes no byte of a cut's first six regions.** -/
theorem writes_off_base (he : EntryBase b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hq : InRegions (startWrites tb) q) : ∀ r ∈ b.baseRegions, ¬ InRange r.1 r.2 q := by
  obtain ⟨-, -, h3, h4, h5⟩ := writes_facts himg hq
  have got : ∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 q := fun l hl hx ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact h3 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  intro r hr hx
  simp only [Ctx.baseRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · refine h5 (.inr (.inr (.inr (stack_call.mp ?_))))
    exact stack_of_frame he (o := 0) (n := frameSize + 8) (by omega) (by rwa [BitVec.add_zero])
  · obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact h5 (.inl (inp_area he hi).1)
  · exact h5 (.inr (.inl hx))
  · exact got "free" (by decide) hx
  · exact got "memcpy" (by decide) hx
  · obtain ⟨j, hj, e⟩ := List.mem_map.mp entry_jump
    have h := jump_fixed hj
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2] at h
    exact h4 ⟨_, h, hx⟩

/-! ## From the entry to `start`'s return -/

omit [Host] in
/-- A cut with six regions has no other. -/
theorem base_index {A : Cut2} (hlen : A.rs.length = 6) {g : Nat → BitVec 64} {r : Nat} {o : BitVec 64 × Nat}
    (hr : (A.regions g)[r]? = some o) : r < 6 := by
  rw [Cut.regions_get] at hr
  by_contra h
  rw [List.getElem?_eq_none (by omega)] at hr
  cases hr

/-- **A call into the runtime that also writes `startWrites`**, for the entry's cuts with these in the outer memory. -/
theorem callEff_k (he : EntryBase b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) {A : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlen : A.rs.length = 6) (hlab : A.labels = labsIdx)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 b.k b.m0 frameSize b.Out NoH A P g st (rtRel b.σ₀.own)) {σ' : RtState} {W : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPost b.rt b.S b.σ₀ σ' W d1 d2)
    (hk0 : KeptRel (rtRel b.σ₀.own) b.m0.dmem d1.dmem) (hrsp : rspOf d1 = b.base) {clim : List (Nat × Nat × Nat)}
    (hW : ∀ a, W a → InLim (A.envAt b.k g st.data) clim a ∨ InRegions (startWrites tb) a) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt b.k g st.data) (outK b tb) b.m0 B g' p clim
      (fun a ↦ Rc b b.σ₀ (fun _ ↦ False) d1 a ∨ InRegions (startWrites tb) a) d1 d2 (rtRel b.σ₀.own) where
  frame := hpost.2.2.2.1.mono fun a h ↦ by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl (.inl h)))
    · refine .inr (.inl (.inl (.inr (.inl ?_))))
      unfold scratch at h
      rwa [hrsp] at h
    · exact (hW a h).imp_right fun h ↦ .inl (.inr h)
    · exact .inr (.inl (.inl (.inr (.inr (.inr h)))))
  rc a h := by
    rcases h with (h | h | h | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr (.inl h)))
    · exact h.elim
    · exact (hk0.isNoneRt h).imp (fun h ↦ .inl (.inl h)) id
    · exact .inl (.inr h)
  apart r a n hr i hi := by
    have h6 : r < 6 := base_index hlen hr
    have hh := held_base he hrs hlab hA h6 hr hi
    rintro ((h | h | h | h) | h)
    · exact hh.not_fresh (.inl h)
    · exact hh.2.2 h
    · exact h
    · have := hk0.getRt hh.2.1 hh.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact writes_off_base he himg h _ (base_regions hrs hlab hA h6 hr) (inRange_offset hi)
  kept := (hpost.give fun _ ↦ False).keepGive.map_rt
    (f := fun R a ↦ (Rc b b.σ₀ (fun _ ↦ False) d1 a ∨ InRegions (startWrites tb) a) ∧ (R a ∨ Unm b.m0 a)) fun a h ↦
      h.elim (fun h ↦ ⟨.inl (.inl h), .inl h⟩) fun h ↦ h.elim
  saved := hpost.1.1

/-- **`start` leaves its statics' writes in the outer memory**: a cut of the entry with these in it. -/
theorem at_k (he : EntryBase b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) {A : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlen : A.rs.length = 6) (hlab : A.labels = labsIdx) (hbn : A.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 b.k b.m0 frameSize b.Out NoH A P g st (rtRel b.σ₀.own)) :
    At2 b.k b.m0 frameSize (outK b tb) NoH A P g st (rtRel b.σ₀.own) where
  pc := hA.pc
  fixed := hA.fixed
  wf := hA.wf
  m := hA.m
  kept := hA.kept
  frame := hA.frame.mono fun a h ↦ h.imp_right (Or.imp_right (Or.imp_left .inl))
  outer r a n hr hn i hi h := by
    have h6 : r < 6 := base_index hlen hr
    exact h.elim (hA.outer r a n hr hn i hi) fun h ↦
      writes_off_base he himg h _ (base_regions hrs hlab hA h6 hr) (inRange_offset hi)
  born r hr := by
    rw [hbn] at hr
    cases hr
  p := hA.p

/-- **From the entry to `start`'s call**, with no contract of `start`: the call's state `m` has `start`'s precondition, and each return of it with `start`'s postcondition is the cut after the call. `hpath` to `hout`: what `startPreK_entry` asks
beside the image. -/
theorem to_start {PR : ProgramRepr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hpath : addrOf hrkPathError ≠ 0) (hh : HoleUnmapped b.m0.dmem) (hrnd : RandomStatics b.m0.dmem)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hout : ∀ q, InRegions (gPowBlocks b.m0.dmem) q → ¬ InRange b.outp 32 q) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ m, st = ⟨m, Kraken.label! startLabel⟩ ∧ AtStart b m ∧ StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m ∧
      ∀ r, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → StartPostK PR b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x m r.data → ∃ g m1, AtStart b m1 ∧ KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem ∧
      At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR b tb x m1) g r (rtRel b.σ₀.own)) ⟨b.m0, Host.addrOf b.k⟩ := by
  have he' := he.toEntryBase
  have hA := (entry_at he').toRel (rel := rtRel b.σ₀.own)
  refine At2.walk hp hA wEntry ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : entry.rs[0]? = some (17, frameSize + 8) := rfl
  have hfs : frameSize = 912 := rfl
  have := he.rsp
  have hbt := Ctx.base_toNat he'
  obtain ⟨-, hinv, hla, -, hgot, -⟩ := he.rt
  have hn0 : RtNow b b.σ₀ b.m0.dmem := ⟨hinv, hla, hgot, fun _ h ↦ .inl h⟩
  have hrt0 : Rt b [] b.m0.dmem b.m0.dmem := ⟨b.σ₀, hn0, List.nodup_nil, fun _ h ↦ by cases h⟩
  obtain ⟨-, hk1, hsame⟩ := leaf_rt he' rfl hA hm (lim := [(0, 0, frameSize)]) (by heavy_decide)
    rfl hrt0
  have hb0 : (entry.envAt b.k (gE b) b.m0).regions[0]? = some (b.base, frameSize + 8) :=
    base0 hA0 hA.fixed b.m0 _
  -- The leaf writes the frame only.
  have hframe : ∀ p, ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) p →
      s1.data.dmem.get? p = b.m0.dmem.get? p := fun p hp ↦ hsame p fun ⟨q, hq, a, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    dsimp only at hb h1 h2
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hs := stack_toNat he'
    exact hp (by rw [inRange_iff (by omega)]; omega)
  have hn1 : RtNow b b.σ₀ s1.data.dmem := hn0.frame (hm.kept_ro hA.wf) fun a hne ↦
    (steady_lim he' rfl hA.fixed (lim := [(0, 0, frameSize)]) rfl
      (Classical.byContradiction fun h ↦ hne (hsame a h))).calm
  have hrsp1 : rspOf s1.data = b.base := by
    rw [show b.base = b.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdi : reg s1.data .rdi = b.res := leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrsi : reg s1.data .rsi = b.inp := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi (.ptr 1 0) (by heavy_decide)]
    show (entry.envAt b.k (gE b) b.m0).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (b := b.inp) (n := 192) (by rw [show (entry.envAt b.k (gE b) b.m0).regions =
      entry.regions (gE b) from rfl, ProverX64V3Clmul.Shim.entry_regions]; rfl)]
    simp
  have hb2 : (entry.envAt b.k (gE b) b.m0).base 2 = b.outp :=
    Env.base_eq (base2 rfl hA.fixed b.m0 _)
  have hrdx : reg s1.data .rdx = b.outp := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt b.k (gE b) b.m0).base 2 + BitVec.ofInt 64 0 = _
    rw [hb2]
    simp
  have hat : AtStart b s1.data := ⟨hrsp1, hrdi, hrsi, hrdx, hframe⟩
  have hdf1 : s1.data.df = false := hm.df.trans he.df
  obtain ⟨⟨hsi, hso, -, -, -, -, -, -, -, -⟩, hnwS, hnwi, hnwo, -, -⟩ := objs_apart he'
  have hres : ∀ p, InRange b.res 296 p →
      InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) p :=
    fun p h ↦ stack_of_frame he' (o := 48) (n := 296) (by omega) h
  have hscr : ∀ p, scratchRet s1.data b.S p →
      InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) p := fun p h ↦ by
    unfold scratchRet at h
    rw [hrsp1] at h
    have hs := stack_toNat he'
    rw [inRange_iff (by omega)] at h ⊢
    omega
  have hobj : ∀ o' ∈ [(b.res, 296), (b.outp, 32)], ∀ p, InRange o'.1 o'.2 p →
      InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) p ∨ ∃ o ∈ b.written, InRange o.1 o.2 p := by
    intro o' ho' p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
    rcases ho' with rfl | rfl
    · exact .inl (hres p hp)
    · exact .inr ⟨(b.outp, 32), by simp [Ctx.written], hp⟩
  have hpre0 : StartPre b.rt b.S (fun _ ↦ False) b.σ₀ x R b.buf b.cap s1.data := by
    refine ⟨rtpre_of he' hn1 hk1 hrsp1, hdf1, ?_, ?_, fun q hq ↦ ?_, ?_, ?_, ?_, fun p hp ↦ ?_, ?_,
      fun _ h ↦ h.elim⟩
    · rw [hrsi]
      exact InputAt.congr he.input fun p hp ↦ hframe p (he.areas p hp).2.2.1
    · rw [hrdx]
      refine OutputAt.congr he.output (hm.kept_ro hA.wf) fun i hi ↦ hframe _ ?_
      exact not_inRange_of_apart (Apart.symm' hso) hnwo hnwS (by omega)
    · rw [hrdi, hrdx] at hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact callerObj_frame he' hn1 hk1 hrsp1 (o := 48) (n := 296) (by omega) (by omega)
          (by omega) _ (List.mem_singleton_self _)
      · refine ⟨fun i hi ↦ hk1.getRt (held_outp he' hi).2.1 (held_outp he' hi).1,
          he.noWrap (b.outp, 32) (by simp [Ctx.objs]),
          fun i hi ↦ ⟨fun h ↦ (held_outp he' hi).not_fresh (hn1.2.2.2 _ h), fun h ↦ ?_⟩⟩
        exact not_inRange_of_apart (Apart.symm' hso) hnwo hnwS hi (hscr _ h)
    · rw [hrdi, hrdx]
      exact apart_frame he' (o := 48) (n := 296) (by omega) (by omega) hso
    · rw [hrdi]
      exact fun l hl i hi h ↦ he.gotApart _ objs_stack l hl i hi (hres _ h)
    · rw [hrdx]
      exact he.gotApart (b.outp, 32) (by simp [Ctx.objs])
    · obtain ⟨h1, -, h3, h4⟩ := he.areas p hp
      rw [hrdi, hrdx]
      exact ⟨h4, fun h ↦ h3 (hscr p h), fun h ↦ h3 (hres p h), h1⟩
    · rw [hrdi, hrdx]
      exact he.statics.frame hframe (fun p hp ↦ hscr p hp) hobj
  have hpre := startPreK_entry himg hpath hh he' hrnd hstk hout hrsp1 hrdi hrdx hframe hpre0
  -- The call.
  have hfx' : ∀ d, Fixed b.m0 frameSize (gC [] [] resS (entry.envAt b.k (gE b) b.m0) d) :=
    fun d ↦ ⟨fun r ↦ (gC_low _ d (by cases r <;> decide)).trans (hA.fixed.regs r), hA.fixed.ret,
      hA.fixed.base⟩
  have e1 : s1 = ⟨s1.data, Kraken.label! startLabel⟩ := by
    obtain ⟨d, pc⟩ := s1
    exact congrArg _ hpc.1
  refine .done _ ⟨s1.data, e1, hat, hpre, fun r hr1 hr2 hr3 ↦ ⟨gC [] [] resS (entry.envAt b.k (gE b) b.m0) r.data, s1.data, hat, hk1, ?_⟩⟩
  refine At2.call_result (H' := NoH)
    (at_k he' himg rfl rfl rfl rfl hA) hm (Qc := StartPostK PR b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x) rfl (σ := []) (res := []) (resM := resS) (p := 6)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 48, 344), (2, 16, 32)]) (cp := [])
    (Rc := fun a ↦ Rc b b.σ₀ (fun _ ↦ False) s1.data a ∨ InRegions (startWrites tb) a) (B := started)
    (P' := QLeaves PR b tb x s1.data)
    (by heavy_decide) (hr1.trans hpc.2) hr2 hr3 ?_
  intro s2 hq
  obtain ⟨σ', hrp, hdf2, hout2, hpost, hlv⟩ := hq
  rw [hrdi, hrdx] at hrp hpost
  rw [hrdx] at hout2
  rw [hrdi] at hlv
  have hzero : ∀ o, (o = 16 ∨ o = 24) → WordAt (fun _ ↦ True) s2.data.dmem (at' b.outp o) 0 →
      word s2.data.dmem ((entry.envAt b.k (gE b) b.m0).base 2 + BitVec.ofNat 64 o) = 0#64 :=
    fun o _ hw ↦ by
      rw [hb2]
      have hmap : Mapped s2.data.dmem (b.outp + BitVec.ofNat 64 o) 8 := fun i hi ↦ by
        rw [hw.2.1 i (by simp [leBytes]; omega)]
        rfl
      rw [word_eq hmap, natAt_wordOf hw]
  refine ⟨callEff_k he' himg rfl rfl rfl hA hrp.1 hk1 hrsp1 (fun a h ↦ ?_),
    fun _ hcd ↦ (List.not_mem_nil hcd).elim, fresh2_none (by decide),
    fun _ hq ↦ (List.not_mem_nil hq).elim,
    by rw [show started.bounds = [alignFactAt 0 344 16] from rfl]; exact align344 he' rfl (hfx' _),
    fun a h ↦ .inl (covered_all (ex := exOf [] resS) (gC_gok _ _ _ _ _) (by heavy_decide)
      (h.elim id False.elim)),
    hdf2, hzero 16 (.inl rfl) hout2.1, hzero 24 (.inr rfl) hout2.2, σ', hrp, hpost, hlv⟩
  rcases h with h | h | h
  · refine .inl ⟨(0, 48, 344), by simp, b.base, frameSize + 8, hb0, ?_⟩
    unfold Ctx.res at h
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at h
    dsimp only
    constructor <;> omega
  · refine .inl ⟨(2, 16, 32), by simp, b.outp, 32, base2 rfl hA.fixed b.m0 _, ?_⟩
    unfold NoWrap at hnwo
    rw [at', inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at h
    dsimp only
    constructor <;> omega
  · exact .inr h

/-- **From the entry to what follows `start`'s return** (`hk`), with `start`'s contract in the form that has its continuation. -/
theorem entry_started_cont {Q : MachineState → Prop} {PR : ProgramRepr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartCont Q PR b tb x R)
    (hpath : addrOf hrkPathError ≠ 0) (hh : HoleUnmapped b.m0.dmem) (hrnd : RandomStatics b.m0.dmem)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hout : ∀ q, InRegions (gPowBlocks b.m0.dmem) q → ¬ InRange b.outp 32 q)
    -- what follows `start`'s return
    (hk : ∀ st, (∃ g m1, AtStart b m1 ∧ KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem ∧
      At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR b tb x m1) g st (rtRel b.σ₀.own)) → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨b.m0, Host.addrOf b.k⟩ :=
  (to_start he himg hp hpath hh hrnd hstk hout).bind fun _ ⟨m, e, hat, hpre, h⟩ ↦ e ▸ hstart m hat hpre fun r h1 h2 h3 ↦ hk r (h r h1 h2 h3)

/-- **From the entry to `start`'s return**: the cut after the call, with what `start` left since the call's state `m1`
(`QLeaves`); or a stop of `start`. `hpath` to
`hout`: what `startPreK_entry` asks beside the image. -/
theorem entry_started {S : MachineState → Prop} {PR : ProgramRepr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartEnds S PR b tb x R)
    (hpath : addrOf hrkPathError ≠ 0) (hh : HoleUnmapped b.m0.dmem) (hrnd : RandomStatics b.m0.dmem)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hout : ∀ q, InRegions (gPowBlocks b.m0.dmem) q → ¬ InRange b.outp 32 q) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g m1, AtStart b m1 ∧ KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem ∧
      At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR b tb x m1) g st (rtRel b.σ₀.own)) ∨
        S st) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine entry_started_cont he himg hp (fun m hat hpre hk ↦ (hstart m hat hpre).bind fun r h ↦ ?_) hpath hh hrnd hstk hout fun _ h ↦ .done _ (.inl h)
  exact h.elim (fun h ↦ hk r h.1 h.2.1 h.2.2) fun h ↦ .done _ (.inr h)

/-! ## The entry restarted at `start`'s return -/

/-- A byte of the entry's stack object or of the output's struct. -/
def EntryObj (b : ProverX64V3Clmul.Shim.Ctx) (q : BitVec 64) : Prop :=
  InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q ∨ InRange b.outp 32 q

/-- **`start`'s call, and the memory `d` of the restarted entry**: `m1` is the call's state, `m` the return's with the
runtime at `σ'`, `L` the blocks that the call made for its caller. `d` is the return's memory without `L`, but for the
entry's own objects, which are as at the entry. -/
structure Restart (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (σ' : RtState) (L : List HeapBlock)
    (m1 m : MachineData) (d : DataMem) :
    Prop where
  call : AtStart b m1
  kept : KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem
  post : RtPostW b.rt b.S b.σ₀ σ' (fun p ↦ InRange b.res 296 p ∨ InRange (at' b.outp 16) 16 p ∨
    InRegions (startWrites tb) p) m1 m
  leaves : StartLeaves b.S tb b.σ₀ σ' b.res m1 m
  blocks : ∀ c ∈ L, c ∈ σ'.live ∧ ∀ i < c.2, b.σ₀.own (c.1 + BitVec.ofNat 64 i) ∨
    (m1.dmem.get? (c.1 + BitVec.ofNat 64 i)).isNone
  tables : ∀ c ∈ gPowBlocks m.dmem, c ∉ L
  entry : ∀ q, EntryObj b q → d.get? q = b.m0.dmem.get? q
  gone : ∀ q, ¬ EntryObj b q → InRegions L q → (d.get? q).isNone
  rest : ∀ q, ¬ EntryObj b q → ¬ InRegions L q → d.get? q = m.dmem.get? q

omit [Host] in
theorem none_some {o : Option UInt8} (h : o.isNone) (h' : o.isSome) : False := by
  rw [Option.isNone_iff_eq_none.mp h] at h'
  cases h'

namespace Restart

variable {σ' : RtState} {L : List HeapBlock} {m1 m : MachineData} {d : DataMem} {c : HeapBlock}

theorem obj (he : EntryBase b x R) (hq : EntryObj b q) : (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q :=
  obj_byte he (hq.imp_right .inl)

/-- A byte that was the program's at the entry is so at the call and at the return. -/
theorem old (Z : Restart b tb σ' L m1 m d) (h1 : (b.m0.dmem.get? q).isSome) (h2 : ¬ b.σ₀.own q) :
    (m1.dmem.get? q).isSome ∧ (m.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InRegions L q := by
  have h3 := Z.kept.getRt h2 h1
  refine ⟨h3, Z.post.1.1.2 q (fun h ↦ h.elim h2 id) h3, fun h ↦ (Z.post.2 q h).elim h2 fun h ↦ none_some h h3, ?_⟩
  rintro ⟨c, hc, hx⟩
  obtain ⟨i, hi, rfl⟩ := range_offset hx
  exact ((Z.blocks c hc).2 i hi).elim h2 fun h ↦ none_some h h3

/-- Such a byte has its value at the return, but on the entry's objects and in what `start` writes. -/
theorem old_same (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R) (h1 : (b.m0.dmem.get? q).isSome)
    (h2 : ¬ b.σ₀.own q) (h3 : ¬ EntryObj b q) (h4 : ¬ InRegions (startWrites tb) q) :
    m.dmem.get? q = b.m0.dmem.get? q := by
  refine (Z.post.1.2.2.2.1 q ?_).trans (Z.call.same q fun h ↦ h3 (.inl h))
  rintro (h | h | (h | h | h) | h)
  · exact h2 h
  · unfold scratch at h
    rw [Z.call.rsp] at h
    exact h3 (.inl (Nat.lt_of_lt_of_le h (by omega)))
  · exact h3 (.inl (stack_of_frame he (o := 48) (n := 296) (by unfold frameSize; omega) h))
  · obtain ⟨i, hi, rfl⟩ := range_offset h
    rw [at', ProverAsm.Runtime.add_ofNat_add] at h3
    exact h3 (.inr (inRange_offset (by omega)))
  · exact h4 h
  · exact none_some h (Z.old h1 h2).1

/-- **The output's buffer is at `start`'s return as at the entry.** -/
theorem buf_same (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) :
    b.SameBuf b.m0 m := fun q hq ↦ by
  have hob := obj_byte he (.inr (.inr hq))
  refine Z.old_same he hob.1 hob.2 (fun h ↦ ?_) fun h ↦ (writes_facts himg h).2.2.2.2 (.inr (.inr (.inl (by rw [Nat.one_mul]; exact hq))))
  have hp := he.apart
  have hnw := he.noWrap
  simp only [Ctx.objs, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hp hnw
  obtain ⟨⟨-, -, -, hSB⟩, ⟨-, -, -⟩, ⟨-, hOB⟩, -, -⟩ := hp
  obtain ⟨hnS, -, hnO, -, hnB⟩ := hnw
  exact h.elim (fun h ↦ Fragment.not_apart hnS hnB h hq hSB) fun h ↦ Fragment.not_apart hnO hnB h hq hOB

/-- A byte of a block that is new since the entry was the runtime's or not data memory. -/
theorem new_byte (Z : Restart b tb σ' L m1 m d) (hc : c ∈ σ'.live) (hn : c ∉ b.σ₀.live) (hq : InRange c.1 c.2 q) :
    b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone := by
  by_cases h2 : b.σ₀.own q
  · exact .inl h2
  refine .inr (Option.isNone_iff_eq_none.mpr (Classical.byContradiction fun h ↦ ?_))
  have h1 : (b.m0.dmem.get? q).isSome := Option.isSome_iff_ne_none.mpr h
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  exact ((Z.leaves.2.1 c hc).resolve_left hn i hi).elim h2 fun h ↦ none_some h (Z.old h1 h2).1

/-- A byte of `L` is none of the entry's objects, so it is not in the restarted memory. -/
theorem gone' (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R) (hq : InRegions L q) : (d.get? q).isNone :=
  Z.gone q (fun h ↦ (Z.old (obj he h).1 (obj he h).2).2.2.2 hq) hq

theorem live_old (Z : Restart b tb σ' L m1 m d) (hla : LiveApart b.σ₀ b.m0.dmem)
    (hc : c ∈ b.σ₀.live) : c ∈ (σ'.without L).live := by
  refine mem_without.mpr ⟨Z.leaves.1 c hc, fun h ↦ ?_⟩
  have h0 : 0 < c.2 := (hla.2.2 c hc).2.2.2.2.1
  exact ((Z.blocks c h).2 0 h0).elim (hla.1 c hc 0 h0) fun hn ↦
    none_some hn (Z.kept.getRt (hla.1 c hc 0 h0) ((hla.2.2 c hc).1 0 h0))

/-- **What the call left of the program's memory**, from the entry to the restarted entry. -/
theorem step (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R)
    (hla : LiveApart b.σ₀ b.m0.dmem) : StartStep tb b.σ₀ (σ'.without L) b.m0.dmem d where
  keep q h1 h2 := by
    refine ⟨?_, (Z.old h1 h2).2.2.1⟩
    by_cases h3 : EntryObj b q
    · rwa [Z.entry q h3]
    · rw [Z.rest q h3 (Z.old h1 h2).2.2.2]
      exact (Z.old h1 h2).2.1
  same q h1 h2 h4 := by
    by_cases h3 : EntryObj b q
    · exact Z.entry q h3
    · exact (Z.rest q h3 (Z.old h1 h2).2.2.2).trans (Z.old_same he h1 h2 h3 h4)
  live c hc := Z.live_old hla hc
  new c hc := (Classical.em (c ∈ b.σ₀.live)).imp id fun hn q hq ↦ Z.new_byte (mem_without.mp hc).1 hn hq
  apart := by
    obtain ⟨h1, h2, h3⟩ := Z.post.1.2.2.1
    refine ⟨fun c hc ↦ h1 c (mem_without.mp hc).1, by classical exact h2.filter _, fun c hc ↦ ?_⟩
    obtain ⟨hc, hcL⟩ := mem_without.mp hc
    refine ⟨fun i hi ↦ ?_, (h3 c hc).2⟩
    have hx : InRange c.1 c.2 (c.1 + BitVec.ofNat 64 i) := inRange_offset hi
    by_cases h4 : EntryObj b (c.1 + BitVec.ofNat 64 i)
    · rw [Z.entry _ h4]
      exact (obj he h4).1
    · rw [Z.rest _ h4]
      · exact (h3 c hc).1 i hi
      · rintro ⟨c', hc', hx'⟩
        exact hcL (live_eq Z.post.1.2.2.1 hc (Z.blocks c' hc').1 hx hx' ▸ hc')
  threads := Z.post.1.2.2.2.2.2.2

/-- The entry's fixed bytes: those that were the program's and that `start` does not write. -/
theorem fix (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R)
    (hla : LiveApart b.σ₀ b.m0.dmem) (h1 : (b.m0.dmem.get? q).isSome) (h2 : ¬ b.σ₀.own q)
    (h3 : ¬ InRegions (startWrites tb) q) : d.get? q = b.m0.dmem.get? q := (Z.step he hla).same q h1 h2 h3

/-- The return's value of what `start` writes. -/
theorem written (Z : Restart b tb σ' L m1 m d)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hq : InRegions (startWrites tb) q) : d.get? q = m.dmem.get? q := by
  obtain ⟨h1, h2, -, -, h5⟩ := writes_facts himg hq
  exact Z.rest q (fun h ↦ h5 (h.elim (fun h ↦ .inr (.inr (.inr (stack_call.mp h)))) fun h ↦ .inr (.inl h)))
    (Z.old h1 h2).2.2.2

/-- **The entry's hypotheses at the restarted entry.** -/
theorem base (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hla : LiveApart b.σ₀ b.m0.dmem) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome) :
    EntryBase (b.restart d (σ'.without L)) x R := by
  have S := Z.step he hla
  have hfix := fun q h1 h2 h3 ↦ Z.fix (q := q) he hla h1 h2 h3
  have offW : ∀ {q}, InRegions proveImageAll.fixed q ∨ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q →
      ¬ InRegions (startWrites tb) q := fun h hw ↦
    have hf := (writes_facts himg hw).2.2.2
    h.elim hf.1 hf.2
  have hKp : ∀ {a : BitVec 64} {n : Nat}, (∀ q, InRange a n q → (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q) →
      ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ (σ'.without L).own (a + BitVec.ofNat 64 i) := fun h i hi ↦
    S.keep _ (h _ (inRange_offset hi)).1 (h _ (inRange_offset hi)).2
  have jt : ∀ q, InRange b.jt 20 q → (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q ∧ d.get? q = b.m0.dmem.get? q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    obtain ⟨h1, h2, -⟩ := held_jt he hi
    refine ⟨h1, h2, hfix _ h1 h2 fun hw ↦ ?_⟩
    exact writes_off_base he himg hw (b.jt, 20) (by simp [Ctx.baseRegions]) hq
  have hj : ∀ q, InRange b.hjt 64 q → (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q ∧ d.get? q = b.m0.dmem.get? q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    refine ⟨he.hintsJt.1 i hi, he.hintsJtOwn i hi, hfix _ (he.hintsJt.1 i hi) (he.hintsJtOwn i hi) (offW (.inl ?_))⟩
    exact ⟨_, startRo_fixed (b.hjt, 64) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)), hq⟩
  have hR : ∀ p, R p → (b.m0.dmem.get? p).isSome ∧ ¬ b.σ₀.own p := fun p hp ↦ ⟨hRm p hp, (he.areas p hp).2.2.2⟩
  have hout : ∀ i < 32, (b.m0.dmem.get? (b.outp + BitVec.ofNat 64 i)).isSome := fun i hi ↦ (held_outp he hi).1
  have hkept : ∀ {q}, (b.m0.dmem.get? q).isSome → ¬ b.σ₀.own q → (d.get? q).isSome := fun h1 h2 ↦ (S.keep _ h1 h2).1
  refine {
    input := InputAt.congr he.input fun p hp ↦ hfix p (hR p hp).1 (hR p hp).2 (offW (.inr (.inl hp)))
    output := ?_
    stack := ⟨he.stack.1, he.stack.2.1, fun i hi ↦ ?_⟩
    align := he.align
    df := he.df
    jt := ?_
    noWrap := he.noWrap
    apart := he.apart
    notOwn := ?_
    gotApart := he.gotApart
    hintsJt := hintsJtAt_congr he.hintsJt fun i hi ↦ (hj _ (inRange_offset hi)).2.2
    hintsJtApart := he.hintsJtApart
    hintsJtOwn := fun i hi ↦ (S.keep _ (hj _ (inRange_offset hi)).1 (hj _ (inRange_offset hi)).2.1).2
    hintsJtGot := he.hintsJtGot
    areas := fun p hp ↦
      have ⟨h1, h2, h3, h4⟩ := he.areas p hp
      ⟨h1, h2, h3, (S.keep p (hRm p hp) h4).2⟩
    got := ?_
    gotStack := he.gotStack }
  · obtain ⟨h1, h2, h3, h4, h5⟩ := he.output
    have hs : ∀ i < 32, d.get? (b.outp + BitVec.ofNat 64 i) = b.m0.dmem.get? (b.outp + BitVec.ofNat 64 i) :=
      fun i hi ↦ Z.entry _ (.inr (inRange_offset hi))
    refine ⟨h1, h2, ⟨h3.1, fun i hi ↦ ⟨(h3.2 i hi).1, fun j hj ↦ ?_, (h3.2 i hi).2.2⟩⟩, fun i hi ↦ ?_, fun hc ↦ ?_⟩
    · have hi2 : i < 2 := by simpa using hi
      have hj8 : j < 8 := by simpa [leBytes] using hj
      have := (h3.2 i hi).2.1 j hj
      rw [at', ProverAsm.Runtime.add_ofNat_add] at this ⊢
      exact (hs _ (by omega)).trans this
    · have := h4 i hi
      rw [at', ProverAsm.Runtime.add_ofNat_add] at this ⊢
      exact (congrArg Option.isSome (hs _ (by omega))).trans this
    · obtain ⟨b1, b2, b3, b4⟩ := h5 hc
      refine ⟨b1, b2, fun i hi ↦ ?_, b4⟩
      have hx : InRange b.buf b.cap (b.buf + BitVec.ofNat 64 i) := inRange_offset (by rwa [Nat.one_mul] at hi)
      exact hkept (obj_byte he (.inr (.inr hx))).1 (obj_byte he (.inr (.inr hx))).2
  · have h := he.stack.2.2 i hi
    have hx : InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)
        (rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) + BitVec.ofNat 64 i) :=
      stack_call.mpr (inRange_offset (show i < frameSize + b.S + 8 from hi))
    exact (congrArg Option.isSome (Z.entry _ (.inl hx))).trans h
  · obtain ⟨h1, h2, h3⟩ := he.jt
    refine ⟨fun i hi ↦ (congrArg Option.isSome (jt _ (inRange_offset hi)).2.2).trans (h1 i hi), h2, fun j hj ↦ ?_⟩
    obtain ⟨v, hv, e⟩ := h3 j hj
    refine ⟨v, fun i hi ↦ ?_, e⟩
    have hi4 : i < 4 := by simpa using hi
    have := hv i hi
    rw [ProverAsm.Runtime.add_ofNat_add] at this ⊢
    exact (jt _ (inRange_offset (by omega))).2.2.trans this
  · intro o ho i hi
    have hx : InRange o.1 o.2 (o.1 + BitVec.ofNat 64 i) := inRange_offset hi
    refine (S.keep _ ?_ (he.notOwn o ho i hi)).2
    simp only [Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · exact (obj_byte he (.inl hx)).1
    · exact (inp_area he hi).2
    · exact (obj_byte he (.inr (.inl hx))).1
    · exact (jt _ hx).1
    · exact (obj_byte he (.inr (.inr hx))).1
  · obtain ⟨h1, h2, h3⟩ := he.got
    have g : ∀ l ∈ runtimeSyms, ∀ i < 8, d.get? (gotAddr l + BitVec.ofNat 64 i) =
        b.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦
      hfix _ ((h1 l hl).1.1 i hi) ((h1 l hl).2.2 i hi) fun hw ↦ (writes_facts himg hw).2.2.1 l hl i hi (by
        unfold InRange
        rw [BitVec.sub_self]
        decide)
    refine ⟨fun l hl ↦ ⟨(h1 l hl).1.of_agree (g l hl), (h1 l hl).2.1, fun i hi ↦
      (S.keep _ ((h1 l hl).1.1 i hi) ((h1 l hl).2.2 i hi)).2⟩, fun c hc ↦ ?_, h3⟩
    exact Z.post.1.2.2.2.2.2.1.2.1 c (mem_without.mp hc).1

end Restart

/-! ## The restart at the cut after the call -/

/-- **The blocks that a success of `start` makes for its caller**, or none after a failure: they are new, and none is a
buffer of `TABLES`; and `StartPost` holds from any state where they are not data memory. -/
theorem post_blocks {PR : ProgramRepr} {outp res : BitVec 64} {S : Nat} {σ σ' : RtState} {m1 m : MachineData}
    (hp : StartPost PR x outp res σ m1 σ' m.dmem) (hl : StartLeaves S tb σ σ' res m1 m) :
    ∃ L : List HeapBlock, (∀ c ∈ L, c ∈ σ'.live ∧ ∀ i < c.2, σ.own (c.1 + BitVec.ofNat 64 i) ∨
        (m1.dmem.get? (c.1 + BitVec.ofNat 64 i)).isNone) ∧ (∀ c ∈ gPowBlocks m.dmem, c ∉ L) ∧
      ∀ (σ1 : RtState) (m2 : MachineData), (∀ c ∈ L, ∀ i < c.2, (m2.dmem.get? (c.1 + BitVec.ofNat 64 i)).isNone) →
        StartPost PR x outp res σ1 m2 σ' m.dmem := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h7⟩ := hp
  rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
    (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨p, o'⟩
  · simp only [hs] at h7
    refine ⟨[], fun _ h ↦ (by cases h), fun _ _ h ↦ (by cases h), fun σ1 m2 _ ↦
      ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩⟩
    simp only [hs]
    exact h7
  · simp only [hs] at h7
    obtain ⟨e1, p', bl, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := h7
    have hbl : bl = programBlocks m.dmem res := e3.2.2
    refine ⟨startBlocks m.dmem res, fun c hc ↦ ?_, (hl.2.2.2.1 e1).2, fun σ1 m2 hg ↦
      ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩⟩
    · have := e12 c (by rw [hbl]; exact hc)
      exact ⟨this.2.1, this.2.2⟩
    · simp only [hs]
      refine ⟨e1, p', bl, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, fun c hc ↦ ?_⟩
      have := e12 c hc
      exact ⟨this.1, this.2.1, fun i hi ↦ .inr (hg c (by rw [hbl] at hc; exact hc) i hi)⟩

/-- `TABLES` with the runtime in a state with the same memory, where its buffers are live. -/
theorem tables_live {σ σ1 : RtState} {d : DataMem} (h : GPowTablesAt σ d) (ho : ∀ q, σ1.own q → σ.own q)
    (hb : ∀ c ∈ gPowBlocks d, c ∈ σ1.live) : GPowTablesAt σ1 d := by
  obtain ⟨hown, hmap, hnw, hal, hst⟩ := h
  refine ⟨fun i hi hx ↦ hown i hi (ho _ hx), hmap, hnw, hal, hst.imp id fun ⟨h0, hv⟩ ↦ ⟨h0, fun k hk2 ↦ ?_⟩⟩
  obtain ⟨buf, cap, hc, hp, hl, hle, -, hks⟩ := hv k hk2
  refine ⟨buf, cap, hc, hp, hl, hle, hb _ ?_, hks⟩
  have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
  have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
  rw [gPowBlocks_built h0.2]
  refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk2, Prod.ext ?_ ?_⟩
  · exact (congrArg (BitVec.ofNat 64) e1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  · exact congrArg (8 * ·) e2

namespace Restart

variable {σ' : RtState} {L : List HeapBlock} {m1 : MachineData} {d : DataMem} {c : HeapBlock}

/-- The hole is unmapped at the return and in the restarted entry. -/
theorem hole {m : MachineData} (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R) (hh : HoleUnmapped b.m0.dmem) :
    HoleUnmapped m.dmem ∧ HoleUnmapped d := by
  have ho : ∀ {q}, InHole q → ¬ EntryObj b q := fun hq h ↦ none_some (hh _ hq) (obj he h).1
  have h1 : HoleUnmapped m.dmem := fun q hq ↦ by
    refine Z.leaves.2.2.2.2.2.2 q hq ?_
    rw [Z.call.same q fun h ↦ ho hq (.inl h)]
    exact hh q hq
  refine ⟨h1, fun q hq ↦ ?_⟩
  by_cases h2 : InRegions L q
  · exact Z.gone q (ho hq) h2
  · rw [Z.rest q (ho hq) h2]
    exact h1 q hq

/-- **The cut after the call, at the restarted entry**, for a set `H` held there. -/
theorem cut {PR : ProgramRepr} {st : MachineState} {g : Nat → BitVec 64} {H : HoldSet}
    {Q : List HeapBlock → Prop} (Z : Restart b tb σ' L m1 st.data d) (he : EntryBase b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hla : LiveApart b.σ₀ b.m0.dmem) (hh : HoleUnmapped b.m0.dmem)
    (hA : At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR b tb x m1) g st (rtRel b.σ₀.own))
    (hpost : ∀ (σ1 : RtState) (m2 : MachineData), (∀ c ∈ L, ∀ i < c.2,
    (m2.dmem.get? (c.1 + BitVec.ofNat 64 i)).isNone) →
      StartPost PR x b.outp b.res σ1 m2 σ' st.data.dmem)
    (K : HoldEntry (b.restart d (σ'.without L)) H R) (hQ : Q σ'.live) :
    At2 (b.restart d (σ'.without L)).k (b.restart d (σ'.without L)).m0 frameSize (b.restart d (σ'.without L)).Out NoH
      started (QStartedLive PR (b.restart d (σ'.without L)) H Q x) g st (rtRel (b.restart d (σ'.without L)).σ₀.own) :=
        by
  have S := Z.step he hla
  have hret : ∀ i < 8, d.get? (rspOf b.m0 + BitVec.ofNat 64 i) = b.m0.dmem.get? (rspOf b.m0 + BitVec.ofNat 64 i) := by
    intro i hi
    refine Z.entry _ (.inl (stack_of_frame he (o := frameSize) (n := 8) (by omega) ?_))
    rw [show b.base + BitVec.ofNat 64 frameSize = rspOf b.m0 by unfold Ctx.base; exact BitVec.sub_add_cancel _ _]
    exact inRange_offset hi
  have hhole := (Z.hole he hh).1
  have hlive := Z.post.1.2.2.1
  refine {
    pc := hA.pc
    fixed := ⟨hA.fixed.regs, hA.fixed.ret.trans ?_, hA.fixed.base⟩
    wf := hA.wf
    m := hA.m
    kept := ?_
    frame := fun q hq ↦ ?_
    outer := fun r a n hr hn i hi ho ↦ ?_
    born := fun r hr ↦ by cases hr
    p := ?_ }
  · show word b.m0.dmem (rspOf b.m0) = word d (rspOf b.m0)
    unfold word
    rw [ProverAsm.Runtime.LibcWitness.loadInt_congr hret]
  · refine KeptOff.rel fun q h1 h2 ↦ ?_
    have h1 : ¬ σ'.own q := h1
    have h2 : (d.get? q).isSome := h2
    by_cases h3 : EntryObj b q
    · exact (Z.old (obj he h3).1 (obj he h3).2).2.1
    by_cases h4 : InRegions L q
    · exact (none_some (Z.gone q h3 h4) h2).elim
    · rwa [Z.rest q h3 h4] at h2
  · by_cases h3 : EntryObj b q
    · refine (hA.frame q ?_).trans (Z.entry q h3).symm
      rintro (h | h | (h | h) | h)
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · rcases h with h | h | h
        · exact (obj he h3).2 h
        · exact hq (.inr (.inr (.inl (.inr (.inl h)))))
        · exact hq (.inr (.inr (.inl (.inr (.inr h)))))
      · exact (writes_facts himg h).2.2.2.2 (h3.elim (fun h ↦ .inr (.inr (.inr (stack_call.mp h)))) fun h ↦
          .inr (.inl h))
      · exact none_some h (obj he h3).1
    · by_cases h4 : InRegions L q
      · exact (hq (.inr (.inr (.inr (Z.gone q h3 h4))))).elim
      · exact (Z.rest q h3 h4).symm
  · have h6 : r < 6 := base_index (A := started) rfl hr
    have hd := held_base he rfl rfl hA h6 hr hi
    rcases ho with h | h
    · exact (Z.old hd.1 hd.2.1).2.2.1 h
    · exact hA.outer r a n hr hn i hi (.inl (.inr h))
  · obtain ⟨p1, p2, p3, -⟩ := hA.p
    refine ⟨p1, p2, p3, { σ' with own := fun _ ↦ False }, { m1 with dmem := d }, σ', fun _ h ↦ h.elim,
      KeptOff.rel fun _ _ h ↦ h, ⟨Z.post.1.2.1, hlive, Z.post.1.2.2.2.2.2.1, fun _ h ↦ .inl h⟩,
        hpost _ _ fun c hc i hi ↦
        Z.gone' he ⟨c, hc, inRange_offset hi⟩, ⟨⟨fun l hl ↦ (mem_without.mp (K.held.hid l hl).1).1,
          fun l hl hL i hi hq ↦ ?_,
          K.held.threads⟩, hQ⟩, fun q _ hq ↦ hhole q hq⟩
    have hm := (hlive.2.2 l hl).1 i hi
    have hn : ¬ InHole (l.1 + BitVec.ofNat 64 i) := fun h ↦ none_some (hhole _ h) hm
    by_cases hc : l ∈ L
    · have h1 := K.held.mapped _ hq hn
      rw [K.mem] at h1
      exact none_some (Z.gone' he ⟨l, hc, inRange_offset hi⟩) h1
    · exact K.held.vis l (mem_without.mpr ⟨hl, hc⟩) hL i hi hq

/-- **An end of the restarted entry is one of the entry**, where also `startWrites` has changed. -/
theorem final {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {m : MachineData} {st : MachineState}
    (Z : Restart b tb σ' L m1 m d) (he : EntryBase b x R)
    (hla : LiveApart b.σ₀ b.m0.dmem) (h : EntryReturn C (b.restart d (σ'.without L)) x st) : ReturnK C b tb x st := by
  have S := Z.step he hla
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.trans ?_, h2, ⟨h3.1, fun q hq hm ↦ ?_⟩, h4, h5, fun q hq ↦ ?_⟩
  · show retOf { b.m0 with dmem := d } = retOf b.m0
    refine ProverAsm.Runtime.LibcWitness.retOf_congr rfl fun q hq ↦ ?_
    refine Z.entry _ (.inl (stack_of_frame he (o := frameSize) (n := 8) (by omega) ?_))
    rwa [show b.base + BitVec.ofNat 64 frameSize = rspOf b.m0 by unfold Ctx.base; exact BitVec.sub_add_cancel _ _]
  · exact h3.2 q (S.keep q hm hq).2 (S.keep q hm hq).1
  · have hU : ¬ Unm b.m0 q := fun h ↦ hq (.inl (.inr (.inr (.inr h))))
    have hm : (b.m0.dmem.get? q).isSome := Option.isSome_iff_ne_none.mpr fun hn ↦
      hU (Option.isNone_iff_eq_none.mpr hn)
    have ho : ¬ b.σ₀.own q := fun h ↦ hq (.inl (.inr (.inr (.inl h))))
    refine (h6 q ?_).trans (S.same q hm ho fun h ↦ hq (.inr h))
    rintro (h | h | h | h)
    · exact hq (.inl (.inl h))
    · exact hq (.inl (.inr (.inl h)))
    · exact (S.keep q hm ho).2 h
    · exact none_some h (S.keep q hm ho).1

end Restart

/-! ## The run -/

omit [Host] in
/-- **Another start for the shared memory's state**: the relation to it is one of threads and of the pool. -/
theorem ready_since [Kraken.Labels] {cell : BitVec 64} {σs σ0 σ : RtState} {ms m0 : MachineData} {d : DataMem}
    {H : BitVec 64 → Prop} (h : (readyVocab tb cell off σ0 m0).Sh.At σ d H) (ht : ThreadsStep σs σ0 ms m0) :
    (readyVocab tb cell off σs ms).Sh.At σ d H := by
  obtain ⟨H₁, H₂, ⟨h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨H₁, H₂, ⟨h1, h2, h3, h4.1.trans ht.1, fun hu ↦
    have ⟨⟨a1, a2⟩, a3⟩ := ht.2 hu
    have ⟨⟨b1, b2⟩, b3⟩ := h4.2 a3
    ⟨⟨b1.trans a1, b2.trans a2⟩, b3⟩⟩, h5⟩

omit [Host] in
/-- `TABLES`' 56 bytes are the first of `startWrites`. -/
theorem tables_written [Kraken.Labels] {i : Nat} (hi : i < 56) :
    InRegions (startWrites tb) (addrOf gPowTablesLabel + BitVec.ofNat 64 i) :=
  ⟨_, List.mem_cons_self, inRange_offset hi⟩

/-- **The entry restarted at `start`'s return** `m`, with the runtime at `σ'`, in the memory `d` without the blocks `L` that the call made for its caller (`Restart`): the entry's
hypotheses, the image, the ready state with the buffers of `TABLES` there, and that its shared memory is off the call's objects. `blocks`: it has no byte of another block of the
caller's than before. `words`: the count of the threads and the pool, once set, stay. `post`: `start`'s result, from any state without `L`. -/
structure Restarted (PR : ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (x : Input) (R M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (σ' : RtState) (m1 m : MachineData) (L : List HeapBlock) (d : DataMem) : Prop where
  at_ : Restart b tb σ' L m1 m d
  post : ∀ (σ1 : RtState) (m2 : MachineData), (∀ c ∈ L, ∀ i < c.2, (m2.dmem.get? (c.1 + BitVec.ofNat 64 i)).isNone) → StartPost PR x b.outp b.res σ1 m2 σ' m.dmem
  step : StartStep tb b.σ₀ (σ'.without L) b.m0.dmem d
  tables : ∀ i < 56, d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = m.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i)
  base : EntryBase (b.restart d (σ'.without L)) x R
  image : CallImage proveImageAll (σ'.without L) tb off (frameSize + b.S) 1 R b.buf b.cap { b.m0 with dmem := d }
  ready : ReadyCall (σ'.without L) tb cell off (withTables M d) t d
  safe : MemSafe proveImageAll (σ'.without L) (withTables M d)
  mapped : ∀ p, withTables M d p → (d.get? p).isSome
  apart : ∀ q, HeldMem (σ'.without L) (sharedMem tb (withTables M d) t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q
  hole : HoleUnmapped d
  blocks : ∀ c ∈ b.σ₀.live, ¬ Meets (sharedMem tb M t) c → ¬ Meets (sharedMem tb (withTables M d) t) c
  words : WordsStay b.m0.dmem d

/-- **At `start`'s return** in the run of Prove from its entry `b`: the cut after the call, with what `start` left since the call's state `m1` (`QLeaves`: `StartPost` for the
representation `PR`, and what `start` wrote). -/
@[expose] def StartReturned (PR : ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : Input) (st : MachineState) : Prop :=
  ∃ g m1, AtStart b m1 ∧ KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem ∧ At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR b tb x m1) g st (rtRel b.σ₀.own)

/-- **The entry restarted at `start`'s return, at the call of `cpu::prove`** with the runtime at `σ`: `Restarted`; the shared memory and the live blocks that have a byte of it are those of the
restarted entry; each live block is one of its, or new; the count of the threads and the pool, once set at Prove's entry, are there (`WordsStay`); and Prove's frame there (`CallFrame`). -/
@[expose] def CallRestart (PR : ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (x : Input) (R M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr)
    (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (st : MachineState) : Prop :=
  ∃ (σ' : RtState) (m1 m : MachineData) (L : List HeapBlock) (d : DataMem), Restarted PR b tb cell off x R M t σ' m1 m L d ∧ withTables M st.data.dmem = withTables M d ∧
    (∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) ∧ NewOrOld (b.restart d (σ'.without L)) σ.live ∧ WordsStay b.m0.dmem st.data.dmem ∧
    CallFrame PR (b.restart d (σ'.without L)) x σ program bl st

/-- **`start` leaves the count of the threads and the pool alone.** -/
theorem start_words {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ1 : RtState} {d : DataMem}
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hla : LiveApart b.σ₀ b.m0.dmem) (S : StartStep tb b.σ₀ σ1 b.m0.dmem d) : WordsStay b.m0.dmem d := by
  have stat : ∀ l : Label × Nat, l ∈ readyStatics → (Obj.static l).In proveImageAll → Obj.static l ∉ writtenObjs → ∀ q, InRange (addrOf l.1) l.2 q → d.get? q = b.m0.dmem.get? q := fun l h1 h2 h3 q hq ↦ by
    obtain ⟨⟨k1, k2, -⟩, -⟩ := writable_facts himg (stat_image (stat_ready h1 hq))
    exact S.same _ k1 k2 (off_written himg (a := .static l) h2 h3 hq)
  refine WorkersStay.words (fun T p wp h2 hT hp ↦ hp.2.2.of_agree fun i hi ↦ ?_) (fun _ ↦ stat (topologyLabel, 24) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    fun _ _ ↦ stat (poolLabel, 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T', p', wp', sc, -, -, hr, -, -⟩ := hr.pool.resolve_left fun hc ↦ hp.not_uninit hc.once
  obtain rfl := topologyAt_unique hT hr.1.1
  obtain ⟨rfl, rfl⟩ := hp.eq hr h2
  have hl := (hr.1.2.2.2.2.2.2.1 h2).1
  have hb : poolWorkers + i < poolBytes := by unfold poolWorkers poolBytes; omega
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact S.same _ ((hla.2.2 _ hl).1 _ hb) (hla.1 _ hl _ hb) fun hw ↦ writes_live himg hw _ hl (inRange_offset hb)

/-- **`Restarted` from what `start`'s call says.** The premises are those of `prove_to_cpu_prove_in`. -/
theorem restarted {PR : ProgramRepr} {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ' : RtState} {m1 m : MachineData}
    (he' : EntryBase b x R) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M) (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome) (hla : LiveApart b.σ₀ b.m0.dmem)
    (hat : AtStart b m1) (hk1 : KeptRel (rtRel b.σ₀.own) b.m0.dmem m1.dmem)
    (hpost : RtPostW b.rt b.S b.σ₀ σ' (fun p ↦ InRange b.res 296 p ∨ InRange (at' b.outp 16) 16 p ∨ InRegions (startWrites tb) p) m1 m)
    (hsp : StartPost PR x b.outp b.res b.σ₀ m1 σ' m.dmem) (hlv : StartLeaves b.S tb b.σ₀ σ' b.res m1 m) :
    ∃ L d, Restarted PR b tb cell off x R M t σ' m1 m L d := by
  obtain ⟨L, hL, hTL, hsp'⟩ := post_blocks hsp hlv
  obtain ⟨d, d1, d2, d3⟩ := exists_mem (EntryObj b) (InRegions L) b.m0.dmem m.dmem
  have Z : Restart b tb σ' L m1 m d := ⟨hat, hk1, hpost, hlv, hL, hTL, d1, d2, d3⟩
  have S := Z.step he' hla
  have hT56 : ∀ i < 56, d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦ Z.written himg (tables_written hi)
  have hgb : gPowBlocks d = gPowBlocks m.dmem := gPowBlocks_same hT56
  -- `TABLES`' word and buffers at the call are the entry's
  have hcallT : ∀ i < 56, m1.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      b.m0.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦ hat.same _ fun h ↦
    (writes_facts himg (tables_written hi)).2.2.2.2 (.inr (.inr (.inr (stack_call.mp h))))
  have hgb1 : gPowBlocks m1.dmem = gPowBlocks b.m0.dmem := gPowBlocks_same hcallT
  have word1 : ∀ v, ProverAsm.Runtime.WordAt b.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 v →
      ProverAsm.Runtime.WordAt m1.dmem (addrOf gPowTablesLabel + 48#64) 4 v := fun v hv ↦ hv.of_agree fun i hi ↦ by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact hcallT _ (by omega)
  have hsameT : ∀ {ds : List (BitVec 64 × Nat)}, ProverX64V3Clmul.Shim.AgreeOn m1.dmem m.dmem
      (ProgramNew.tablesRegion :: ds) → gPowBlocks m.dmem = gPowBlocks m1.dmem := fun h ↦
    gPowBlocks_same fun i hi ↦ h _ List.mem_cons_self i hi
  have hbuf : gPowBlocks d = gPowBlocks b.m0.dmem ∨ ∀ c ∈ gPowBlocks d, c ∉ b.σ₀.live := by
    rw [hgb, ← hgb1]
    obtain ⟨-, -, -, -, hst⟩ := hr.tables
    rcases hst with h3 | ⟨h0, -⟩
    · exact (hlv.2.2.1.2.2 (word1 3 h3)).imp hsameT fun h c hc ↦ (h.2 c hc).2.1
    · exact .inl (hsameT (hlv.2.2.1.2.1 (word1 0 h0)))
  have hbl : ∀ c ∈ gPowBlocks d, c ∈ (σ'.without L).live := fun c hc ↦ by
    rw [hgb] at hc
    exact mem_without.mpr ⟨ProverX64V3Clmul.Shim.ProgramNew.gPowBlocks_live hlv.2.2.1.1 hc, hTL c hc⟩
  -- a byte of the entry's objects is in no buffer
  have hcm : ∀ q, CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q → (b.m0.dmem.get? q).isSome ∧ ¬ b.σ₀.own q := by
    rintro q (hq | hq | hq | hq)
    · exact ⟨hRm q hq, (he'.areas q hq).2.2.2⟩
    · exact obj_byte he' (.inr (.inl hq))
    · exact obj_byte he' (.inr (.inr (by rwa [Nat.one_mul] at hq)))
    · exact obj_byte he' (.inl (stack_call.mpr hq))
  have hnew : ∀ {c q}, c ∈ (σ'.without L).live → InRange c.1 c.2 q → CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q →
      c ∈ b.σ₀.live := fun hc hx hq ↦ Classical.byContradiction fun hn ↦
    (Z.new_byte (mem_without.mp hc).1 hn hx).elim (hcm _ hq).2 fun h ↦ none_some h (hcm _ hq).1
  have hbM : ∀ {q}, InRegions (gPowBlocks b.m0.dmem) q → HeldMem b.σ₀ (sharedMem tb M t) q := fun hq ↦
    .inl (.inl (.inl (hr.tablesMem _ hq)))
  have hbc : ∀ q, InRegions (gPowBlocks d) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q := fun q hq hc ↦ by
    rcases hbuf with e | hn
    · rw [e] at hq
      exact hcall q (hbM hq) hc
    · obtain ⟨c, hc', hx⟩ := hq
      exact hn c hc' (hnew (hbl c hc') hx hc)
  have hT0 : GPowTablesAt σ' d := gPowTables_same hlv.2.2.1.1 hT56 fun q hq ↦ by
    rw [← hgb] at hq
    refine Z.rest q (fun h ↦ hbc q hq (h.elim (fun h ↦ .inr (.inr (.inr (stack_call.mp h)))) fun h ↦ .inr (.inl h)))
      fun ⟨c, hc, hx⟩ ↦ ?_
    obtain ⟨c', hc', hx'⟩ := hq
    have := EntryImage.live_eq hpost.1.2.2.1 (hL c hc).1 (mem_without.mp (hbl c' hc')).1 hx hx'
    exact (mem_without.mp (hbl c' hc')).2 (this ▸ hc)
  have hT1 : GPowTablesAt (σ'.without L) d := tables_live hT0 (fun _ h ↦ h) hbl
  have hrand : RandomStatics d := by
    have w : ∀ {l : Label × Nat}, (addrOf l.1, l.2) ∈ startWrites tb → ∀ i < l.2,
        d.get? (addrOf l.1 + BitVec.ofNat 64 i) = m.dmem.get? (addrOf l.1 + BitVec.ofNat 64 i) := fun hl i hi ↦
      Z.written himg ⟨_, hl, inRange_offset hi⟩
    have hw : ∀ r ∈ hrkWrites, r ∈ startWrites tb := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have e1 := w (l := (hrkAvail, 1)) (hw _ (by simp [hrkWrites, getrandomStatics, addrOf, hrkAvail]))
    have e2 := w (l := (hrkInsecure, 1)) (hw _ (by simp [hrkWrites, getrandomStatics, addrOf, hrkInsecure]))
    have e3 := w (l := (hrkDevice, 8)) (hw _ (by simp [hrkWrites, getrandomStatics, addrOf, hrkDevice]))
    obtain ⟨⟨a, ha, h1⟩, ⟨a', hb', h2⟩, h3⟩ := hlv.2.2.2.2.1
    exact ⟨⟨a, ha, h1.of_agree e1⟩, ⟨a', hb', h2.of_agree e2⟩, h3.imp
      (fun h ↦ h.of_agree fun i hi ↦ e3 i (Nat.lt_of_lt_of_le hi (by decide)))
      fun h ↦ h.of_agree fun i hi ↦ e3 i (Nat.lt_of_lt_of_le hi (by decide))⟩
  have he1 := Z.base he' himg hla hRm
  obtain ⟨hr1, hs1, hm1⟩ := ReadyCall.start himg hr hs hm hcw hkeys hla S hT1 hrand he1.got hbuf hbl
  -- the image
  have offW : ∀ {q}, InRegions proveImageAll.fixed q → ¬ InRegions (startWrites tb) q := fun h hw ↦
    (writes_facts himg hw).2.2.2.1 h
  have hfs : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → d.get? q = b.m0.dmem.get? q := fun r hr q hx ↦ by
    obtain ⟨h1, h2⟩ := himg.held.held r (List.mem_append_left _ hr)
    exact S.same q (BarFix.mapped h1 hx) (h2 q hx).1 (offW ⟨r, hr, hx⟩)
  have keep : ∀ r : BitVec 64 × Nat, (Mapped b.m0.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
      OffRun b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0 q) → Mapped d r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
        OffRun (σ'.without L) (frameSize + b.S) 1 R b.buf b.cap { b.m0 with dmem := d } q := fun r ⟨h1, h2⟩ ↦ by
    refine ⟨fun i hi ↦ (S.keep _ (h1 i hi) (h2 _ (inRange_offset hi)).1).1, fun q hx ↦
      ⟨(S.keep q (BarFix.mapped h1 hx) (h2 q hx).1).2, fun c hc hin ↦ ?_, (h2 q hx).2.2⟩⟩
    rcases S.new c hc with hc | hn
    · exact (h2 q hx).2.1 c hc hin
    · exact (hn q hin).elim (h2 q hx).1 fun h ↦ none_some h (BarFix.mapped h1 hx)
  have himg1 : CallImage proveImageAll (σ'.without L) tb off (frameSize + b.S) 1 R b.buf b.cap
      { b.m0 with dmem := d } := {
    link := himg.link
    file := himg.file.of_same hfs
    loader := himg.loader.of_same hfs
    held := {
      held := fun r hr ↦ keep r (himg.held.held r hr)
      cells := fun r hr ↦ keep r (himg.held.cells r hr)
      cellsNoWrap := himg.held.cellsNoWrap
      cellsGot := himg.held.cellsGot
      cellsOff := himg.held.cellsOff
      cellsApart := himg.held.cellsApart } }
  have hcall1 : ∀ q, HeldMem (σ'.without L) (sharedMem tb (withTables M d) t) q →
      ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q := by
    have hsplit : ∀ {p}, sharedMem tb (withTables M d) t p → sharedMem tb M t p ∨ InRegions (gPowBlocks d) p := by
      rintro p (((h | h) | h) | h)
      · exact .inl (.inl (.inl h))
      · exact .inr h
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
    rintro q (hq | ⟨c, hc, ⟨p, hp', hx'⟩, hx⟩) hcb
    · exact (hsplit hq).elim (fun h ↦ hcall q (.inl h) hcb) fun h ↦ hbc q h hcb
    · have hc0 := hnew hc hx hcb
      refine hcall q (.inr ⟨c, hc0, ⟨p, (hsplit hp').elim id fun h ↦ ?_, hx'⟩, hx⟩) hcb
      rcases hbuf with e | hn
      · rw [e] at h
        exact .inl (.inl (hr.tablesMem p h))
      · obtain ⟨c', hc', hy⟩ := h
        exact absurd hc0 (EntryImage.live_eq S.apart (hbl c' hc') hc hy hx' ▸ hn c' hc')
  refine ⟨L, d, Z, hsp', S, hT56, he1, himg1, hr1, hs1, hm1, hcall1, (Z.hole he' hh).2, fun c hc hn ⟨q, hq, hx⟩ ↦ ?_, start_words himg hr hla S⟩
  -- a new buffer of `TABLES` is none of the entry's blocks
  rcases hq with ((hq | hq) | hq) | hq
  · exact hn ⟨q, .inl (.inl hq), hx⟩
  · rcases hbuf with e | hbn
    · rw [e] at hq
      exact hn ⟨q, .inl (.inl (hr.tablesMem q hq)), hx⟩
    · obtain ⟨c', hc', hy⟩ := hq
      exact hbn c' hc' (EntryImage.live_eq S.apart (hbl c' hc') (S.live c hc) hy hx ▸ hc)
  · exact hn ⟨q, .inl (.inr hq), hx⟩
  · exact hn ⟨q, .inr hq, hx⟩

/-- **The caller's blocks at a state `m'` after the restart**, where they are live (`hl`), the entry's own code changed no other byte (`hcs`) and `TABLES`' buffers are those of the restart
(`hM`). -/
theorem Restarted.entryBlocks {PR : ProgramRepr} {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ' σ : RtState} {m1 m m' : MachineData}
    {L : List HeapBlock} {d : DataMem} (Z : Restarted PR b tb cell off x R M t σ' m1 m L d) (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hl : ∀ c ∈ b.σ₀.live, c ∈ σ.live) (hcs : CodeSame (b.restart d (σ'.without L)) m'.dmem) (hM : withTables M m'.dmem = withTables M d) :
    EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M m'.dmem) t) σ m' := fun c hc ↦ by
  have hla := he.rt.2.2.1
  refine ⟨hl c hc, fun hn ↦ hM ▸ Z.blocks c hc hn, fun q hq ho hb ↦ ?_⟩
  have hs : ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q := fun h ↦
    Fragment.not_apart (hla.2.2 c hc).2.1 (he.noWrap _ objs_stack) hq h (hstk c hc)
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  have h1 := (hla.2.2 c hc).1 i hi
  have h2 := hla.1 c hc i hi
  obtain ⟨h3, h4⟩ := Z.step.keep _ h1 h2
  exact (hcs _ h3 h4 hs ho hb).trans (Z.step.same _ h1 h2 fun h ↦ writes_live himg h c hc hq)

/-- **What the arrival at `cpu::prove`'s call from the restarted entry says of the call's own entry**: the program, the shared memory with the ready state as that entry left it, `TABLES` built, the
places of the arguments, the bytes `X`, the caller's own blocks (`EntryBlocks`), and the restart itself (`CallRestart`). `hw`: `TABLES` is built at `start`'s return. -/
theorem Restarted.called {PR : ProgramRepr} {cell : BitVec 64} {M X : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ' : RtState} {m1 m : MachineData} {L : List HeapBlock} {d : DataMem}
    {G : List HeapBlock → Prop} {st : MachineState} (ZR : Restarted PR b tb cell off x R M t σ' m1 m L d) (he : EntryHyp b x R)
    (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    (hR : ∀ p, R p → ¬ InHole p) (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hw : ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0)
    (h : AtCpuProve ((sharedHold (σ'.without L) (sharedMem tb (withTables M d) t) d).with X) (fun l ↦ OffFrame b l ∧ G l ∧ (∀ c ∈ b.σ₀.live, c ∈ l) ∧ NewOrOld (b.restart d (σ'.without L)) l)
      PR (b.restart d (σ'.without L)) x st) :
    st.pc = Kraken.label! cpuProveLabel ∧ ∃ σ program bl, G σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR b.rt b.S σ x program bl x.rho st.data ∧
      SharedCall PR tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
      ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧ AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data ∧
      EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data ∧ CallRestart PR b tb cell off x R M t σ program bl st := by
  have he' := he.toEntryBase
  obtain ⟨Z, hsp', S, hT56, he1, himg1, hr1, hs1, hm1, hcall1, hh1, -⟩ := id ZR
  have hV := readyVocab_entry himg1 hr1 hs1 hm1 S.apart he1.got hcw
  have K0 : HoldEntry (b.restart d (σ'.without L)) _ R := sharedHold_entry himg1 hV hh1 he1 S.apart hR hcall1
  obtain ⟨hX1, hXs⟩ := hX.restart S
  have hX1 : ExtraAt X tb (b.restart d (σ'.without L)).σ₀ (frameSize + (b.restart d (σ'.without L)).S) 1 R (b.restart d (σ'.without L)).buf (b.restart d (σ'.without L)).cap
      (b.restart d (σ'.without L)).m0 := hX1
  obtain ⟨hpc, -, σ, program, bl, h1, h2, ⟨hoff', hG', hlk, hnew⟩, hsl, hpa, hcs, hfr⟩ := h
  obtain ⟨h2, hXk⟩ := hX1.call hh1 K0 h2
  have hSC := sharedCall_of_held himg1 hV hh1 (fun q hq ↦ shared_fixed himg1 hs1 hr1.table hq) h2
    fun _ hq ↦ Ctx.OffStack.call he' hoff' hsl.rsp hsl.res hsl.prog hsl.pub hq
  -- `TABLES` at the call
  have hTs : ∀ i < 56, st.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    h2.2.1.same _ (.inr (.inr (.inl (.inl (.inr (written_stat (tables_written hi)))))))
  have ht : ThreadsStep b.σ₀ (σ'.without L) b.m0 { b.m0 with dmem := d } := by
    refine ⟨congrFun S.threads.1 0, fun hu ↦ ⟨S.threads, fun hu' ↦ hu ?_⟩⟩
    refine ProverAsm.Runtime.WordAt.of_agree hu' fun i hi ↦ ?_
    have hx : InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    obtain ⟨⟨h1, h2, -⟩, -⟩ := writable_facts himg (stat_image
      (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hx))
    exact (S.same _ h1 h2 (off_written himg (a := .static (poolLabel, 16)) (by decide +kernel)
      (by decide +kernel) hx)).symm
  have hM' : withTables M st.data.dmem = withTables M d := by
    funext q
    unfold withTables
    rw [gPowBlocks_same hTs]
  refine ⟨hpc, σ, program, bl, hG', h1, h2.1, ?_, ?_, hoff', ⟨hsl.ret, hsl.rsp, hsl.res, hsl.prog, hsl.pub⟩, hpa,
    { hXk with same := fun q hq ↦ (hXk.same q hq).trans (hXs q hq) }, ZR.entryBlocks he himg hstk hlk hcs hM',
    σ', m1, m, L, d, ZR, hM', fun c hc ⟨p, hq, hin⟩ ↦ Classical.byContradiction fun hn ↦ ?_, hnew,
      ZR.words.trans (hr1.toReadyState.wordsStay fun q hq ↦ h2.2.1.same q (.inr (.inr (.inl (.inl hq))))), hfr⟩
  · rw [hM']
    exact { hSC with shared := ⟨ready_since hSC.shared.1 ht, hSC.shared.2⟩ }
  · refine hw.of_agree fun i hi ↦ ?_
    have e : addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) :=
      by
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    show st.data.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i)
    rw [e]
    exact (hTs _ (by omega)).trans (hT56 _ (by omega))
  · obtain ⟨i, hi, rfl⟩ := range_offset hin
    exact h2.2.1.vis c hc (fun hx ↦ hn (mem_shared.mp hx).1) i hi (.inr (.inr (.inl hq)))

/-- **From `start`'s return to `cpu::prove`'s call**, in a representation `PR'` that the return selects (`hsw`), with all that is known there (`CallRestart` too). -/
theorem started_to_call {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    {G : ProgramRepr → List HeapBlock → Prop}
    (hsw : ∀ σ1 m1 σ' d, StartPost PR x b.outp b.res σ1 m1 σ' d → LiveApart σ' d → ∃ PR', ProgramDropSpec PR' b.rt b.S ∧ G PR' σ'.live ∧
      ∀ σ2 m2, StartPost PR x b.outp b.res σ2 m2 σ' d → StartPost PR' x b.outp b.res σ2 m2 σ' d)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S)
    {st : MachineState} (hst : StartReturned PR b tb x st) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ PR' σ program bl, G PR' σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR' b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR' tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data ∧
        EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data ∧ CallRestart PR' b tb cell off x R M t σ program bl st) ∨ ReturnK C b tb x st)
      st := by
  have he' := he.toEntryBase
  have hla := he.rt.2.2.1
  obtain ⟨g, m1, hat, hk1, hA⟩ := hst
  obtain ⟨q1, q2, q3, σ', hpost, hsp, hlv⟩ := hA.p
  obtain ⟨PR', hdrop, hG, hin⟩ := hsw _ _ _ _ hsp hpost.1.2.2.1
  have hA : At2 b.k b.m0 frameSize (outK b tb) NoH started (QLeaves PR' b tb x m1) g st (rtRel b.σ₀.own) :=
    { hA with p := ⟨q1, q2, q3, σ', hpost, hin _ _ hsp, hlv⟩ }
  obtain ⟨L, d, ZR⟩ := restarted he' himg hh hr hs hm hcw hcall hkeys hRm hla hat hk1 hpost (hin _ _ hsp) hlv
  obtain ⟨Z, hsp', S, hT56, he1, himg1, hr1, hs1, hm1, hcall1, hh1, -⟩ := id ZR
  -- the walk from the restarted entry
  have hV := readyVocab_entry himg1 hr1 hs1 hm1 S.apart he1.got hcw
  have K0 : HoldEntry (b.restart d (σ'.without L)) _ R := sharedHold_entry himg1 hV hh1 he1 S.apart hR hcall1
  obtain ⟨hX1, hXs⟩ := hX.restart S
  have hX1 : ExtraAt X tb (b.restart d (σ'.without L)).σ₀ (frameSize + (b.restart d (σ'.without L)).S) 1 R (b.restart d (σ'.without L)).buf (b.restart d (σ'.without L)).cap
      (b.restart d (σ'.without L)).m0 := hX1
  have K := hX1.entry he1 hh1 K0
  have hoff : OffFrame b σ'.live := fun c hc q hq hs' ↦ by
    by_cases hc0 : c ∈ b.σ₀.live
    · exact Fragment.not_apart (hla.2.2 c hc0).2.1 (he.noWrap _ objs_stack) hq hs' (hstk c hc0)
    · have h := obj_byte he' (.inl hs')
      exact (Z.new_byte hc hc0 hq).elim h.2 fun hn ↦ none_some hn h.1
  have hcut := Z.cut (Q := fun l ↦ OffFrame b l ∧ G PR' l ∧ (∀ c ∈ b.σ₀.live, c ∈ l) ∧ NewOrOld (b.restart d (σ'.without L)) l) he' himg hla hh hA hsp' K ⟨hoff, hG, hlv.1, fun c hc ↦ (Classical.em (c ∈ L)).symm.imp
    (fun hL ↦ mem_without.mpr ⟨hc, hL⟩) fun hL _ hi ↦ .inr (Z.gone' he' ⟨c, hL, inRange_offset hi⟩)⟩
  refine (started_held (C := C) (PR := PR') rfl ⟨he1, K, hp, hfree, hdrop⟩
    (at_watch hcut rfl hcut.p.hole (hcut.p.watch K))).mono fun st' h ↦ ?_
  rcases h with ⟨h, h0⟩ | h
  · obtain ⟨hpc, h⟩ := ZR.called (G := G PR') he hX himg hcw hR hstk (hlv.2.2.2.1 h0).1 h
    exact .inl ⟨hpc, PR', h⟩
  · exact .inr (Z.final he' hla h)

/-- **From Prove's entry to `cpu::prove`'s call**, with the caller's own blocks (`EntryBlocks`), and with the entry restarted at `start`'s return and Prove's frame (`CallRestart`). -/
theorem prove_to_cpu_call {S : MachineState → Prop} {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartEnds S PR b tb x R)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    {G : ProgramRepr → List HeapBlock → Prop}
    (hsw : ∀ σ1 m1 σ' d, StartPost PR x b.outp b.res σ1 m1 σ' d → LiveApart σ' d → ∃ PR', ProgramDropSpec PR' b.rt b.S ∧ G PR' σ'.live ∧
      ∀ σ2 m2, StartPost PR x b.outp b.res σ2 m2 σ' d → StartPost PR' x b.outp b.res σ2 m2 σ' d)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ PR' σ program bl, G PR' σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR' b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR' tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data ∧
        EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data ∧ CallRestart PR' b tb cell off x R M t σ program bl st) ∨ ReturnK C b tb x st ∨ S st)
      ⟨b.m0, Host.addrOf b.k⟩ := by
  refine (entry_started he himg hp hstart hpath hh hr.random hstk fun q hq hx ↦
    hcall q (.inl (.inl (.inl (hr.tablesMem q hq)))) (.inr (.inl hx))).bind fun st h ↦ ?_
  rcases h with h | h
  · exact (started_to_call he hX himg hh hr hs hm hcw hR hcall hp hkeys hRm hsw hstk hfree h).mono fun _ ↦ Or.imp_right .inl
  · exact .done _ (.inr (.inr h))

/-- **`prove_to_cpu_call` without `CallRestart`.** -/
theorem prove_to_cpu_prove_blocks {S : MachineState → Prop} {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartEnds S PR b tb x R)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    {G : ProgramRepr → List HeapBlock → Prop}
    (hsw : ∀ σ1 m1 σ' d, StartPost PR x b.outp b.res σ1 m1 σ' d → LiveApart σ' d → ∃ PR', ProgramDropSpec PR' b.rt b.S ∧ G PR' σ'.live ∧
      ∀ σ2 m2, StartPost PR x b.outp b.res σ2 m2 σ' d → StartPost PR' x b.outp b.res σ2 m2 σ' d)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ PR' σ program bl, G PR' σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR' b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR' tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data ∧
        EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data) ∨ ReturnK C b tb x st ∨ S st)
      ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_cpu_call he hX himg hh hr hs hm hcw hR hcall hp hstart hpath hkeys hRm hsw hstk hfree).mono fun _ ↦ Or.imp_left fun ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, _⟩ ↦ ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

/-- **`prove_to_cpu_prove_kept`, in a representation that `start`'s return selects**: `PR'`, with `G` of it and of the live blocks there. `G` holds at `cpu::prove`'s call also. So a fact
of the blocks that `start` returned, which `PR` does not name, gets to that call. -/
theorem prove_to_cpu_prove_in {S : MachineState → Prop} {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartEnds S PR b tb x R)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    {G : ProgramRepr → List HeapBlock → Prop}
    (hsw : ∀ σ1 m1 σ' d, StartPost PR x b.outp b.res σ1 m1 σ' d → LiveApart σ' d → ∃ PR', ProgramDropSpec PR' b.rt b.S ∧ G PR' σ'.live ∧
      ∀ σ2 m2, StartPost PR x b.outp b.res σ2 m2 σ' d → StartPost PR' x b.outp b.res σ2 m2 σ' d)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ PR' σ program bl, G PR' σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR' b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR' tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data) ∨ ReturnK C b tb x st ∨ S st)
      ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_cpu_prove_blocks he hX himg hh hr hs hm hcw hR hcall hp hstart hpath hkeys hRm hsw hstk hfree).mono fun _ h ↦
    h.imp_left fun ⟨h0, PR', σ, program, bl, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ ↦ ⟨h0, PR', σ, program, bl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`prove_to_cpu_prove_k`, for more bytes `X` of the program**: they are at `cpu::prove`'s call as at Prove's entry (`ExtraKept`). `hX` is a fact of Prove's entry. -/
theorem prove_to_cpu_prove_kept {S : MachineState → Prop} {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartEnds S PR b tb x R)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S)
    (hdrop : ProgramDropSpec PR b.rt b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ σ program bl, StartProgram x program ∧ CpuProvePreGot PR b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data) ∨ ReturnK C b tb x st ∨ S st)
      ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_cpu_prove_in (G := fun PR' _ ↦ PR' = PR) he hX himg hh hr hs hm hcw hR hcall hp hstart hpath hkeys hRm (fun _ _ _ _ _ _ ↦ ⟨PR, hdrop, rfl, fun _ _ h ↦ h⟩) hstk
    hfree).mono fun _ h ↦ h.imp_left fun ⟨h0, _, σ, program, bl, h1, h2⟩ ↦ by subst h1; exact ⟨h0, σ, program, bl, h2⟩

/-- **From Prove's entry through `start` to `cpu::prove`'s entry**, with `start`'s contract that names its statics. At
`cpu::prove`'s entry: `CpuProvePreGot`; `SharedCall` for the ready state's memory with `TABLES`' buffers there, also
those that this call built; and `TABLES` is built. Else the call returns with an error of the input, or an allocation
fails (`FinalK`).

`he` to `hcall` are the legal call's: `EntryHyp`; the loaded image; the hole; the ready state that the process or an
earlier call left; its memory `M`, safe and data memory, with `TABLE`, built or not (`ReadyCall`). `hcall`: the shared
memory and its blocks are off the call's objects. `hstart`: `start`'s contract. `hpath`: std's path error is not at the
address `0`. `hkeys`, `hRm`: the ready state's memory has no byte of `KEYS`, and the input's areas are data
memory. `hstk`: the call's stack is off the live blocks; so it is at `cpu::prove`'s entry, where the arguments are in
the frame (`AtSlots`), the program apart from the other objects (`ProgramApart`). -/
theorem prove_to_cpu_prove_k {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : StartSpecK PR b.rt b.S (InRegions (startWrites tb)) tb)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S)
    (hdrop : ProgramDropSpec PR b.rt b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ σ program bl, StartProgram x program ∧ CpuProvePreGot PR b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data) ∨ FinalK C b tb x st)
      ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_cpu_prove_kept (S := AtAllocFailure) he .none himg hh hr hs hm hcw hR hcall hp (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hpath hkeys hRm hstk hfree hdrop).mono fun _ h ↦
    h.imp_left fun ⟨h0, σ, program, bl, h1, h2, h3, h4, h5, h6, h7, _⟩ ↦ ⟨h0, σ, program, bl, h1, h2, h3, h4, h5, h6, h7⟩

end

end

#guard_axioms to_start
#guard_axioms entry_started_cont
#guard_axioms entry_started
#guard_axioms prove_to_cpu_prove_blocks
#guard_axioms prove_to_cpu_prove_in
#guard_axioms prove_to_cpu_prove_kept
#guard_axioms prove_to_cpu_prove_k

end ProverAsm.Contract.Prove
