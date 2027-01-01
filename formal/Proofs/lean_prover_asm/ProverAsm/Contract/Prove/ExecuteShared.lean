module

public import ProverAsm.Contract.Prove.CpuProveSeg
public import ProverAsm.Contract.Prove.LiveSource
public import ProverAsm.Runtime.SharedRt
import ProverAsm.Heavy

/-!
# `execute_with` and `prove_execution` as the code meets them, and `cpu::prove` from them

`ExecuteWithPostM` allows a call to change the slot, the `Vec`, the stack, the runtime's memory and what was unmapped,
and
asks that the threads and each live block stay. A call that dispatches changes more (`Contract/Prove/ReadyShared.lean`
names each part, with its condition). `ExecuteWithShared` is the contract with that memory:

- the state of the shared memory (`Shared.At`) at the entry and at the return, and what it holds;
- the named writes (`ExecVocab.writes`) and the blocks that the call may free (`ExecVocab.frees`);
- the source of each byte that the runtime owns or hands out at the end (`Source`), so `NewLiveFrom`; and `HoleKept`;
- `TOPOLOGY` initialized, in the `Ok` arm only: an error of the main frame's size or of a name given twice comes before
  the first read of `TOPOLOGY`.

`ExecuteWithShared.seg`: at `sharedRt` this is the plain contract with the two clauses (`ExecuteWithSeg`), so the walk
of `cpu::prove` holds as it is: `cpu_prove_shared_or`, `cpu_prove_shared`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-! ## The words of the contracts -/

/-- **The words for the shared memory**: its state, what a call writes of it, and the blocks of it that a call may free.
`H` is the memory that the state holds at the call. `topology`: it has `TOPOLOGY`. `congr`: the two
sets read only that memory. -/
structure ExecVocab [Kraken.Labels] where
  Sh : Shared
  writes : RtState → DataMem → (BitVec 64 → Prop) → BitVec 64 → Prop
  frees : RtState → DataMem → (BitVec 64 → Prop) → HeapBlock → Prop
  topology : ∀ {σ d H}, Sh.At σ d H → ∀ p, InRange (addrOf topologyLabel) 24 p → H p
  writes_held : ∀ {σ d H p}, Sh.At σ d H → writes σ d H p → HeldMem σ H p
  frees_held : ∀ {σ d H b}, Sh.At σ d H → frees σ d H b → 0 < b.2 → b ∈ σ.live ∧ Meets H b
  congr : ∀ {σ d d' H}, Sh.At σ d H → LiveApart σ d → (∀ p, H p → d'.get? p = d.get? p) →
    (∀ p, writes σ d' H p → writes σ d H p) ∧ ∀ b, frees σ d' H b → frees σ d H b

/-- **The widest names for the same shared memory**: a call may write all of it and free each of its live blocks.
`prove_execution` has them: it may also build `g_pow`'s `TABLES`, which `execute_with`'s names leave out. -/
def ExecVocab.whole [Kraken.Labels] (V : ExecVocab) : ExecVocab where
  Sh := V.Sh
  writes σ _ H p := HeldMem σ H p
  frees σ _ H b := b ∈ σ.live ∧ Meets H b
  topology := V.topology
  writes_held _ h := h
  frees_held _ h _ := h
  congr _ _ _ := ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- **The shared memory at a call** from `m` with `S` bytes of stack and the objects `L`: its state holds, off the stack
and the objects. -/
def SharedAt [Kraken.Labels] (V : ExecVocab) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop)
    (L : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  V.Sh.At σ m.dmem H ∧ ∀ p, HeldMem σ H p → ¬ scratchRet m S p ∧ ∀ o ∈ L, ¬ InRange o.1 o.2 p

/-- The shared memory `H` is memory that the run from `m0` may write. -/
def HeldIn (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (H : BitVec 64 → Prop) : Prop :=
  ∀ q, HeldMem σ H q → HeapByte Z σ0 m0 q

/-- The program's blocks and the witness's have no byte of the shared memory; the witness's are off the call's stack and
off `O`, what the call writes. -/
def InputsOff (PR : ProgramRepr) (H O : BitVec 64 → Prop) (S : Nat) (σ : RtState)
    (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) : Prop :=
  (∀ b ∈ bl, ¬ Meets H b) ∧ ∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
    ∀ b ∈ wbl, b ∈ σ.live ∧ ¬ Meets H b ∧ ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i) ∧
        ¬ O (b.1 + BitVec.ofNat 64 i)

/-- **What a call that dispatches leaves of the runtime and of the shared memory**, from `m` (the runtime at `σ`, the
shared memory `H`) to `m'` (at `σ'`, `H'`), writing its objects `W`, with the blocks `Fd` freed:

- `post`: `CallPost`, with `W`, the named writes and the freed blocks;
- `own`, `live`: the runtime's memory and each new live block come from `Source`;
- `keeps`: each other live block stays live;
- `state`, `grow`: the shared memory's state at the end, and where its bytes come from;
- `next`, `nextFrees`: what a later call may write or free is what this one may, or comes from `Source`. So two calls,
one after the other, have the named sets of the first (`execute_with` calls `execute_once` two times). -/
structure SharedStep [Kraken.Labels] (V : ExecVocab) (rt : Runtime) (S : Nat) (σ σ' : RtState) (H H' : BitVec 64 → Prop)
    (W : BitVec 64 → Prop) (Fd : HeapBlock → Prop) (m m' : MachineData) : Prop where
  post : CallPost rt S σ σ' (fun p ↦ W p ∨ V.writes σ m.dmem H p ∨ ∃ b, Fd b ∧ InRange b.1 b.2 p)
    (fun p ↦ ∃ b, Fd b ∧ InRange b.1 b.2 p) m m'
  own : ∀ p, σ'.own p → Source σ m Fd p
  live : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, Source σ m Fd (b.1 + BitVec.ofNat 64 i)
  keeps : ∀ b ∈ σ.live, ¬ Fd b → b ∈ σ'.live
  df : m'.df = false
  hole : HoleKept m m'
  state : V.Sh.At σ' m'.dmem H'
  grow : ∀ p, HeldMem σ' H' p → HeldMem σ H p ∨ Source σ m Fd p
  next : ∀ p, V.writes σ' m'.dmem H' p → V.writes σ m.dmem H p ∨ Source σ m Fd p
  nextFrees : ∀ b, V.frees σ' m'.dmem H' b → Fd b ∨ ∀ i < b.2, Source σ m Fd (b.1 + BitVec.ofNat 64 i)

/-- **The blocks `bl` handed out by such a call**: each once, none empty, live, from `Source`, and none of the shared
memory. -/
def HandedOut (σ : RtState) (m : MachineData) (Fd : HeapBlock → Prop) (σ' : RtState) (H' : BitVec 64 → Prop)
    (bl : List HeapBlock) : Prop :=
  bl.Nodup ∧ ∀ b ∈ bl, 0 < b.2 ∧ b ∈ σ'.live ∧ ¬ Meets H' b ∧ ∀ i < b.2, Source σ m Fd (b.1 + BitVec.ofNat 64 i)

/-- **The shared memory of the start that stays the program's**: no `SrcByte` of the start `m0`, so memory that the
runtime cannot get (`Fixed`): the crate's statics. -/
def outKept [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (H0 : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  H0 q ∧ ¬ SrcByte σ0 m0 q

/-! ## `execute_with` -/

/-- `execute_with`'s postcondition: `SharedStep` with the slot and the `Vec` written, where only blocks of the shared
memory may be freed; the `Vec` the model's lanes, the slot the model's run or its error, as in `ExecuteWithPostM`. -/
def ExecuteWithSharedPost [Kraken.Labels] {Trace Block : Type} (V : ExecVocab) (C : Callees (EntryTypes Trace Block))
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let v := reg m .r9
  let run := C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)
  ∃ σ' H', SharedStep V rt S σ σ' H H' (fun p ↦ InRange res 296 p ∨ InRange v 24 p) (V.frees σ m.dmem H) m m' ∧
    ∃ ebl kbl, XR.vecAt m'.dmem v run.2 kbl ∧ HandedOut σ m (V.frees σ m.dmem H) σ' H' (ebl ++ kbl) ∧
    match run.1 with
    | .ok e => fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧ XR.execAt m'.dmem res e ebl ∧ ∃ T, TopologyAt T m'.dmem
    | .error e => fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧
      ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
        (fun k ↦ fieldOf m'.dmem res (k + 1)) m'.dmem (.error (.execution e)) ebl

/-- **`execute_with`'s contract for its call in `cpu::prove`'s run from `m0`**: at the entry `SegCall`, so the read-only
data of `m0` is there, and `SegReads`, so the program and the public input are none of it; the call's stack and the `Vec` have no
`SrcByte` of `m0`, so no live block has a byte of them. The run may also end in `Stp`. -/
def ExecuteWithShared [Host] {Trace Block : Type} (Stp : MachineState → Prop) (V : ExecVocab) (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop :=
  ∀ σ H program bl m, ExecuteWithPre PR rt S σ x program bl m ∧
      SharedAt V S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] m ∧
      InputsOff PR H (InRange (reg m .r9) 24) S σ program bl m ∧
      SegCall Z σ0 m0 S [(reg m .rdi, 296), (reg m .r9, 24)] σ m ∧
      SegReads Z σ0 m0 [(reg m .rsi, 216), (reg m .r8, 48)] ∧ HeldIn Z σ0 m0 σ H ∧
      (∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteWithSharedPost V C XR rt S σ H x program m st.data) ∨ Stp st) ⟨m, Kraken.label! executeWithLabel⟩

/-! ## `prove_execution` -/

/-- **`prove_execution`'s contract for its call in `cpu::prove`'s run from `m0`**: `ProveExecutionFreedSpec` with the
shared memory; the blocks `F` of the run's and the lanes' freed, besides those of the shared memory; at the entry
`SegCall` and `SegReads` from `m0`. -/
def ProveExecutionShared [Host] {Trace Block : Type} (V : ExecVocab) (Z : BitVec 64 → Prop) (σ0 : RtState)
    (m0 : MachineData) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block)
    (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ H program bl e ks ebl kbl ρ,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    SpecOrAlloc (Kraken.label! proveExecutionLabel)
      (fun m ↦ ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧
        SharedAt V S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)]
            m ∧
        (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) ∧
        SegCall Z σ0 m0 S [(reg m .rdi, 296), (reg m .rdx, 296), (reg m .rcx, 24)] σ m ∧
        SegReads Z σ0 m0 [(reg m .rsi, 216), (reg m .r8, 48)] ∧ HeldIn Z σ0 m0 σ H)
      (fun m m' ↦ ∃ (σ' : RtState) (H' : BitVec 64 → Prop) (F : List HeapBlock), SharedStep V rt S σ σ' H H'
          (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .rdx) 296 p ∨ InRange (reg m .rcx) 24 p ∨
            ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p) (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m' ∧
        (∀ b ∈ F, b ∈ ebl ++ kbl) ∧
        ∃ rbl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
            (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem (reg m .rdi)) m'.dmem
            (proveExecBytes C x.prog x.input program e ks ρ) rbl ∧ rbl.Nodup ∧
          (∀ b ∈ rbl, 0 < b.2 ∧ b ∈ σ'.live ∧ ¬ Meets H' b ∧ (b ∈ ebl ++ kbl ∧ b ∉ F ∨
            ∀ i < b.2, Source σ m (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) (b.1 + BitVec.ofNat 64 i))) ∧
          (e.unconstrainedReads ≠ [] → ∀ b ∈ ebl ++ kbl, b ∈ F ∨ b ∈ rbl))

end

public section

/-! ## A step at `sharedRt` -/

section
variable [Kraken.Labels] {V : ExecVocab} {rt : Runtime} {S : Nat} {σ σ' σ0 : RtState} {H H' H0 W : BitVec 64 → Prop}
  {K P : BitVec 64 → Prop} {Fd : HeapBlock → Prop} {F : List HeapBlock} {m m' m0 : MachineData} {bl : List HeapBlock}
      {Z : BitVec 64 → Prop}

/-- A byte of a block that the call may free of the shared memory is held. -/
theorem frees_byte (hs : V.Sh.At σ m.dmem H) {b : HeapBlock} (hb : V.frees σ m.dmem H b) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : HeldMem σ H p := by
  obtain ⟨h1, h2⟩ := V.frees_held hs hb (Nat.zero_lt_of_lt hp)
  exact .inr ⟨b, h1, h2, hp⟩

/-- A byte from `Source` is the runtime's of `sharedRt`, unmapped, or in a block of `F`. -/
theorem source_view (hs : V.Sh.At σ m.dmem H) {p : BitVec 64}
    (h : Source σ m (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) p) : Source (view σ H K) m (· ∈ F) p := by
  rcases h with h | h | ⟨b, hb | hb, hin⟩
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, hb, hin⟩)
  · exact .inl (.inr (.inl (frees_byte hs hb hin)))

/-- A byte from `Source` was the runtime's, unmapped or in a live block. -/
theorem source_src (hs : V.Sh.At σ m.dmem H) (hF : ∀ b ∈ F, b ∈ σ.live) {p : BitVec 64}
    (h : Source σ m (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) p) : SrcByte σ m p :=
  h.imp_right (·.imp_right fun ⟨b, hb, hin⟩ ↦
    ⟨b, hb.elim (hF b) fun hb ↦ (V.frees_held hs hb (Nat.zero_lt_of_lt hin)).1, hin⟩)

/-- **`Fixed` after a step** from a state with `RunSeg` from `m0`. -/
theorem SharedStep.fixed (h : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m')
    (hs : V.Sh.At σ m.dmem H) (hF : ∀ b ∈ F, b ∈ σ.live) (hr : RunSeg Z σ0 m0 σ m)
    (hx : Fixed K (SrcByte σ0 m0) σ m.dmem) : Fixed K (SrcByte σ0 m0) σ' m'.dmem :=
  hx.step h.post (fun p hp ↦ source_src hs hF (h.own p hp))
    (fun p ⟨b, hb, hin⟩ ↦
      ⟨b, hb.elim (hF b) fun hb ↦ (V.frees_held hs hb (Nat.zero_lt_of_lt hin)).1, hin⟩)
    fun b hb p hin ↦ (h.live b hb).elim (fun hb ↦ hx.live b hb p hin) fun hn ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact hr.src (source_src hs hF (hn i hi))

/-- A byte that a step writes is one of its objects' or held. -/
theorem SharedStep.writes_cases (_ : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m')
    (hs : V.Sh.At σ m.dmem H) (hW : ∀ b ∈ F, ∀ p, InRange b.1 b.2 p → W p) {p : BitVec 64}
    (hp : W p ∨ V.writes σ m.dmem H p ∨ ∃ b, (b ∈ F ∨ V.frees σ m.dmem H b) ∧ InRange b.1 b.2 p) :
    W p ∨ HeldMem σ H p := by
  rcases hp with hp | hp | ⟨b, hb | hb, hin⟩
  · exact .inl hp
  · exact .inr (V.writes_held hs hp)
  · exact .inl (hW b hb p hin)
  · exact .inr (frees_byte hs hb hin)

/-- **The runtime's side of a step, at `sharedRt`.** -/
theorem SharedStep.toPost (h : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m')
    (hs : V.Sh.At σ m.dmem H) (hx' : Fixed K P σ' m'.dmem) (hW : ∀ b ∈ F, ∀ p, InRange b.1 b.2 p → W p) :
    RtPostRel (sharedRt rt V.Sh K P) S (view σ H K) (view σ' H' K) W (InBlocks F) m m' := by
  have hF : ∀ p, (∃ b, (b ∈ F ∨ V.frees σ m.dmem H b) ∧ InRange b.1 b.2 p) → InBlocks F p ∨ HeldMem σ H p := by
    rintro p ⟨b, hb | hb, hin⟩
    · exact .inl ⟨b, hb, hin⟩
    · exact .inr (frees_byte hs hb hin)
  refine rtPostRel_view h.post h.state hx' (fun p hp ↦ ?_) hF fun p hp ↦ ?_
  · exact h.writes_cases hs hW hp
  · rcases h.grow p hp with hx | hx | hx | hx
    · exact .inr (.inr (.inl hx))
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact (hF p hx).elim (fun ⟨b, hb, hin⟩ ↦ .inr (.inr (.inr (hW b hb p hin)))) fun hx ↦ .inr (.inr (.inl hx))

/-- **The runtime of `sharedRt` owns at the end what `Source` allows.** -/
theorem SharedStep.ownView (h : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m')
    (hs : V.Sh.At σ m.dmem H) {p : BitVec 64} (hp : (view σ' H' K).own p) : Source (view σ H K) m (· ∈ F) p := by
  rcases hp with hp | hp | hp
  · exact source_view hs (h.own p hp)
  · exact (h.grow p hp).elim (fun hx ↦ .inl (.inr (.inl hx))) (source_view hs)
  · exact .inl (.inr (.inr hp))

/-- **`NewLiveFrom` at `sharedRt`**, if the blocks `F` were live and none of the shared memory. -/
theorem SharedStep.newLive (h : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m')
    (hs : V.Sh.At σ m.dmem H) (hF : ∀ b ∈ F, b ∈ (view σ H K).live) : NewLiveFrom (view σ H K) m (view σ' H' K) := by
  refine newLiveFrom_of_source (Fd := (· ∈ F)) (fun b hb ↦ ?_) hF
  rcases h.live b (mem_view.mp hb).1 with hx | hx
  · by_cases hm : Meets H b
    · exact .inr fun i hi ↦ .inl (.inr (.inl (.inr ⟨b, hx, hm, inRange_add hi⟩)))
    · exact .inl (mem_view.mpr ⟨hx, hm⟩)
  · exact .inr fun i hi ↦ source_view hs (hx i hi)

/-- **The live blocks of `sharedRt` stay live** but those of `F`. -/
theorem SharedStep.keepsView (h : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m')
    (hs : V.Sh.At σ m.dmem H) (hla : LiveApart σ m.dmem) (hFl : ∀ c ∈ F, c ∈ σ.live) {b : HeapBlock}
        (hb : b ∈ (view σ H K).live) (hn : b ∉ F) :
    b ∈ (view σ' H' K).live := by
  obtain ⟨hb, hm⟩ := mem_view.mp hb
  refine mem_view.mpr ⟨h.keeps b hb fun hx ↦ hx.elim hn fun hx ↦ ?_, fun ⟨q, hq, hin⟩ ↦ ?_⟩
  · exact hm (V.frees_held hs hx (hla.2.2 b hb).2.2.2.2.1).2
  · obtain ⟨i, hi, rfl⟩ := range_offset hin
    rcases h.grow _ (.inl hq) with hx | hx | hx | ⟨c, hc | hc, hx⟩
    · exact free_off hla hb hm hin hx
    · exact hla.1 b hb i hi hx
    · exact not_none_of_some ((hla.2.2 b hb).1 i hi) hx
    · exact hn (liveApart_eq hla hb (hFl c hc) hin hx ▸ hc)
    · exact free_off hla hb hm hin (frees_byte hs hc hx)

/-- The caller's slots are none of the runtime's of `sharedRt` after the call. -/
theorem SharedStep.slots (h : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m')
    (hs : V.Sh.At σ m.dmem H) {L L' : List (BitVec 64 × Nat)} (hc : CallerObjs (view σ H K) m S L)
    (hF : ∀ b ∈ F, ∀ p, InRange b.1 b.2 p → ∀ o ∈ L', ¬ InRange o.1 o.2 p) (hL : ∀ o ∈ L', o ∈ L) :
    SlotsKept (view σ' H' K) L' := fun o ho i hi hp ↦ by
  obtain ⟨hm, -, hoff⟩ := hc o (hL o ho)
  rcases h.ownView hs hp with hx | hx | ⟨b, hb, hx⟩
  · exact (hoff i hi).1 hx
  · exact not_none_of_some (hm i hi) hx
  · exact hF b hb _ hx o ho (inRange_add hi)

theorem heapByte_unview {q : BitVec 64} (h : HeapByte Z (view σ0 H0 (outKept σ0 m0 H0)) m0 q) :
    HeapByte (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 q := by
  rcases h with (hq | hq | hq) | hq | ⟨b, hb, hq⟩ | hq
  · exact .inl hq
  · exact .inr (.inr (.inr (.inr hq)))
  · exact .inr (.inr (.inr (.inr (.inl hq.1))))
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl ⟨b, (mem_view.mp hb).1, hq⟩))
  · exact .inr (.inr (.inr (.inl hq)))

/-- A `SrcByte` at `sharedRt` is one at `rt`, or stays the program's. -/
theorem srcByte_unview {q : BitVec 64} (h : SrcByte (view σ0 H0 (outKept σ0 m0 H0)) m0 q) :
    SrcByte σ0 m0 q ∨ outKept σ0 m0 H0 q := by
  rcases h with (hq | (hq | ⟨b, hb, -, hq⟩) | hq) | hq | ⟨b, hb, hq⟩
  · exact .inl (.inl hq)
  · exact (Classical.em (SrcByte σ0 m0 q)).imp id fun h ↦ ⟨hq, h⟩
  · exact .inl (.inr (.inr ⟨b, hb, hq⟩))
  · exact .inr hq
  · exact .inl (.inr (.inl hq))
  · exact .inl (.inr (.inr ⟨b, (mem_view.mp hb).1, hq⟩))

/-- **`RunSeg` at `sharedRt` is `RunSeg` at `rt`**, the shared memory of the start added to `Z`; the shared memory
that stays the program's (`Fixed`) is none of the runtime's. -/
theorem RunSeg.unview (h : RunSeg Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ H (outKept σ0 m0 H0)) m)
    (hx : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ m.dmem) :
    RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 σ m where
  own q hq := (srcByte_unview (h.own q (.inl hq))).resolve_right fun hk ↦ (hx.bytes q hk).2.1 hq
  live := hx.live
  gone q hq := (srcByte_unview (h.gone q hq)).resolve_right fun hk ↦ not_none_of_some (hx.bytes q hk).1 hq
  same := h.same.mono fun _ ↦ heapByte_unview
  hole := h.hole

/-- `SegCall` at `sharedRt`, at `rt`. -/
theorem SegCall.unview {L : List (BitVec 64 × Nat)} (h : SegCall Z (view σ0 H0 (outKept σ0 m0 H0))
    m0 S L (view σ H (outKept σ0 m0 H0)) m)
    (hx : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ m.dmem) :
    SegCall (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 S L σ m := ⟨h.1.unview hx, fun q hq ↦ heapByte_unview (h.2 q hq)⟩

theorem callerObjs_unview {L : List (BitVec 64 × Nat)} (h : CallerObjs (view σ H (outKept σ0 m0 H0)) m S L) :
    CallerObjs σ m S L ∧ ∀ p, HeldMem σ H p → ∀ o ∈ L, ¬ InRange o.1 o.2 p :=
  ⟨fun o ho ↦ ⟨(h o ho).1, (h o ho).2.1, fun i hi ↦ ⟨fun hx ↦ ((h o ho).2.2 i hi).1 (.inl hx), ((h o ho).2.2 i hi).2⟩⟩,
    fun p hp o ho hin ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact ((h o ho).2.2 i hi).1 (.inr (.inl hp))⟩

theorem callerObjs_view {L : List (BitVec 64 × Nat)} (h : CallerObjs σ m S L)
    (hL : ∀ p, HeldMem σ H p ∨ outKept σ0 m0 H0 p → ∀ o ∈ L, ¬ InRange o.1 o.2 p) :
    CallerObjs (view σ H (outKept σ0 m0 H0)) m S L := fun o ho ↦
  ⟨(h o ho).1, (h o ho).2.1, fun i hi ↦
    ⟨fun hx ↦ hx.elim ((h o ho).2.2 i hi).1 fun hx ↦ hL _ hx o ho (inRange_add hi), ((h o ho).2.2 i hi).2⟩⟩

omit [Kraken.Labels] in
theorem source_nil {p : BitVec 64} (h : Source σ m (· ∈ ([] : List HeapBlock)) p) :
    σ.own p ∨ (m.dmem.get? p).isNone :=
  h.imp_right fun h ↦ h.resolve_right fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil

end

/-! ## The contracts at `sharedRt` -/

section
variable [Host] {Trace Block : Type} {V : ExecVocab} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {H0 : BitVec 64 → Prop}
  {m0 : MachineData} {S Sc : Nat} {x : Input}

/-- **The stack and the `Vec` of the call of `execute_with` have no `SrcByte` of `cpu::prove`'s entry**: they are on that call's own stack, off the blocks live there. -/
theorem call_not_src {m : MachineData} (hrt : RtPre rt S σ0 m0) (hS : Sc + 1024 ≤ S) (hc : CpuProve.ExecuteCall S m0 m)
    (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (q : BitVec 64) (hq : scratchRet m Sc q ∨ InRange (reg m .r9) 24 q) : ¬ SrcByte σ0 m0 q := by
  have hs : scratchRet m0 S q := hq.elim (CpuProve.scratchRet_callee hrt hS hc.rsp) fun hq ↦ by
    rw [hc.r9] at hq
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact CpuProve.scratchRet_frame hrt (Nat.le_trans (Nat.le_add_left 1024 Sc) hS) (show 8 + i < 1024 + 8 by omega)
  rintro (h | h | ⟨b, hb, h⟩)
  · exact hrt.2.2.2.1 q hs h
  · obtain ⟨i, hi, rfl⟩ := range_offset hs
    have := hrt.1.2.2 i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hl q hs b hb h

/-- **`execute_with`'s contract gives the plain one with the two clauses, at `sharedRt`.** -/
theorem ExecuteWithShared.seg {S0 : Nat} {Stp : MachineState → Prop}
    (hn : ∀ m, CpuProve.ExecuteCall S0 m0 m → ∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q)
    (h : ExecuteWithShared Stp V PR C XR rt S x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0) :
    ExecuteWithSeg (fun d ↦ ∃ T, TopologyAt T d) S0 Stp Z (view σ0 H0 (outKept σ0 m0 H0)) m0 PR C XR
      (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) S x := by
  rintro σ program bl m ⟨⟨h1, h2, h3, h4, h5, h6, ⟨wbl, h7, h7'⟩, h8, h9, h10, h11, h12, h13⟩, h14, h15, hcall⟩
  obtain ⟨r, H, rfl, hr, hs, hx, hst⟩ := rtPre_unview h1
  obtain ⟨hc, hL⟩ := callerObjs_unview h12
  have hw : ∀ b ∈ wbl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (h7' b hb).1
  refine (h r H program bl m ⟨⟨hr, h2, h3, fun b hb ↦ (mem_view.mp (h4 b hb)).1, h5, h6,
    ⟨wbl, h7, fun b hb ↦ ⟨(hw b hb).1, (h7' b hb).2⟩⟩, h8, h9, h10, h11, hc, h13⟩,
        ⟨hs, fun p hp ↦ ⟨hst p (.inl hp), hL p hp⟩⟩,
    ⟨fun b hb ↦ (mem_view.mp (h4 b hb)).2, wbl, h7, fun b hb ↦ ⟨(hw b hb).1, (hw b hb).2, (h7' b hb).2⟩⟩,
    h14.unview hx, fun q hq ↦ (h15 q hq).imp_left heapByte_unview,
    fun q hq ↦ heapByte_unview (h14.1.own q (.inr (.inl hq))).heap, hn m hcall⟩).mono
      fun st ht ↦ ht.imp_left fun ⟨a, b, σ', H', hS, ebl, kbl, e4, ⟨e5, e6⟩, e7⟩ ↦ ?_
  have hS0 : SharedStep V rt S r σ' H H' (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p)
      (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r m.dmem H b) m st.data := by
    simpa only [List.not_mem_nil, false_or] using hS
  have hpost := hS0.toPost hs (hS0.fixed hs (fun b hb ↦ absurd hb List.not_mem_nil) (h14.unview hx).1 hx) fun b hb ↦
      absurd hb List.not_mem_nil
  refine ⟨a, b, view σ' H' (outKept σ0 m0 H0), ⟨⟨?_, fun p hp ↦ source_nil (hS0.ownView hs hp)⟩, hS.df,
    hS0.slots hs h12 (fun b hb ↦ absurd hb List.not_mem_nil) fun o ho ↦ ?_,
    fun b hb ↦ hS0.keepsView hs hr.2.2.1 (fun _ hc ↦ absurd hc List.not_mem_nil) hb List.not_mem_nil, ebl, kbl, e4,
    ⟨e5, fun b hb ↦ ⟨(e6 b hb).1, mem_view.mpr ⟨(e6 b hb).2.1, (e6 b hb).2.2.1⟩, fun i hi ↦ source_nil
      (source_view (F := []) hs (by simpa only [List.not_mem_nil, false_or] using (e6 b hb).2.2.2 i hi))⟩⟩, ?_⟩,
    hS0.newLive hs fun b hb ↦ absurd hb List.not_mem_nil, hS.hole, fun e he ↦ ?_⟩
  · have e : InBlocks ([] : List HeapBlock) = fun _ ↦ False :=
      funext fun p ↦ propext ⟨fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, False.elim⟩
    rw [e] at hpost
    exact hpost
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    exact ho.imp id fun h ↦ .inr (.inr h)
  · split at e7
    · rename_i he
      simp only [he]
      exact ⟨e7.1, e7.2.1⟩
    · rename_i he
      simp only [he]
      exact e7
  · have he : (C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)).1 = .ok e := he
    rw [he] at e7
    exact e7.2.2

/-- **`prove_execution`'s contract gives the plain one for its call in the run from `m0`, at `sharedRt`.** -/
theorem ProveExecutionShared.seg
    (h : ProveExecutionShared V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR C XR rt S x) :
    ProveExecutionSeg Z (view σ0 H0 (outKept σ0 m0 H0)) m0 PR C XR
        (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) S x := by
  rintro σ program bl e ks ebl kbl ρ hrun m ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩, h14', h15⟩
  have h14 := h14'.1
  obtain ⟨r, H, rfl, hr, hs, hx, hst⟩ := rtPre_unview h1
  obtain ⟨hc, hL⟩ := callerObjs_unview h12
  have hbl : ∀ b ∈ bl ++ ebl ++ kbl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (h6 b hb)
  have hsub : ∀ b ∈ ebl ++ kbl, b ∈ bl ++ ebl ++ kbl := fun b hb ↦ by
    rw [List.append_assoc]; exact List.mem_append_right _ hb
  refine (h r H program bl e ks ebl kbl ρ hrun m ⟨⟨⟨hr, h2, h3, h4, h5, fun b hb ↦ (hbl b hb).1, h7, h8, h9, h10, h11,
    hc⟩, h13⟩, ⟨hs, fun p hp ↦ ⟨hst p (.inl hp), hL p hp⟩⟩, fun b hb ↦ (hbl b hb).2, h14'.unview hx,
    fun q hq ↦ (h15 q hq).imp_left heapByte_unview,
    fun q hq ↦ heapByte_unview (h14.own q (.inr (.inl hq))).heap⟩).mono
      fun _ ht ↦ ht.imp_left fun ⟨a, b, σ', H', F, hS, e1, rbl, e6, e7, e8, e9⟩ ↦
        ⟨a, b, view σ' H' (outKept σ0 m0 H0), ⟨F, hS.toPost hs (hS.fixed hs
          (fun c hc ↦ (hbl c (hsub c (e1 c hc))).1) (h14.unview hx) hx) fun b hb p hp ↦
              .inr (.inr (.inr ⟨b, e1 b hb, hp⟩)), e1,
          fun p hp ↦ hS.ownView hs hp, hS.df, hS.slots hs h12 (fun b hb p hp o ho hin ↦ ?_) fun o ho ↦ ?_,
          fun b hb _ hn ↦ hS.keepsView hs hr.2.2.1 (fun c hc ↦ (hbl c (hsub c (e1 c hc))).1) hb hn, rbl, e6, e7,
              fun b hb ↦
            ⟨(e8 b hb).1, mem_view.mpr ⟨(e8 b hb).2.1, (e8 b hb).2.2.1⟩, (e8 b hb).2.2.2.imp_right
              fun hx i hi ↦ source_view hs (hx i hi)⟩, e9⟩,
          hS.newLive hs fun b hb ↦ h6 b (hsub b (e1 b hb)), hS.hole⟩
  · -- a freed block is one of the run's or the lanes', off the three written objects
    obtain ⟨i, hi, rfl⟩ := range_offset hp
    refine h13.blocks b (e1 b hb) i hi o ?_ hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl
    · exact .inr (.inr rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))

/-! ## `cpu::prove` -/

/-- **`memcpy`'s contract at the runtime of a run that shares the pool's state**: its fixed bytes are the runtime's own. -/
theorem memcpyBy_run {tc : MachineState → (MachineState → Prop) → Prop} (h : CpuProve.MemcpyBy rt tc Sc) (Sh : Shared)
    (K P Z' : BitVec 64 → Prop) (σ : RtState) (m : MachineData) : CpuProve.MemcpyBy (segRt (sharedRt rt Sh K P) Z' σ m) tc Sc :=
  h.of_inv fun _ _ hi ↦ let ⟨⟨s, e, hi', _⟩, _⟩ := hi
    let ⟨r, _, d1, e', h1, _, _, h2⟩ := hi'
    ⟨r, d1, h1, fun q hq ↦ have h' : s.own q := e' ▸ .inl hq; ⟨e ▸ .inl h', h2 q h'⟩⟩

/-- **A call of `cpu::prove` with the shared memory `H0` at its entry**, from the callees' contracts as the code meets
them. `prove_execution` is called with `RunSeg` from `cpu::prove`'s entry (in `ProveExecutionShared`), and the return
has it too. `Z` holds the call's stack and its three objects. The result's blocks `bl'` come from what the runtime
owned, unmapped memory or the shared memory. The run may also end in `Stp`,
    where the contracts of `execute_with` and `prove_execution` may end. -/
theorem cpu_prove_shared_or {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem)
    (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    {Stp : MachineState → Prop} (hex : ExecuteWithShared Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem →
      CpuProve.ProveExecutionFrom (fun d ↦ ∃ T, TopologyAt T d) Stp
        (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0)))
          m0 PR C
        XR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) Sc x
        program bl ρ)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ' H', CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p)
          (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧ V.Sh.At σ' st.data.dmem H' ∧
        RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 σ' st.data ∧
        CpuProvePost C x program ρ (reg m0 .rdi) (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0))
            st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩ := hpre
  obtain ⟨hbl, wbl, hw, hw'⟩ := hin
  have hx0 : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ0 m0.dmem :=
    ⟨fun p hp ↦ ⟨(V.Sh.off hsh.1 p hp.1).1, (V.Sh.off hsh.1 p hp.1).2.1, (V.Sh.off hsh.1 p hp.1).2.2, hp.2⟩,
      fun b hb _ hin ↦ .inr (.inr ⟨b, hb, hin⟩)⟩
  have hv := rtPre_view h1 hsh.1 hx0 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  have hpre' : CpuProvePreGot PR (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) S (view σ0 H0 (outKept σ0 m0 H0))
      x program bl ρ m0 :=
    ⟨hv, h2, h3, fun b hb ↦ mem_view.mpr ⟨h4 b hb, hbl b hb⟩, h5, h6,
      ⟨wbl, hw, fun b hb ↦ ⟨mem_view.mpr ⟨(hw' b hb).1, (hw' b hb).2.1⟩, fun i hi ↦ ((hw' b hb).2.2 i hi).1⟩⟩, h8, h9,
          h10,
      callerObjs_view h11 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).2, h12⟩
  have hg := hv.2.2.2.2.1
  refine (cpu_prove_seg hp hpre' hu hZ hO (fun d d' he ⟨T, ht⟩ ↦ ⟨T, ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht
    fun i hi ↦ he _ (.inl (.inl (.inr (.inl (.inl (V.topology hsh.1 _ (inRange_add
      (Nat.lt_of_lt_of_le hi (by decide)))))))))⟩) ((hex.seg fun _ hc ↦ call_not_src h1 hS hc hl).spec hu hg) (hpe hg)
        (hmc.shared V.Sh _ _) (hfree.shared V.Sh _ _) hS).mono fun _
      ht ↦
    ht.imp_left fun ⟨a, b, σ', ⟨hr, e1, e2, e3⟩, hs⟩ ↦ ?_
  obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
  have e : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨
      HeldMem σ0 H0 p :=
    fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
  rw [e, e] at hc
  exact ⟨a, b, r', H', hc, e1, fun b hb hm ↦ mem_view.mp
    (e2 b (mem_view.mpr ⟨hb, hm⟩) (h1.2.2.1.2.2 b hb).2.2.2.2.1), hs', hs.unview hx', e3⟩

/-- **`cpu_prove_shared_or`** from `prove_execution`'s contract, whose only other end is a failed allocation. The run
may also end in `Stp`, where `execute_with`'s contract may end. -/
theorem cpu_prove_shared {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem)
    (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    {Stp : MachineState → Prop} (hStp : ∀ st, AtAllocFailure st → Stp st)
    (hex : ExecuteWithShared Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ProveExecutionShared V.whole (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR C XR rt Sc x)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ' H', CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p)
          (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧ V.Sh.At σ' st.data.dmem H' ∧
        RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 σ' st.data ∧
        CpuProvePost C x program ρ (reg m0 .rdi) (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0))
            st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_shared_or hp hpre hsh hin hu hl hZ hO hex (fun hg σ e ks ebl kbl hr m h ↦
    (hpe.seg.spec hu hg σ e ks ebl kbl hr m h).mono fun _ h ↦ h.imp_right (hStp _)) hmc hfree hS

end

end

#guard_axioms ExecuteWithShared.seg
#guard_axioms ProveExecutionShared.seg
#guard_axioms cpu_prove_shared_or
#guard_axioms cpu_prove_shared

end ProverAsm.Contract.Prove.EntryImage
