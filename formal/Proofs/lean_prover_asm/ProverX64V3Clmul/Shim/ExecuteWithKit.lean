module

public import ProverX64V3Clmul.Shim.ExecuteWithCuts
public import ProverX64V3Clmul.Shim.CpuProve
public import ProverAsm.Contract.Prove.DispatchFrame
public import ProverAsm.Contract.Prove.FrameCallee
public import ProverAsm.Contract.Prove.FormPool
public import ProverX64V3Clmul.Execute.ExecOnce.EntryStatics
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Hints.LogMiss.Call
import ProverAsm.Heavy

/-!
# `execute_with`: its memory, and the state between its calls

For `execute_with_spec` (`Shim/ExecuteWith.lean`).

- `In`: the precondition's facts (`Form.ExecuteWithPre`), by name;
- `Src`: a byte the runtime may come to own or hand out in the call (`Form.Source` with nothing given): the
  runtime's, not data memory, or in a scratch's line;
- `Out`: the function's outer memory: the runtime's, the callees' stack, what a dispatch writes, `TABLE`'s; `Ent`: a
  byte of the function's own;
- `Fix`: a byte neither the function nor its callees write;
- `Now`: the state between the calls: the runtime, the pool, `TABLE` and the blocks handed out, all from the entry;
  `Now.walk`: across the function's own writes.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Parameters
open ProverAsm.Statement.Commit.X64 (Scratches InRegions RegionsApart)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat unm_of_kept wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (stack_ok stack_not_fr word_toNat wordOf_at fieldOf_zero)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew)
open ProverX64V3Clmul.Hints.LogMissProof (tableNew_self)
open ProverX64V3Clmul.Execute.ExecOnce (ExecOnceStatics execOnceRoRegions segRunImage_cases
  execOnceRo_ro)

set_option linter.unusedSectionVars false

@[expose] public section

/-! ## The function's memory -/

/-- The frame's base, the callees' RSP at their entry. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 frameSize

/-- The caller's objects: the result, the program, the public input, the `Vec`. -/
abbrev objs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)]

/-- **A byte the runtime may come to own or hand out in the call**: its own at the entry, not data memory then, or
in a scratch's line. -/
def Src (E : PoolEnv) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ Unm m0 a ∨ ∃ b ∈ E.sc.blocks E.T, InRange b.1 b.2 a

/-- The function's outer memory: the runtime's at the entry, the callees' stack below the frame, what a dispatch
writes, `TABLE`'s. -/
def Out [Kraken.Labels] (E : PoolEnv) (dt : Option GPowHdr) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a ∨ E.Writes m0.dmem a ∨ TableMem dt a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The regions of every cut: the frame, the result, the `Vec`. -/
def frameRs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0, frameSize + 8), (reg m0 .rdi, 296), (reg m0 .r9, 24)]

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent [Kraken.Labels] (E : PoolEnv) (dt : Option GPowHdr) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out E dt σ0 S m0 a

/-- The function's writable bytes: the frame below the return address, the result, the `Vec`. -/
def W0 (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (base m0) frameSize a ∨ InRange (reg m0 .rdi) 296 a ∨ InRange (reg m0 .r9) 24 a

/-- **A byte neither the function nor its callees write**, the result's aside: data memory at the entry, not the
runtime's, off the call's stack and the `Vec`, none a dispatch writes, none of `TABLE`'s. -/
def Fix [Kraken.Labels] (E : PoolEnv) (dt : Option GPowHdr) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ ¬InRange (reg m0 .r9) 24 a ∧
    ¬E.Writes m0.dmem a ∧ ¬TableMem dt a

/-- **The precondition's facts**, by name (`Form.ExecuteWithPre`). -/
structure In [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ0 : RtState) (E : PoolEnv) (dt : Option GPowHdr)
    (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m0 : MachineData) : Prop where
  rt : RtPre rt S σ0 m0
  df : m0.df = false
  prog : PR.programAt m0.dmem (reg m0 .rsi) program bl
  blLive : ∀ b ∈ bl, b ∈ σ0.live
  blOff : ∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m0 S (b.1 + BitVec.ofNat 64 i) ∧
    ¬ TableMem dt (b.1 + BitVec.ofNat 64 i)
  blObjs : RegionsApart bl [(reg m0 .rdi, 296), (reg m0 .r9, 24)]
  slice : SliceAt 48 8 PR.witnessElem m0.dmem (reg m0 .rdx).toNat program.decoded.witness
  wit : ∃ wbl, WitnessIn PR m0.dmem (reg m0 .rdx).toNat program.decoded.witness wbl ∧ (∀ b ∈ wbl, b ∈ σ0.live) ∧
    RegionsApart wbl [(reg m0 .rdi, 296), (reg m0 .r9, 24)] ∧
    ∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m0 S (b.1 + BitVec.ofNat 64 i) ∧
      ¬ E.Writes m0.dmem (b.1 + BitVec.ofNat 64 i) ∧ ¬ TableMem dt (b.1 + BitVec.ofNat 64 i)
  len : (reg m0 .rcx).toNat = program.decoded.witness.length
  pub : ∀ j < 6, fieldOf m0.dmem (reg m0 .r8) j = (publicInputWords x.input).getD j 0
  cap0 : fieldOf m0.dmem (reg m0 .r9) 0 = 0
  len0 : fieldOf m0.dmem (reg m0 .r9) 2 = 0
  objsOk : CallerObjs σ0 m0 S (objs m0)
  disj : TranscriptTier.Disjoint (ExecuteWith.objs m0)
  gotR : GotApart (reg m0 .rdi) 296
  gotV : GotApart (reg m0 .r9) 24
  frame : ProveFrame S m0
  frameOff : ∀ p, InRegions proveRo p → ¬ E.Writes m0.dmem p ∧ ¬ TableMem dt p
  plan : PW (planOf program)
  statics : ExecOnceStatics σ0 m0.dmem (TranscriptTier.stackRegion m0 S) (ExecuteWith.objs m0)
  staticsOff : ∀ p, InRegions ProverX64V3Clmul.Execute.ExecOnce.staticRegions p → ¬ E.Writes m0.dmem p ∧ ¬ TableMem dt p
  stack : StackOffLive σ0 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  table : DlogTableAt σ0 m0.dmem dt
  tableOff : ∀ p, TableMem dt p → ¬ scratchRet m0 S p ∧ ¬ InRegions (ExecuteWith.objs m0) p ∧ ¬ E.Bytes m0.dmem p
  state : E.State σ0 m0
  off : E.Off S (ExecuteWith.objs m0 ++ bl) σ0 m0 m0.dmem

/-- **The runtime past the entry**, at `σ1` in `d`: what it owns, it could take from the entry (`Src`). -/
def RtS [Kraken.Labels] (rt : Runtime) (E : PoolEnv) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ GotSlots σ1 d.dmem ∧ ∀ p, σ1.own p → Src E σ0 m0 p

/-- **The state between the function's calls**, in `d`: the runtime at `σ1`, the pool `E1`, `TABLE` in the state
`dt1`, the blocks `hd` handed out. What the runtime owns, the new live blocks, `TABLE`'s, the scratches' new lines
and `hd` come from the entry's memory (`Src`), so `Leaves` composes. -/
structure Now [Kraken.Labels] (rt : Runtime) (E : PoolEnv) (dt : Option GPowHdr) (σ0 : RtState) (m0 : MachineData)
    (σ1 : RtState) (E1 : PoolEnv) (dt1 : Option GPowHdr) (hd : List HeapBlock) (d : MachineData) : Prop where
  df : d.df = false
  hole : HoleKept m0 d
  rt : RtS rt E σ0 m0 σ1 d
  live : ∀ b ∈ σ1.live, b ∈ σ0.live ∨ ∀ i < b.2, Src E σ0 m0 (b.1 + BitVec.ofNat 64 i)
  keeps : ∀ b ∈ σ0.live, b ∉ E.sc.blocks E.T → b ∈ σ1.live
  table : DlogTableAt σ1 d.dmem dt1
  step : TableStep dt dt1
  tabSrc : ∀ b ∈ tableNew dt dt1, ∀ i < b.2, Src E σ0 m0 (b.1 + BitVec.ofNat 64 i)
  tabOff : ∀ p, TableMem dt1 p → ¬ E1.Bytes d.dmem p ∧ ¬ InRegions hd p
  on : E1.On E.cell E.tb E.sc.off
  state : E1.State σ1 d
  bytes : ∀ p, E1.Bytes d.dmem p → ¬ σ1.own p ∧ ¬ InRegions hd p ∧ (E.Bytes m0.dmem p ∨ Src E σ0 m0 p)
  writes : ∀ p, E1.Writes d.dmem p → E.Writes m0.dmem p ∨ Src E σ0 m0 p
  same : E.T ≤ E1.T ∧ ∀ i < E.T, E1.sc.tbs i = E.sc.tbs i
  lineSrc : ∀ b ∈ E1.sc.blocks E1.T, b ∈ E.sc.blocks E.T ∨ ∀ i < b.2, Src E σ0 m0 (b.1 + BitVec.ofNat 64 i)
  out : hd.Nodup ∧ ∀ b ∈ hd, 0 < b.2 ∧ b ∈ σ1.live ∧ ∀ i < b.2, Src E σ0 m0 (b.1 + BitVec.ofNat 64 i)
  lines : ∀ b ∈ hd, b ∉ E1.sc.blocks E1.T

/-! ## Membership in the regions' lists -/

theorem mem_objs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈
    [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

theorem mem_objs_si (m0 : MachineData) : (reg m0 .rsi, 216) ∈
    [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem mem_objs_r8 (m0 : MachineData) : (reg m0 .r8, 48) ∈
    [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem mem_rs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈ [(reg m0 .rdi, 296), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem mem_frameRs_res (m0 : MachineData) : (reg m0 .rdi, 296) ∈ frameRs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem mem_frameRs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈ frameRs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

/-! ## Ranges -/

/-- A byte that was not unmapped at the entry is data memory there. -/
theorem isSome_of_not_unm {m0 : MachineData} {a : BitVec 64} (h : ¬Unm m0 a) :
    (m0.dmem.get? a).isSome := by
  unfold Unm at h
  cases hq : m0.dmem.get? a <;> simp_all

/-- A byte in a mapped range is data memory. -/
theorem mapped_of_inRange {d : DataMem} {b a : BitVec 64} {n : Nat} (hm : Mapped d b n)
    (h : InRange b n a) : (d.get? a).isSome := by
  have he : b + BitVec.ofNat 64 (a - b).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact BitVec.sub_add_cancel a b
  rw [← he]
  exact hm _ h

/-- A byte of a caller's object: data memory, not the runtime's, off the call's stack. -/
theorem callerObjs_byte [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat}
    {L : List (BitVec 64 × Nat)} (h : CallerObjs σ m S L) {q : BitVec 64 × Nat} (hq : q ∈ L)
    {p : BitVec 64} (hp : InRange q.1 q.2 p) :
    (m.dmem.get? p).isSome ∧ ¬σ.own p ∧ ¬scratchRet m S p := by
  obtain ⟨hm, hnw, ho⟩ := h q hq
  rw [inRange_iff hnw] at hp
  obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
  exact ⟨hm i hi, (ho i hi).1, (ho i hi).2⟩

/-- **A byte of the executor's read-only data**: data memory, none of the runtime's, of the stack
region or of an object, when those do not wrap. -/
theorem statics_byte [Host] {σ : RtState} {d : DataMem} {stk : BitVec 64 × Nat}
    {objs : List (BitVec 64 × Nat)} (h : ExecOnceStatics σ d stk objs) {p : BitVec 64}
    (hp : InRegions ProverX64V3Clmul.Execute.ExecOnce.staticRegions p) : (d.get? p).isSome ∧ ¬σ.own p ∧
      (NoWrap stk.1 stk.2 → ¬InRange stk.1 stk.2 p) ∧
      ∀ o ∈ objs, NoWrap o.1 o.2 → ¬InRange o.1 o.2 p := by
  obtain ⟨r, hr, hin⟩ := hp
  have off : NoWrap r.1 r.2 → ∀ {o : BitVec 64 × Nat}, NoWrap o.1 o.2 → Apart r.1 r.2 o.1 o.2 →
      ¬InRange o.1 o.2 p := fun hnw o hnwo hap hq ↦ by
    rw [inRange_iff hnw] at hin
    rw [inRange_iff hnwo] at hq
    unfold Apart at hap
    omega
  have hb : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt d a bs → Mapped d a bs.length :=
    fun hb i hi ↦ by rw [hb i hi]; rfl
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨mapped_of_inRange (h.mapped r hr) hin, h.notOwned p ⟨r, hr, hin⟩,
      fun hnw ↦ off (h.noWrap r hr) hnw (h.offStack r hr),
      fun o ho hnw ↦ off (h.noWrap r hr) hnw (h.offObjs r hr o ho)⟩
  · refine ⟨?_, h.ro.notOwned p ⟨r, hr, hin⟩,
      fun hnw ↦ off (h.ro.noWrap r hr) hnw (h.ro.offStack r hr),
      fun o ho hnw ↦ off (h.ro.noWrap r hr) hnw (h.ro.offObjs r hr o ho)⟩
    simp only [execOnceRoRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact mapped_of_inRange (hb h.ro.tmpl) hin
    · exact mapped_of_inRange (hb h.ro.key) hin
    · exact mapped_of_inRange (hb h.ro.pool.1) hin
    · exact mapped_of_inRange (hb (h.ro.plan _ List.mem_cons_self).1) hin
    · exact mapped_of_inRange (hb (h.ro.plan _ (List.mem_cons_of_mem _ List.mem_cons_self)).1) hin

/-- A byte of a range that does not wrap. -/
theorem inRange_of {b : BitVec 64} {n i : Nat} (hnw : NoWrap b n) (hi : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) :=
  (inRange_iff hnw).mpr (range_of_addr hnw hi)

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : PoolEnv} {dt : Option GPowHdr} {m0 : MachineData}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- The facts, from the contract's precondition. -/
theorem In.of_pre {I : PoolEnv → Nat → MachineData → Prop}
    (h : Form.ExecuteWithPre (Form.poolVocab I) PR rt S σ0 E dt x PW program bl m0) :
    In PR rt S σ0 E dt x PW program bl m0 := by
  obtain ⟨h1, h2, ⟨p1, -, p3, p4, p5, p6, p7, p8, p9⟩, h4, h5, h6, h7, h8, h9, r, h11, h12⟩ := h
  exact
    { rt := h1, df := h2, prog := p1, blLive := p3, blOff := p4, blObjs := p5, slice := p6, wit := p7, len := p8
      pub := p9, cap0 := h4, len0 := h5, objsOk := h6, disj := h7, gotR := h8, gotV := h9, frame := r.frame
      frameOff := r.frameOff, plan := r.plan, statics := r.statics, staticsOff := r.staticsOff, stack := r.stack
      table := r.table, tableOff := r.tableOff, state := h11 m0 rfl, off := h12 }

/-! ## Where bytes come from -/

/-- A line's byte is one a dispatch writes. -/
theorem line_writes {E1 : PoolEnv} {d : DataMem} {b : HeapBlock} (hb : b ∈ E1.sc.blocks E1.T) {p : BitVec 64}
    (h : InRange b.1 b.2 p) : E1.Writes d p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact .inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩)))

/-- What the runtime may take is outer memory, or was not data memory. -/
theorem Src.out {a : BitVec 64} (h : Src E σ0 m0 a) : Out E dt σ0 S m0 a ∨ Unm m0 a := by
  rcases h with h | h | ⟨b, hb, h⟩
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl (line_writes hb h))))

/-- The runtime's own, or no data memory. -/
theorem Src.own_unm {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) : Src E σ0 m0 a := h.imp_right .inl

/-- A source's byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : Out E dt σ0 S m0 a ∨ Unm m0 a) (he : Ent E dt σ0 S m0 a) : False := by
  rcases h with h | h
  · exact he.2 h
  · have := he.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A line with room is a live block** at the entry. -/
theorem In.line_live (H : In PR rt S σ0 E dt x PW program bl m0) {b : HeapBlock} (hb : b ∈ E.sc.blocks E.T)
    (h0 : 0 < b.2) : b ∈ σ0.live := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  rw [List.mem_range] at hi
  have hp : 0 < (E.sc.lines i).2 := Nat.pos_of_ne_zero fun h ↦ by
    unfold ProverAsm.Runtime.lineBlock at h0
    simp [h] at h0
  rcases H.state with ⟨-, h⟩ | ⟨hT, h⟩
  · exact (h.2.1.1.2.2.2.1 i hi).2.1 hp
  · exact (h.2.2.1.2.2.2.2.2.2.2.2.1 i (by omega)).2.1 hp

/-- **A block live at the entry, no scratch's line, holds a byte that the runtime cannot take.** -/
theorem In.live_not_src (H : In PR rt S σ0 E dt x PW program bl m0) {b : HeapBlock} (hb : b ∈ σ0.live)
    (hn : b ∉ E.sc.blocks E.T) {i : Nat} (hi : i < b.2) : ¬Src E σ0 m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hla1, hla2, hla3⟩ := H.rt.2.2.1
  obtain ⟨hm, hnw, -⟩ := hla3 b hb
  rintro (h | h | ⟨b', hb', h⟩)
  · exact hla1 b hb i hi h
  · have := hm i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · have hl' : b' ∈ σ0.live := H.line_live hb' (by unfold InRange at h; omega)
    exact Apart.not_inRange (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hla2 hb hl' fun e ↦ hn (e ▸ hb')) hnw
      (hla3 b' hl').2.1 hi h

/-- **A byte of the call's stack or of a caller's object**: data memory, none the runtime may take, none a dispatch
reads or writes, none of `TABLE`'s. -/
theorem In.mine (H : In PR rt S σ0 E dt x PW program bl m0) {a : BitVec 64}
    (h : scratchRet m0 S a ∨ InRegions (objs m0) a) : (m0.dmem.get? a).isSome ∧ ¬Src E σ0 m0 a ∧
      ¬E.Bytes m0.dmem a ∧ ¬TableMem dt a := by
  have hb : ¬E.Bytes m0.dmem a := fun hb ↦ by
    obtain ⟨-, h1, h2⟩ := H.off.1 a hb
    exact h.elim h1 fun ⟨r, hr, hp⟩ ↦ h2 ⟨r, List.mem_append_left _ hr, hp⟩
  have hm : (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
    rcases h with h | ⟨r, hr, hp⟩
    · obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
      unfold scratchRet at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
      exact stack_ok H.rt (by omega) (by omega)
    · obtain ⟨h1, h2, -⟩ := callerObjs_byte H.objsOk hr hp
      exact ⟨h1, h2⟩
  refine ⟨hm.1, ?_, hb, fun ht ↦ ?_⟩
  · rintro (hs | hs | ⟨b, hb', hs⟩)
    · exact hm.2 hs
    · have := hm.1
      unfold Unm at hs
      rw [Option.isNone_iff_eq_none.mp hs] at this
      cases this
    · exact hb (.inr (line_writes hb' hs))
  · obtain ⟨h1, h2, -⟩ := H.tableOff a ht
    exact h.elim h1 h2

/-! ## Bytes that stay -/

/-- The program's 216 bytes and the public input. -/
theorem In.fix_obj (H : In PR rt S σ0 E dt x PW program bl m0) {q : BitVec 64 × Nat}
    (hq : q ∈ [(reg m0 .rsi, 216), (reg m0 .r8, 48)]) {i : Nat} (hi : i < q.2) :
    Fix E dt σ0 S m0 (q.1 + BitVec.ofNat 64 i) := by
  have hq' : q ∈ objs m0 := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact mem_objs_si m0
    · rw [List.mem_singleton] at hq
      subst hq
      exact mem_objs_r8 m0
  obtain ⟨hm, hnw, ho⟩ := H.objsOk q hq'
  obtain ⟨-, -, h3, h4⟩ := H.mine (.inr ⟨q, hq', inRange_of hnw hi⟩)
  have hp := H.disj.2
  simp only [objs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
  refine ⟨hm i hi, (ho i hi).1, (ho i hi).2, fun hv ↦ ?_, fun h ↦ h3 (.inr h), h4⟩
  have hnv := (H.objsOk _ (mem_objs_v m0)).2.1
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Apart.not_inRange hp.2.1.2 hnw hnv hi hv
  · rw [List.mem_singleton] at hq
    subst hq
    exact Apart.not_inRange hp.2.2.1 hnw hnv hi hv

/-- The program's blocks. -/
theorem In.fix_blk (H : In PR rt S σ0 E dt x PW program bl m0) {b : HeapBlock} (hb : b ∈ bl) {i : Nat}
    (hi : i < b.2) : Fix E dt σ0 S m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hla1, -, hla3⟩ := H.rt.2.2.1
  obtain ⟨hm, hnw, -⟩ := hla3 b (H.blLive b hb)
  have hr := inRange_of hnw hi
  exact ⟨hm i hi, hla1 b (H.blLive b hb) i hi, (H.blOff b hb i hi).1,
    fun hv ↦ H.blObjs _ ⟨b, hb, hr⟩ ⟨_, mem_rs_v m0, hv⟩,
    fun h ↦ (H.off.1 _ (.inr h)).2.2 ⟨b, List.mem_append_right _ hb, hr⟩, (H.blOff b hb i hi).2⟩

/-- The read-only data a dispatch reads. -/
theorem In.fix_ro (H : In PR rt S σ0 E dt x PW program bl m0) {p : BitVec 64} (hp : InRegions proveRo p) :
    Fix E dt σ0 S m0 p := by
  have hr : ProveUninitReads E.cell E.tb E.sc m0.dmem p :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))
  obtain ⟨h1, h2, h3⟩ := H.off.1 p (.inl (.inr hr))
  refine ⟨?_, h1, h2, fun hv ↦ h3 ⟨_, List.mem_append_left _ (mem_objs_v m0), hv⟩, (H.frameOff p hp).1,
    (H.frameOff p hp).2⟩
  rcases H.state with ⟨-, h⟩ | ⟨-, h⟩
  · exact h.2.2.2.2.2.2.2 p (.inr hr)
  · exact h.2.2.2.2.2.2.2.2.2.2 p hr

/-- The read-only data `execute_once` reads. -/
theorem In.fix_st (H : In PR rt S σ0 E dt x PW program bl m0) {p : BitVec 64}
    (hp : InRegions ProverX64V3Clmul.Execute.ExecOnce.staticRegions p) :
    Fix E dt σ0 S m0 p := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  obtain ⟨h1, h2, h3, h4⟩ := statics_byte H.statics hp
  refine ⟨h1, h2, h3 ?_, h4 _ (mem_objs_v m0) (H.objsOk _ (mem_objs_v m0)).2.1, (H.staticsOff p hp).1,
    (H.staticsOff p hp).2⟩
  unfold NoWrap TranscriptTier.stackRegion
  simp only
  rw [rsp_sub hS0]
  omega

/-- Each region of the read-only data is not empty and does not wrap. -/
theorem static_pos (H : In PR rt S σ0 E dt x PW program bl m0) {r : BitVec 64 × Nat}
    (hr : r ∈ ProverX64V3Clmul.Execute.ExecOnce.staticRegions) :
    0 < r.2 ∧ NoWrap r.1 r.2 := by
  rcases List.mem_append.mp hr with hr | hr
  · refine ⟨?_, H.statics.noWrap r hr⟩
    rcases segRunImage_cases hr with h | rfl
    · exact h.1
    · exact Nat.succ_pos _
  · exact ⟨(execOnceRo_ro hr).1, H.statics.ro.noWrap r hr⟩

/-- A byte that stays is none the runtime may take. -/
theorem Fix.not_src {a : BitVec 64} (h : Fix E dt σ0 S m0 a) : ¬Src E σ0 m0 a := by
  rintro (hs | hs | ⟨b, hb, hs⟩)
  · exact h.2.1 hs
  · have := h.1
    unfold Unm at hs
    rw [Option.isNone_iff_eq_none.mp hs] at this
    cases this
  · exact h.2.2.2.2.1 (line_writes hb hs)

/-! ## The frame -/

/-- The frame's base, in numbers. -/
theorem base_toNat (hS0 : frameSize ≤ (rspOf m0).toNat) :
    (base m0).toNat = (rspOf m0).toNat - frameSize := rsp_sub hS0

/-- A byte of the outer stack is on the call's stack. -/
theorem scratchRet_of_out (hS : frameSize ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a) : scratchRet m0 S a := by
  unfold scratchRet
  unfold InRange at h ⊢
  omega

/-- A frame byte is on the call's stack. -/
theorem scratchRet_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A byte of a range of the frame is on the call's stack. -/
theorem scratchRet_of_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {o n : Nat}
    (hon : o + n ≤ frameSize + 8) {p : BitVec 64} (h : InRange (base m0 + BitVec.ofNat 64 o) n p) :
    scratchRet m0 S p := by
  have hn : 0 < n := by unfold InRange at h; omega
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hfs : frameSize = 672 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := p) (n := frameSize + 8) (by omega)
    (by omega)
  exact scratchRet_frame hrt hS hi

/-- A range off the call's stack is apart from the frame. -/
theorem apart_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (base m0) (frameSize + 8) b n := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  by_contra h
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  apply hoff j hj
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- Two ranges with no common byte are apart. -/
theorem apart_of_regionsApart {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (hnw : NoWrap b n) (hnw' : NoWrap b' n')
    (h : ∀ p, InRange b n p → ¬ InRange b' n' p) : Apart b n b' n' := by
  by_contra hc
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hc
  unfold NoWrap at hnw hnw'
  exact h a ((inRange_iff (by omega)).mpr ⟨h1, h2⟩) ((inRange_iff (by omega)).mpr ⟨h3, h4⟩)

/-- A frame byte is the function's. -/
theorem ent_frame (H : In PR rt S σ0 E dt x PW program bl m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : Ent E dt σ0 S m0 (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := H.mine (.inl (scratchRet_frame H.rt hS hi))
  refine ⟨h1, ?_⟩
  rintro (h | h | h | h)
  · exact h2 (.inl h)
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb] at h
    omega
  · exact h3 (.inr h)
  · exact h4 h

/-- **A byte of a caller's object is the function's.** -/
theorem ent_obj (H : In PR rt S σ0 E dt x PW program bl m0) (hS : frameSize ≤ S) {q : BitVec 64 × Nat}
    (hq : q ∈ objs m0) {i : Nat} (hi : i < q.2) : Ent E dt σ0 S m0 (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, ho⟩ := H.objsOk q hq
  obtain ⟨h1, h2, h3, h4⟩ := H.mine (.inr ⟨q, hq, inRange_of hnw hi⟩)
  refine ⟨h1, ?_⟩
  rintro (h | h | h | h)
  · exact h2 (.inl h)
  · exact (ho i hi).2 (scratchRet_of_out hS h)
  · exact h3 (.inr h)
  · exact h4 h

/-- **The regions of every cut**: not wrapping, the function's, pairwise apart. -/
theorem frame_facts (H : In PR rt S σ0 E dt x PW program bl m0) (hS : frameSize ≤ S) :
    (∀ q ∈ frameRs m0, NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent E dt σ0 S m0 (q.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun q q' ↦ Apart q.1 q.2 q'.1 q'.2 := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwr, hor⟩ := H.objsOk _ (List.mem_cons_self ..)
  obtain ⟨-, hnwv, hov⟩ := H.objsOk _ (mem_objs_v m0)
  have hp := H.disj.2
  simp only [objs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by unfold NoWrap; omega, fun i hi ↦ ent_frame H hS hi⟩,
      ⟨hnwr, fun i hi ↦ ent_obj H hS (q := (reg m0 .rdi, 296)) (List.mem_cons_self ..) hi⟩,
      ⟨hnwv, fun i hi ↦ ent_obj H hS (q := (reg m0 .r9, 24)) (mem_objs_v m0) hi⟩⟩
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨apart_frame H.rt hS (by decide) fun j hj ↦ (hor j hj).2,
        apart_frame H.rt hS (by decide) fun j hj ↦ (hov j hj).2⟩, hp.1.2.2⟩

/-! ## The cuts' regions -/

section
variable {k : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 frameSize []

theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  unfold g0
  rw [entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 frameSize r

theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, frameSize + 8), (g0 m0 5, 296), (g0 m0 9, 24)] = _
  rw [g0, entryG_low (by decide), entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 frameSize 17, frameSize + 8), (fixedG m0 frameSize Reg64.rdi.idx, 296),
    (fixedG m0 frameSize Reg64.r9.idx, 24)] = _
  rw [fixedG_reg, fixedG_reg]
  rfl

/-- **The regions of a cut past the entry** are `frameRs`. -/
theorem mk_regions {i ret : Nat} {words : List Write} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize O H (mk i words ret) P g st) :
    (mk i words ret).regions g = frameRs m0 := by
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show [(g 17, frameSize + 8), (g 5, 296), (g 9, 24)] = _
  rw [h17, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi,
    show g 9 = reg m0 .r9 from hA.fixed.regs .r9]
  rfl

/-- The ranges a walk may write: the frame below the return address, the result, the `Vec`. -/
def okq (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 24))

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0 {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a)
    (hnw : NoWrap (base m0) (frameSize + 8)) (hnwr : NoWrap (reg m0 .rdi) 296)
    (hnwv : NoWrap (reg m0 .r9) 24) : W0 m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  unfold NoWrap at hnw hnwr hnwv
  rcases q with ⟨_ | _ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inl ?_)
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inr ?_)
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega

/-- **The function's writable bytes are its own**: on its stack or an object's; none of a GOT slot's. -/
theorem w0_facts (H : In PR rt S σ0 E dt x PW program bl m0) (hS : frameSize ≤ S) {a : BitVec 64} (h : W0 m0 a) :
    (scratchRet m0 S a ∨ InRegions (objs m0) a) ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      (scratch m0 S a ∨ InRange (reg m0 .rdi) 296 a ∨ InRange (reg m0 .r9) 24 a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hgoff⟩ := id H.rt
  have hb := base_toNat (m0 := m0) (by omega)
  rcases h with h | h | h
  · rw [inRange_iff (by omega)] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (n := frameSize) h.1 h.2
    have hs := scratchRet_frame H.rt hS (i := i) (by omega)
    refine ⟨.inl hs, fun l hl j hj he ↦ hgoff l hl j hj (he ▸ hs), .inl ?_⟩
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
    omega
  · exact ⟨.inr ⟨_, List.mem_cons_self .., h⟩, fun l hl j hj he ↦ H.gotR l hl j hj (he ▸ h), .inr (.inl h)⟩
  · exact ⟨.inr ⟨_, mem_objs_v m0, h⟩, fun l hl j hj he ↦ H.gotV l hl j hj (he ▸ h), .inr (.inr h)⟩

/-- A callee's stack is the function's call stack. -/
theorem scratchRet_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  rw [inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte of a callee's stack is on the function's. -/
theorem scratch_ret (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (h : scratch d Sc a) : scratchRet m0 S a :=
  scratchRet_callee hrt hS hd (by unfold scratch at h; unfold scratchRet InRange at *; omega)

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {rs : List (BitVec 64 × Nat)} (he : rs = frameRs m0) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent E dt σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts H hS).1 _ (List.mem_of_getElem? h)

theorem entry_wf (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts H hS
  exact wfro_of (by rw [he]; exact fun q hq ↦ (h1 q hq).1)
    (by rw [he]; exact fun q hq i hi ↦ ((h1 q hq).2 i hi).1) (by rw [he]; exact h2)

/-- The frame's region in an environment whose regions are `frameRs`. -/
theorem region0 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl

/-- The result's region. -/
theorem region1 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[1]? = some (reg m0 .rdi, 296) := by rw [he]; rfl

/-- The `Vec`'s region. -/
theorem region2 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[2]? = some (reg m0 .r9, 24) := by rw [he]; rfl

/-- The frame's base in such an environment. -/
theorem base0 {env : Env} (he : env.regions = frameRs m0) : env.base 0 = base m0 :=
  Env.base_eq (region0 he)

end

/-! ## The state between the calls -/

section
variable {σ1 : RtState} {E1 : PoolEnv} {dt1 : Option GPowHdr} {hd : List HeapBlock} {d d' : MachineData}

/-- `TABLE`'s memory is what it was, or came from the entry's memory. -/
theorem tab_src (hs : TableStep dt dt1)
    (hn : ∀ b ∈ tableNew dt dt1, ∀ i < b.2, Src E σ0 m0 (b.1 + BitVec.ofNat 64 i)) {p : BitVec 64}
    (h : TableMem dt1 p) : TableMem dt p ∨ Src E σ0 m0 p := by
  rcases h with h | ⟨g, rfl, b, hb, h⟩
  · exact .inl (.inl h)
  · cases dt with
    | none =>
      refine .inr ?_
      have := hn b hb _ h
      rwa [show b.1 + BitVec.ofNat 64 (p - b.1).toNat = p by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this
    | some g' =>
      cases hs rfl
      exact .inl (.inr ⟨g, rfl, b, hb, h⟩)

/-- **The entry's state.** -/
theorem In.now (H : In PR rt S σ0 E dt x PW program bl m0) : Now rt E dt σ0 m0 σ0 E dt [] m0 where
  df := H.df
  hole := HoleKept.refl _
  rt := ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1, fun _ h ↦ .inl h⟩
  live := fun _ h ↦ .inl h
  keeps := fun _ h _ ↦ h
  table := H.table
  step := fun _ ↦ rfl
  tabSrc := fun b hb ↦ by rw [tableNew_self] at hb; cases hb
  tabOff := fun p hp ↦ ⟨(H.tableOff p hp).2.2, fun ⟨_, h, _⟩ ↦ by cases h⟩
  on := ⟨rfl, rfl, rfl⟩
  state := H.state
  bytes := fun p hp ↦ ⟨(H.off.1 p hp).1, (fun ⟨_, h, _⟩ ↦ nomatch h), .inl hp⟩
  writes := fun _ h ↦ .inl h
  same := ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩
  lineSrc := fun _ h ↦ .inl h
  out := ⟨List.nodup_nil, fun _ h ↦ by cases h⟩
  lines := fun _ h ↦ by cases h

/-- **A byte of the function's stack or objects, in the state**: none the runtime owns, none a dispatch reads or
writes, none of `TABLE`'s, none of the blocks' handed out. -/
theorem Now.mine (N : Now rt E dt σ0 m0 σ1 E1 dt1 hd d) (H : In PR rt S σ0 E dt x PW program bl m0) {a : BitVec 64}
    (h : scratchRet m0 S a ∨ InRegions (objs m0) a) :
    ¬σ1.own a ∧ ¬E1.Bytes d.dmem a ∧ ¬TableMem dt1 a ∧ ¬InRegions hd a := by
  obtain ⟨-, h2, h3, h4⟩ := H.mine h
  refine ⟨fun ho ↦ h2 (N.rt.2.2.2 a ho), fun hb ↦ (N.bytes a hb).2.2.elim h3 h2,
    fun ht ↦ (tab_src N.step N.tabSrc ht).elim h4 h2, fun ⟨b, hb, hp⟩ ↦ h2 ?_⟩
  have := (N.out.2 b hb).2.2 _ hp
  rwa [show b.1 + BitVec.ofNat 64 (a - b.1).toNat = a by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this

/-- **The state across the function's own writes.** -/
theorem Now.walk (N : Now rt E dt σ0 m0 σ1 E1 dt1 hd d) (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) (hdf : d'.df = d.df) (hk0 : Kept m0.dmem d.dmem) (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) : Now rt E dt σ0 m0 σ1 E1 dt1 hd d' := by
  have hm : ∀ {a}, W0 m0 a → ¬σ1.own a ∧ ¬E1.Bytes d.dmem a ∧ ¬TableMem dt1 a ∧ ¬InRegions hd a :=
    fun h ↦ N.mine H (w0_facts H hS h).1
  have hs : E1.Same d.dmem d'.dmem := fun q hq ↦ hso q fun hw ↦ (hm hw).2.1 (.inl hq)
  have hh : HoleKept d d' := HoleKept.of_sameOutside hso fun p hp ↦ hk0 p (H.mine (w0_facts H hS hp).1).1
  exact
    { N with
      df := hdf.trans N.df
      hole := N.hole.trans hh
      rt := ⟨rt.inv_frame σ1 _ _ N.rt.1 fun a ha ↦ hso a fun hw ↦ (hm hw).1 ha,
        ProverX64V3Clmul.Runtime.LiveApart.of_kept N.rt.2.1 hk,
        ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside N.rt.2.2.1 hso
          (fun l hl i hi h ↦ (w0_facts H hS h).2.1 l hl i hi rfl), N.rt.2.2.2⟩
      table := ProverX64V3Clmul.Hints.DlogTableAt.of_agree N.table hk fun p hp ↦ hso p fun hw ↦ (hm hw).2.2.1 hp
      state := PoolEnv.State.keep N.state hs hk hh
      tabOff := fun p hp ↦ ⟨fun hb ↦ (N.tabOff p hp).1 ((PoolEnv.bytes_congr hs p).mp hb), (N.tabOff p hp).2⟩
      bytes := fun p hp ↦ N.bytes p ((PoolEnv.bytes_congr hs p).mp hp)
      writes := fun p hp ↦ N.writes p ((PoolEnv.writes_congr hs p).mp hp) }

/-- The state with fewer blocks named. -/
theorem Now.sub {hd' : List HeapBlock} (N : Now rt E dt σ0 m0 σ1 E1 dt1 hd d) (h : hd'.Sublist hd) :
    Now rt E dt σ0 m0 σ1 E1 dt1 hd' d := by
  have hr : ∀ p, InRegions hd' p → InRegions hd p := fun p ⟨b, hb, hp⟩ ↦ ⟨b, h.subset hb, hp⟩
  exact
    { N with
      tabOff := fun p hp ↦ ⟨(N.tabOff p hp).1, fun hi ↦ (N.tabOff p hp).2 (hr p hi)⟩
      bytes := fun p hp ↦ ⟨(N.bytes p hp).1, fun hi ↦ (N.bytes p hp).2.1 (hr p hi), (N.bytes p hp).2.2⟩
      out := ⟨N.out.1.sublist h, fun b hb ↦ N.out.2 b (h.subset hb)⟩
      lines := fun b hb ↦ N.lines b (h.subset hb) }

/-- What a callee's dispatches write is outer memory, or was not data memory. -/
theorem Now.writes_out (N : Now rt E dt σ0 m0 σ1 E1 dt1 hd d) {p : BitVec 64} (h : E1.Writes d.dmem p) :
    Out E dt σ0 S m0 p ∨ Unm m0 p :=
  (N.writes p h).elim (fun h ↦ .inl (.inr (.inr (.inl h)))) Src.out

end

end

end

end ProverX64V3Clmul.Shim.ExecuteWith
