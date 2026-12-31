module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.Reach
public meta import ProverX64V3Clmul.Shim.ProveExec.Sites.Reach
public import ProverX64V3Clmul.Shim.ProveExec.Sites.PadZero
public import ProverX64V3Clmul.Runtime.DispKit.ColdHead
import ProverAsm.Heavy

/-!
# From the pad tail's writes to its inline loop (1050 to 1178)

`pad_frame` (`Sites/Reach`) ends at 1050 with the pad tail's job in the frame. Then the code tests `IN_TASK` and sets it, tests `TOPOLOGY`, counts the
chunks, and goes to the inline loop (1178) with at most one chunk or one thread, to the publication (1066) with more, or past the tail (1552) with no word.

- `PadAt`: what the pad tail's `memset`s need at a state: the runtime with its stack, the job's words in the frame, the slice;
- `PadAt.pass`: it survives a stretch that writes the call's stack, `IN_TASK`, `TOPOLOGY` and what `TOPOLOGY`'s setup writes (`SetupKept`);
- `pad_warm`: the route with `TOPOLOGY` detected;
- `pad_cold`: the route that calls `TOPOLOGY`'s setup (1466), in a process with no pool (`PadCold`), or a stop of the
  setup (`SetupStops`);
- `pad_first`: from 1178, the first chunk zero (`pad_enter`, `pad_zero`).

The first dispatch of the function tests `TOPOLOGY` before (215) and calls its setup there (1300), so a run from the entry takes `pad_warm` here.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.DispKit (SetupStops ColdCall TopoInitPre TopoInitPost callS coldOk jmpOk AtSetupCall cold_call)
open ProverX64V3Clmul.Shim.Drop (apart_of_off)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)
open ProverX64V3Clmul.Trace (eval_load)

@[expose] public section

/-! ## The blocks -/

/-- The registers that the stretch keeps. -/
abbrev cutRegs : List Reg64 := [.rsp, .rbp, .r12, .r13, .r14]

/-- `1050` to `1053`: the test of `IN_TASK` (region 1), at the address in the frame's word 128. -/
theorem c1 : Runs (sl pe 1050 3) (init [2208, 1] [(.rsp, .ptr 0 0)] [] [] [(.load 0 128 8, 1, 0)]) fun S' x =>
    x = .cond (.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))) ".LCpuProveExecution_238" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rax = some (.load 0 128 8) ∧ Keeps [.rbp, .r12, .r13, .r14] S' := by
  decide +kernel

/-- `1053` to `1057`: `IN_TASK` (region 0) set, and the test of `TOPOLOGY`'s `Once` word (region 1). -/
theorem c2 : Runs (sl pe 1053 4) (init [1, 20] [(.rax, .ptr 0 0)] [(topologyLabel, 1)]) fun S' x =>
    x = .cond (.not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))) ".LCpuProveExecution_239" ∧
    S'.mem = [⟨0, 0, 1, .lit 1⟩] ∧ Keeps cutRegs S' := by
  decide +kernel

/-- `1057` to `1062`: the chunks' count, and the test for more than one. -/
theorem c3 : Runs (sl pe 1057 5) (init []) fun S' x =>
    x = .cond (.cmp .ult .W64 (.reg .r14) (.lit 65537)) ".LCpuProveExecution_190" ∧ S'.mem = [] ∧ Keeps cutRegs S' ∧
    S'.reg .rbx = some (.bin .shr .W64 (.bin .add .W64 (.reg .r14) (.lit 65535)) (.lit 16)) := by
  decide +kernel

/-- `1062` to `1066`: the test for more than one thread, on `TOPOLOGY` (region 0). -/
theorem c4 : Runs (sl pe 1062 4) (init [20] [] [(topologyLabel, 0)]) fun S' x =>
    x = .cond (.or (.cmp .ult .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))
      (.cmp .eq .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))) ".LCpuProveExecution_190" ∧
    S'.mem = [] ∧ Keeps (.rbx :: cutRegs) S' := by
  decide +kernel

/-- `1175` to `1178`: the test for no word. -/
theorem c5 : Runs (sl pe 1175 3) (init []) fun S' x =>
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)) ".LCpuProveExecution_250" ∧
    S'.mem = [] ∧ Keeps (.rbx :: cutRegs) S' := by
  decide +kernel

theorem cut_code : pe[1057]? = some (.label ".LCpuProveExecution_166") ∧ pe[1175]? = some (.label ".LCpuProveExecution_190") ∧
    pe[1464]? = some (.label ".LCpuProveExecution_239") ∧ pe[1552]? = some (.label ".LCpuProveExecution_250") := by
  decide +kernel

/-- The registers that the setup's call keeps. -/
abbrev setupRegs : List Reg64 := [.rbp, .r12, .r13, .r14]

/-- The setup's call (1464 to 1466) and the jump back (1467 to 1057). -/
def setupOk : Bool :=
  (run pe [(1467, 1057)] [] 1464 (callS 16)).any (coldOk topologyInitLabel setupRegs 1467) &&
    (run pe [(1467, 1057)] [1057] 1467 (callS 16)).any (jmpOk 1057 setupRegs)

theorem setup_ok : setupOk = true := by decide +kernel

theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-! ## What the pad tail needs -/

/-- What the stretch may write of the program: `IN_TASK`, `TOPOLOGY`, and what its setup writes beside it. -/
def padObjs : List Obj := .cell (inTaskDtpoffLabel, 1) :: .static (topologyLabel, 24) :: topoObjs

/-- **What the pad tail's `memset`s need** at the state `m`, for `n` words at `base`: the runtime at `σ` with `S + 8` bytes of stack; the frame's first
2208 bytes; the job's words in it (`pad_frame`); the slice, off the stack and the runtime. -/
structure PadAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (base : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  rt : RtPre rt (S + 8) σ m
  align : (rspOf m).toNat % 16 = 0
  df : m.df = false
  frame : FrameOk m
  got : GotApart (rspOf m) 2208
  slice : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 1344#64) 8 base.toNat
  chunk : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 1352#64) 8 65536
  len : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 1360#64) 8 n
  env : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 2192#64) 8 (rspOf m + 240#64).toNat
  view : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 2200#64) 8 (rspOf m + 1344#64).toNat
  job : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 320#64) 8 (rspOf m + 2192#64).toNat
  map : Mapped m.dmem base (8 * n)
  noWrap : NoWrap base (8 * n)
  off : ∀ q, InRange base (8 * n) q → ¬ scratchRet m (S + 8) q ∧ ¬ σ.own q

/-- The frame's first 2208 bytes and the slice are not the runtime's, and none of `padObjs`. -/
def PadOff [Kraken.Labels] (σ : RtState) (tb base : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  ∀ q, InRange (rspOf m) 2208 q ∨ InRange base (8 * n) q → ¬ σ.own q ∧ ∀ o ∈ padObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q

/-- **A process with no pool and `TOPOLOGY` not detected** at the pad tail: the image `I`, the dispatcher's thread-locals at `tb` and its scratch's line
(`ColdAt`), the `Once` word as the image holds it, and the stack off the image and the line. -/
structure PadCold [Kraken.Labels] (I : Image) (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat)
    (m : MachineData) : Prop where
  cold : ColdAt I rt σ tb off line m
  once : ProverAsm.Runtime.WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3
  stack : ∀ q, scratchRet m (S + 8) q → ¬ InRegions (imageRegions I tb) q ∧ ¬ InRange (lineBlock line).1 (lineBlock line).2 q

/-- **The ends of the stretch** with `T` threads: the inline loop, the publication, or past the tail. -/
def PadEnd [Host] (k n T : Nat) (s : MachineState) : Prop :=
  (s.pc = Host.addrOf (k + 1178) ∧ 0 < n ∧ (n ≤ 65536 ∨ T = 1) ∧ (reg s.data .rbx).toNat = (n + 65535) / 65536) ∨
    (s.pc = Host.addrOf (k + 1066) ∧ 65536 < n ∧ 2 ≤ T ∧ (reg s.data .rbx).toNat = (n + 65535) / 65536) ∨
    (s.pc = Host.addrOf (k + 1552) ∧ n = 0)

/-- **The state at an end**, since the state `m0` at 1050: `PadAt` holds, what the stretch wrote, `IN_TASK` set, `T` threads. -/
structure PadDone [Host] (k : Nat) (rt : Runtime) (S : Nat) (tb base : BitVec 64) (n : Nat) (σ : RtState) (m0 : MachineData) (σ' : RtState) (T : Nat)
    (s : MachineState) : Prop where
  pad : PadAt rt S σ' base n s.data
  kept : SetupKept (S + 8) σ σ' tb padObjs m0 s.data
  topo : TopologyAt T s.data.dmem
  inTask : ProverAsm.Runtime.WordAt s.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1
  rsp : rspOf s.data = rspOf m0
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg s.data r = reg m0 r
  pc : PadEnd k n T s

end

public section

/-! ## Bytes -/

private theorem add_sub_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem mem_byte {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) : (d.get? q).isSome := by
  have := h _ hq
  rwa [add_sub_off] at this

private theorem some_none {α : Type} {o : Option α} (h : o.isSome) (h' : o.isNone) : False := by
  cases o <;> simp at h h'

/-- The callee's stack lies in the caller's. -/
private theorem scr_sub {m m' : MachineData} {S : Nat} (h : StackOk m (S + 8)) (hr : rspOf m' = rspOf m - 8#64) {p : BitVec 64}
    (hp : scratchRet m' S p) : scratchRet m (S + 8) p := by
  have h1 := h.1
  have h2 := h.2.1
  unfold scratchRet InRange at *
  rw [hr, BitVec.sub_sub, show 8#64 + BitVec.ofNat 64 S = BitVec.ofNat 64 (S + 8) by
    rw [BitVec.ofNat_add, BitVec.add_comm]] at hp
  omega

/-- The 16 bytes below RSP are the stack's. -/
private theorem low_scr {m : MachineData} {S : Nat} (h : StackOk m (S + 8)) (hS : 8 ≤ S) {p : BitVec 64} (hp : InRange (rspOf m - 16#64) 16 p) :
    scratchRet m (S + 8) p := by
  refine scratchRet_mono h (show 16 ≤ S + 8 by omega) ?_
  unfold scratchRet InRange at *
  show (p - (rspOf m - 16#64)).toNat < 16 + 8
  omega

/-- A frame word off the return address's slot is off the stack below. -/
private theorem frame_scr {m : MachineData} {S j : Nat} (h : StackOk m (S + 8)) (hn : NoWrap (rspOf m) 2208) (h8 : 8 ≤ j) (hj : j < 2208) :
    ¬ scratchRet m (S + 8) (rspOf m + BitVec.ofNat 64 j) := by
  have h1 := h.1
  unfold NoWrap at hn
  unfold scratchRet InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S n T : Nat} {σ σ' : RtState} {tb base : BitVec 64} {m m' : MachineData}

/-- **The stretch keeps what the pad tail needs.** -/
theorem PadAt.pass (h : PadAt rt S σ base n m) (hoff : PadOff σ tb base n m) (hr : rspOf m' = rspOf m) (hdf : m'.df = false)
    (hrt : RtAt rt σ' m'.dmem) (k : SetupKept (S + 8) σ σ' tb padObjs m m') : PadAt rt S σ' base n m' := by
  have hst := h.rt.1
  have W : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 2208 → ProverAsm.Runtime.WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) 8 v →
      ProverAsm.Runtime.WordAt m'.dmem (rspOf m' + BitVec.ofNat 64 o) 8 v := fun {o v} h8 ho hw => by
    rw [hr]
    refine hw.of_agree fun i hi => ?_
    rw [ProverAsm.Runtime.add_ofNat_add]
    have hin : InRange (rspOf m) 2208 (rspOf m + BitVec.ofNat 64 (o + i)) := ProverAsm.Runtime.inRange_add (by omega)
    exact k.same _ (h.frame.1 _ (by omega)) (hoff _ (.inl hin)).1 (frame_scr hst h.frame.2 (by omega) (by omega)) (hoff _ (.inl hin)).2
  have own' : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun q hm ho hx => (k.own q hx).elim ho (some_none hm)
  have scr : ∀ q, scratchRet m' (S + 8) q ↔ scratchRet m (S + 8) q := fun q => by unfold scratchRet; rw [hr]
  have smap : ∀ q, scratchRet m (S + 8) q → (m.dmem.get? q).isSome := fun q hq => mem_byte hst.2.2 hq
  exact {
    rt := ⟨⟨by rw [hr]; exact hst.1, by rw [hr]; exact hst.2.1, fun i hi => by
        rw [hr]
        exact k.kept _ (hst.2.2 i hi) (h.rt.2.2.2.1 _ (ProverAsm.Runtime.inRange_add hi))⟩, hrt.1, hrt.2.1,
      fun q hq => own' q (smap q ((scr q).1 hq)) (h.rt.2.2.2.1 q ((scr q).1 hq)), hrt.2.2,
      fun l hl i hi hq => h.rt.2.2.2.2.2 l hl i hi ((scr _).1 hq)⟩
    align := by rw [hr]; exact h.align
    df := hdf
    frame := by
      unfold FrameOk
      rw [hr]
      exact ⟨fun i hi => k.kept _ (h.frame.1 i hi) (hoff _ (.inl (ProverAsm.Runtime.inRange_add hi))).1, h.frame.2⟩
    got := by rw [hr]; exact h.got
    slice := W (o := 1344) (by decide) (by decide) h.slice
    chunk := W (o := 1352) (by decide) (by decide) h.chunk
    len := W (o := 1360) (by decide) (by decide) h.len
    env := by
      have := W (o := 2192) (by decide) (by decide) h.env
      rwa [← hr] at this
    view := by
      have := W (o := 2200) (by decide) (by decide) h.view
      rwa [← hr] at this
    job := by
      have := W (o := 320) (by decide) (by decide) h.job
      rwa [← hr] at this
    map := fun i hi => k.kept _ (h.map i hi) (hoff _ (.inr (ProverAsm.Runtime.inRange_add hi))).1
    noWrap := h.noWrap
    off := fun q hq => ⟨fun hx => (h.off q hq).1 ((scr q).1 hx), own' q (mem_byte h.map hq) (h.off q hq).2⟩ }

/-- `TOPOLOGY`'s first 20 bytes are data memory once it is detected. -/
theorem topo_map {d : DataMem} (h : TopologyAt T d) : Mapped d (addrOf topologyLabel) 20 := fun i hi => by
  obtain ⟨_, _, h1, h2, h3, -⟩ := h
  rcases Nat.lt_or_ge i 8 with h' | h'
  · exact h1.1 i h'
  rcases Nat.lt_or_ge i 16 with h'' | h''
  · have := h2.1 (i - 8) (by omega)
    rwa [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 (i - 8) = addrOf topologyLabel + BitVec.ofNat 64 (8 + (i - 8)) from
      ProverAsm.Runtime.add_ofNat_add _ 8 _, show 8 + (i - 8) = i by omega] at this
  · have := h3.1 (i - 16) (by omega)
    rwa [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 (i - 16) = addrOf topologyLabel + BitVec.ofNat 64 (16 + (i - 16)) from
      ProverAsm.Runtime.add_ofNat_add _ 16 _, show 16 + (i - 16) = i by omega] at this

omit [Kraken.Labels] in
/-- Areas that share no byte are apart. -/
private theorem apart_of {a b : BitVec 64} {i j : Nat} (ha : NoWrap a i) (hb : NoWrap b j) (hi : 0 < i) (hj : 0 < j)
    (h : ∀ q, InRange a i q → ¬ InRange b j q) : Apart a i b j :=
  apart_of_off ha hb hi hj fun _ ht hq => h _ (ProverAsm.Runtime.inRange_add ht) hq

omit [Kraken.Labels] in
private theorem noWrap_one (a : BitVec 64) : NoWrap a 1 := by
  unfold NoWrap
  have := a.isLt
  omega

omit [Kraken.Labels] in
private theorem inTask_pad : Obj.cell (inTaskDtpoffLabel, 1) ∈ padObjs := List.mem_cons_self

omit [Kraken.Labels] in
private theorem inTask_mem : Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs := by decide +kernel

end

section
variable [Host] {I : Image} {rt : Runtime} {S n T k : Nat} {σ : RtState} {tb base : BitVec 64} {st : MachineState}

/-- **1050 to the test of `TOPOLOGY`** (1057, or 1464 where it is not detected): `IN_TASK` is set, nothing else is written. `v` is the `Once` word. -/
theorem pad_task (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1050)) (hF : FrameOk st.data) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hoff : ∀ q, InRange (rspOf st.data) 2208 q → ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q)
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 128#64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    (h0 : ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) (hm : Mapped st.data.dmem (addrOf topologyLabel) 20) {v : Nat}
    (hv : ProverAsm.Runtime.WordAt st.data.dmem (addrOf topologyLabel + 16#64) 4 v) (hv4 : v < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun s => (v = 0 → s.pc = Host.addrOf (k + 1057)) ∧ (v ≠ 0 → s.pc = Host.addrOf (k + 1464)) ∧
      (∀ r ∈ cutRegs, reg s.data r = reg st.data r) ∧ s.data.df = st.data.df ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1) ∧
      ProverAsm.Runtime.WordAt s.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1) st := by
  generalize hit : tb + addrOf inTaskDtpoffLabel = it at *
  obtain ⟨S1, x1, hx1, rfl, hm1, hsp1, hax1, hk1⟩ := c1
  have hwf1 := wf_fr2 hF h0.1 (noWrap_one it) (apart_of hF.2 (noWrap_one it) (by decide) (by decide) hoff)
  have hld : (Env.ofMachine st.data [(rspOf st.data, 2208), (it, 1)] (fun _ => 0) 0).load 0 128 8 = it :=
    (load_at (r := 0) rfl hw).trans (ofNat_toNat64 _)
  refine blkE hp hx1 (by decide) (by decide) nofun hwf1 (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨hld.trans (BitVec.add_zero _).symm, trivial⟩) hpc fun s1 M1 hpc1 => ?_
  have e0 : (Sym.load 1 0 1).eval (Env.ofMachine st.data [(rspOf st.data, 2208), (it, 1)] (fun _ => 0) 0) = BitVec.ofNat 64 0 :=
    eval_load (by rw [Env.base_ofMachine st.data _ (fun _ => 0) 0 (r := 1) rfl, BitVec.add_zero]; exact h0)
  have hc1 : (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))).eval (Env.ofMachine st.data [(rspOf st.data, 2208), (it, 1)] (fun _ => 0) 0) =
      false := by
    show (!CmpOp.apply .eq .W8 ((Sym.load 1 0 1).eval _) (BitVec.ofNat 64 0)) = false
    rw [e0]
    decide
  simp only [PcOk, hc1, Bool.false_eq_true, ite_false] at hpc1
  have hd1 : s1.data.dmem = st.data.dmem := M1.dmem_eq hwf1 hm1
  have hr1 : ∀ r ∈ cutRegs, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (M1.regs _ _ hsp1).trans (BitVec.add_zero _)
    · exact M1.regs _ _ (hk1 r hr)
  have hrax : s1.data.regs.get64 .rax = it := (M1.regs _ _ hax1).trans hld
  -- the store and the test of `TOPOLOGY`
  have hreg : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI topology_obj)
  have hnt : NoWrap (addrOf topologyLabel) 20 := ProverX64V3Clmul.DispKit.noWrap_le (hl.noWrap hreg) (show 20 ≤ 24 by decide)
  have hap : Apart it 1 (addrOf topologyLabel) 20 := apart_of (noWrap_one it) hnt (by decide) (by decide) fun q hq hq' =>
    obj_disjoint hl (setupObj_in hI inTask_mem) (setupObj_in hI topology_obj) nofun (by rw [← hit] at hq; exact hq)
      (Nat.lt_of_lt_of_le hq' (show 20 ≤ 24 by decide))
  obtain ⟨S2, x2, hx2, rfl, hm2, hk2⟩ := c2
  have hwf2 : (Env.ofMachine s1.data [(it, 1), (addrOf topologyLabel, 20)] (fun _ => 0) 0).WF :=
    ProverX64V3Clmul.Shim.Drop.wf_of_list (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by rw [hd1]; exact h0.1, noWrap_one it⟩
      · exact ⟨by rw [hd1]; exact hm, hnt⟩) (List.pairwise_pair.mpr hap)
  refine blkE hp hx2 (by decide) (by decide) nofun hwf2 (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrax.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, trivial⟩ trivial trivial) hpc1 fun s2 M2 hpc2 => ?_
  have e1 : (Sym.load 1 16 4).eval (Env.ofMachine s1.data [(it, 1), (addrOf topologyLabel, 20)] (fun _ => 0) 0) = BitVec.ofNat 64 v :=
    eval_load (by rw [Env.base_ofMachine s1.data _ (fun _ => 0) 0 (r := 1) rfl]; show ProverAsm.Runtime.WordAt s1.data.dmem _ _ _; rw [hd1]; exact hv)
  have hc2 : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))).eval
      (Env.ofMachine s1.data [(it, 1), (addrOf topologyLabel, 20)] (fun _ => 0) 0) = !decide (v = 0) := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.load 1 16 4).eval _) ((Sym.load 1 16 4).eval _)) (BitVec.ofNat 64 0)) = _
    rw [e1, ProverX64V3Clmul.DispKit.eq32_and_self, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt hv4]
  simp only [PcOk, hc2] at hpc2
  refine .done _ ⟨fun h => ?_, fun h => ?_, fun r hr => (M2.regs _ _ (hk2 r hr)).trans (hr1 r hr), M2.df.trans M1.df, fun q hq => M2.kept hwf2 q (by
    show (s1.data.dmem.get? q).isSome
    rw [hd1]
    exact hq), fun q hq => ?_, ?_⟩
  · simpa only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] using hpc2
  · simp only [h, decide_false, Bool.not_false, ite_true] at hpc2
    exact hpc2.trans (hp.label cut_code.2.2.1)
  · refine (M2.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hb, h1, h2⟩ => hq ?_).trans (by show s1.data.dmem.get? q = _; rw [hd1])
    rw [hm2, List.mem_singleton] at hw'
    subst hw'
    cases hb
    rw [Runtime.inRange_iff (noWrap_one it)]
    simp only [Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · have := wordAt_of_write M2 (r := 0) (o := 0) (n := 1) (v := .lit 1) (x := 1) rfl (by decide) (by rw [hm2]; decide) rfl
    rwa [BitVec.add_zero] at this

/-- **From 1057 to an end**: nothing is written. -/
theorem pad_count (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1057)) (h14 : (reg st.data .r14).toNat = n) (hn : 8 * n ≤ 2 ^ 64)
    (hT : TopologyAt T st.data.dmem) (hT' : T < 2 ^ 64) (hnt : NoWrap (addrOf topologyLabel) 20) :
    Eventually (step1 Host.exe) (fun s => s.data.dmem = st.data.dmem ∧ s.data.df = st.data.df ∧ (∀ r ∈ cutRegs, reg s.data r = reg st.data r) ∧
      PadEnd k n T s) st := by
  obtain ⟨S1, x1, hx1, rfl, hm1, hk1, hbx1⟩ := c3
  refine blkE hp hx1 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc fun s1 M1 hpc1 => ?_
  have hd1 : s1.data.dmem = st.data.dmem := M1.dmem_eq (Env.wf_nil _ _ _) hm1
  have hr1 : ∀ r ∈ cutRegs, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => M1.regs _ _ (hk1 r hr)
  have e14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 n := by rw [← h14]; exact (ofNat_toNat64 _).symm
  have hbx : (reg s1.data .rbx).toNat = (n + 65535) / 65536 := by
    rw [show reg s1.data .rbx = _ from M1.regs _ _ hbx1]
    have hs : shiftCount .W64 (BitVec.ofNat 64 16) = 16 := rfl
    show (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 65535)) (BitVec.ofNat 64 16)).toNat = _
    rw [e14]
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hc1 : (SBool.cmp .ult .W64 (.reg .r14) (.lit 65537)).eval (Env.ofMachine st.data [] (fun _ => 0) 0) = decide (n < 65537) := by
    show CmpOp.apply .ult .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 65537) = _
    rw [e14]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, BitVec.ult, decide_eq_true_iff, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  simp only [PcOk, hc1] at hpc1
  -- at 1175: no word, or the inline loop
  have fin : ∀ {s : MachineState}, s.pc = Host.addrOf (k + 1175) → s.data.dmem = st.data.dmem → s.data.df = st.data.df →
      (∀ r ∈ cutRegs, s.data.regs.get64 r = st.data.regs.get64 r) → (reg s.data .rbx).toNat = (n + 65535) / 65536 → (n ≤ 65536 ∨ T = 1) →
      Eventually (step1 Host.exe) (fun s => s.data.dmem = st.data.dmem ∧ s.data.df = st.data.df ∧ (∀ r ∈ cutRegs, reg s.data r = reg st.data r) ∧
        PadEnd k n T s) s := fun {s} hpcs hd hdf hr hb hsm => by
    obtain ⟨S3, x3, hx3, rfl, hm3, hk3⟩ := c5
    refine blkE hp hx3 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpcs fun s3 M3 hpc3 => ?_
    have hd3 : s3.data.dmem = st.data.dmem := (M3.dmem_eq (Env.wf_nil _ _ _) hm3).trans hd
    have hr3 : ∀ r ∈ cutRegs, reg s3.data r = reg st.data r := fun r hr' => (M3.regs _ _ (hk3 r (List.mem_cons_of_mem _ hr'))).trans (hr r hr')
    have hc3 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval (Env.ofMachine s.data [] (fun _ => 0) 0) =
        decide (n = 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (s.data.regs.get64 .r14) (s.data.regs.get64 .r14)) (BitVec.ofNat 64 0) = _
      rw [hr .r14 (by simp), e14]
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    simp only [PcOk, hc3] at hpc3
    refine .done _ ⟨hd3, M3.df.trans hdf, hr3, ?_⟩
    by_cases h0 : n = 0
    · simp only [h0, decide_true, ite_true] at hpc3
      exact .inr (.inr ⟨hpc3.trans (hp.label cut_code.2.2.2), h0⟩)
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hpc3
      refine .inl ⟨hpc3, Nat.pos_of_ne_zero h0, hsm, ?_⟩
      rw [show reg s3.data .rbx = _ from M3.regs _ _ (hk3 .rbx (by simp))]
      exact hb
  by_cases hsm : n < 65537
  · simp only [hsm, decide_true, ite_true] at hpc1
    exact fin (hpc1.trans (hp.label cut_code.2.1)) hd1 M1.df hr1 hbx (.inl (by omega))
  simp only [hsm, decide_false, Bool.false_eq_true, ite_false] at hpc1
  -- the threads
  have hmt := topo_map hT
  obtain ⟨perf, eff, t1, t2, -, rfl, hpos⟩ := hT
  obtain ⟨S2, x2, hx2, rfl, hm2, hk2⟩ := c4
  have hwf2 : (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0).WF :=
    ProverX64V3Clmul.Shim.Drop.wf_of_list (fun x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨by rw [hd1]; exact hmt, hnt⟩) (List.pairwise_singleton _ _)
  refine blkE hp hx2 (by decide) (by decide) nofun hwf2 (match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial) hpc1 fun s2 M2 hpc2 => ?_
  have hd2 : s2.data.dmem = st.data.dmem := (M2.dmem_eq hwf2 hm2).trans hd1
  have hr2 : ∀ r ∈ cutRegs, s2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    (M2.regs _ _ (hk2 r (List.mem_cons_of_mem _ hr))).trans (hr1 r hr)
  have hb2 : (reg s2.data .rbx).toNat = (n + 65535) / 65536 := by
    rw [show reg s2.data .rbx = _ from M2.regs _ _ (hk2 .rbx (by simp))]
    exact hbx
  have l1 : (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0).load 0 0 8 = BitVec.ofNat 64 perf :=
    load_at (r := 0) (o := 0) rfl (by rw [hd1, BitVec.add_zero]; exact t1)
  have l2 : (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0).load 0 8 8 = BitVec.ofNat 64 eff :=
    load_at (r := 0) (o := 8) rfl (by rw [hd1]; exact t2)
  have hc2 : (SBool.or (.cmp .ult .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))
      (.cmp .eq .W64 (.bin .add .W64 (.load 0 8 8) (.load 0 0 8)) (.lit 1))).eval
      (Env.ofMachine s1.data [(addrOf topologyLabel, 20)] (fun _ => 0) 0) = decide (perf + eff = 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (Env.load _ 0 8 8) (Env.load _ 0 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (Env.load _ 0 8 8) (Env.load _ 0 0 8)) (BitVec.ofNat 64 1)) = _
    rw [l1, l2]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, BitVec.ult, decide_eq_true_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  simp only [PcOk, hc2] at hpc2
  by_cases h1 : perf + eff = 1
  · simp only [h1, decide_true, ite_true] at hpc2
    exact fin (hpc2.trans (hp.label cut_code.2.1)) hd2 (M2.df.trans M1.df) hr2 hb2 (.inr h1)
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hpc2
    exact .done _ ⟨hd2, M2.df.trans M1.df, hr2, .inr (.inl ⟨hpc2, by omega, by omega, hb2⟩)⟩

/-! ## The routes -/

omit [Host] in
/-- The runtime's state stays where memory is the same. -/
theorem rtAt_same [Kraken.Labels] {rt : Runtime} {σ : RtState} {d d' : DataMem} (h : RtAt rt σ d) (hs : ∀ q, d'.get? q = d.get? q) : RtAt rt σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun q _ => hs q, LiveApart.of_kept h.2.1 fun q hq => by rw [hs q]; exact hq,
    GotSlots.of_sameOutside h.2.2 (W := fun _ => False) (fun q _ => hs q) fun _ _ _ _ hf => hf⟩

omit [Host] in
theorem topo_same [Kraken.Labels] {T : Nat} {d d' : DataMem} (h : TopologyAt T d) (hs : ∀ q, d'.get? q = d.get? q) : TopologyAt T d' := by
  obtain ⟨p, e, h1, h2, h3, h4⟩ := h
  exact ⟨p, e, h1.of_agree fun i _ => hs _, h2.of_agree fun i _ => hs _, h3.of_agree fun i _ => hs _, h4⟩

omit [Host] in
private theorem done_regs : ∀ r ∈ [Reg64.rbp, .r12, .r13], r ∈ setupRegs ∧ r ∈ cutRegs := by
  simp [setupRegs, cutRegs]

omit [Host] in
/-- `TOPOLOGY` outlasts the store to `IN_TASK`. -/
theorem topo_task [Kraken.Labels] {I : Image} {T : Nat} {tb : BitVec 64} {d d' : DataMem} (hl : ImageLink I tb) (hI : setupImage.Sub I) (hT : TopologyAt T d)
    (hso : SameOutside d d' (InRange (tb + addrOf inTaskDtpoffLabel) 1)) : TopologyAt T d' := by
  have key : ∀ {o i : Nat}, o + i < 24 → d'.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi => hso _ fun hq =>
    obj_disjoint hl (setupObj_in hI inTask_mem) (setupObj_in hI topology_obj) nofun hq (by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add hoi)
  obtain ⟨p, e, t1, t2, t3, t4⟩ := hT
  refine ⟨p, e, t1.of_agree fun i hi => ?_, t2.of_agree fun i hi => key (o := 8) (by omega), t3.of_agree fun i hi => key (o := 16) (by omega), t4⟩
  have := key (o := 0) (i := i) (by omega)
  rwa [BitVec.add_zero] at this

omit [Host] in
/-- The one byte of a one-byte area. -/
private theorem one_byte {a q : BitVec 64} (hq : InRange a 1 q) : q = a := by
  have := add_sub_off a q
  rw [show (q - a).toNat = 0 from Nat.lt_one_iff.1 hq] at this
  rw [← this]
  exact BitVec.add_zero _

omit [Host] in
/-- The store to `IN_TASK`, as `SetupKept`. -/
theorem kept_task [Kraken.Labels] {S : Nat} {σ : RtState} {tb : BitVec 64} {m m' : MachineData} (hm : Mapped m.dmem (tb + addrOf inTaskDtpoffLabel) 1)
    (hk : Kept m.dmem m'.dmem) (hso : SameOutside m.dmem m'.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1)) :
    SetupKept S σ σ tb padObjs m m' where
  same q _ _ _ hq := hso q (hq (.cell (inTaskDtpoffLabel, 1)) inTask_pad)
  kept q hq _ := hk q hq
  own _ hq := .inl hq
  new _ hb hb' := absurd hb hb'
  live _ hb := hb
  hole q _ hq := by
    rw [hso q fun hx => some_none (mem_byte hm hx) hq]
    exact hq

omit [Host] in
/-- The runtime's precondition outlasts the store to `IN_TASK`. -/
theorem rt_task [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {m m' : MachineData} (h : RtPre rt S σ m) (hr : rspOf m' = rspOf m)
    (hk : Kept m.dmem m'.dmem) (hso : SameOutside m.dmem m'.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1))
    (hown : ¬ σ.own (tb + addrOf inTaskDtpoffLabel)) (hg : GotApart (tb + addrOf inTaskDtpoffLabel) 1) : RtPre rt S σ m' := by
  refine RtPre.of_same h hr hk (W := InRange (tb + addrOf inTaskDtpoffLabel) 1) hso (fun q hq => ?_) hg
  rw [one_byte hq]
  exact hown

/-- **1050 to an end, `TOPOLOGY` detected**: no stop. `hl`, `hI`, `hoff`: the linked addresses, the frame and the slice off what a dispatch writes. -/
theorem pad_warm (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1050)) (h : PadAt rt S σ base n st.data)
    (h14 : (reg st.data .r14).toNat = n) (hl : ImageLink I tb) (hI : setupImage.Sub I) (hoff : PadOff σ tb base n st.data)
    (hown : ¬ σ.own (tb + addrOf inTaskDtpoffLabel))
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 128#64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    (h0 : ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) (hT : TopologyAt T st.data.dmem) (hT' : T < 2 ^ 64) :
    Eventually (step1 Host.exe) (PadDone k rt S tb base n σ st.data σ T) st := by
  have hreg : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI topology_obj)
  have hri : (tb + addrOf inTaskDtpoffLabel, 1) ∈ imageRegions I tb := Obj.region (setupObj_in hI inTask_mem)
  have hnt : NoWrap (addrOf topologyLabel) 20 := ProverX64V3Clmul.DispKit.noWrap_le (hl.noWrap hreg) (show 20 ≤ 24 by decide)
  have h3 : ProverAsm.Runtime.WordAt st.data.dmem (addrOf topologyLabel + 16#64) 4 0 := by
    obtain ⟨_, _, -, -, h, -⟩ := hT
    exact h
  refine Eventually.bind (pad_task hp hpc h.frame hl hI (fun q hq => (hoff q (.inl hq)).2 (.cell (inTaskDtpoffLabel, 1)) inTask_pad) hw h0 (topo_map hT) h3
    (by decide)) fun s1 ⟨p1, _, r1, d1, k1, o1, w1⟩ => ?_
  replace p1 := p1 rfl
  have hT1 : TopologyAt T s1.data.dmem := topo_task hl hI hT o1
  refine (pad_count (n := n) hp p1 (by rw [r1 .r14 (by simp)]; exact h14) (by have := h.noWrap; unfold NoWrap at this; omega) hT1 hT' hnt).mono
    fun s2 ⟨d2, f2, r2, e2⟩ => ?_
  have hrs : rspOf s2.data = rspOf st.data := (r2 .rsp (by simp)).trans (r1 .rsp (by simp))
  have hso : SameOutside st.data.dmem s2.data.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1) := by rw [d2]; exact o1
  have hkp : Kept st.data.dmem s2.data.dmem := by rw [d2]; exact k1
  have hK : SetupKept (S + 8) σ σ tb padObjs st.data s2.data := kept_task h0.1 hkp hso
  have hg : GotApart (tb + addrOf inTaskDtpoffLabel) 1 := hl.got (r := (tb + addrOf inTaskDtpoffLabel, 1)) hri
  have hrt : RtPre rt (S + 8) σ s2.data := rt_task h.rt hrs hkp hso hown hg
  have hP : PadAt rt S σ base n s2.data := h.pass hoff hrs (f2.trans (d1.trans h.df)) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ hK
  exact {
    pad := hP
    kept := hK
    topo := topo_same hT1 fun q => by rw [d2]
    inTask := by rw [d2]; exact w1
    rsp := hrs
    regs := fun r hr => (r2 r (done_regs r hr).2).trans (r1 r (done_regs r hr).2)
    pc := e2 }

/-- The setup's facts outlast the store to `IN_TASK`. -/
theorem PadCold.task {off : Nat} {line : BitVec 64 × Nat} {m m' : MachineData} (hC : PadCold I rt S σ tb off line m) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hr : rspOf m' = rspOf m) (hk : Kept m.dmem m'.dmem)
    (hso : SameOutside m.dmem m'.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1)) : PadCold I rt S σ tb off line m' := by
  have hri : (tb + addrOf inTaskDtpoffLabel, 1) ∈ imageRegions I tb := Obj.region (setupObj_in hI inTask_mem)
  have hreg : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI topology_obj)
  refine ⟨hC.cold.same hl hI hk (fun q hq => hso q fun hx => ?_) fun q hq => ?_, hC.once.of_agree fun i hi => hso _ fun hx => ?_, fun q hq => hC.stack q ?_⟩
  · rcases hq with hq | ⟨-, hq⟩ | ⟨l, hl', hq⟩
    · exact ((hC.cold.image _ hri).2 q hx).1 hq
    · refine hq ?_
      have := add_sub_off (tb + addrOf inTaskDtpoffLabel) q
      rw [show (q - (tb + addrOf inTaskDtpoffLabel)).toNat = 0 from Nat.lt_one_iff.1 hx] at this
      rw [← this]
      exact BitVec.add_zero _
    · exact hl.got hri l hl' _ hq (by rwa [add_sub_off])
  · rw [hso q fun hx => some_none (mem_byte (hC.cold.image _ hri).1 hx) (hC.cold.hole q hq)]
    exact hC.cold.hole q hq
  · refine obj_disjoint hl (setupObj_in hI inTask_mem) (setupObj_in hI topology_obj) nofun hx ?_
    rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) from ProverAsm.Runtime.add_ofNat_add _ 16 _]
    exact ProverAsm.Runtime.inRange_add (show 16 + i < 24 by omega)
  · unfold scratchRet at hq ⊢
    rwa [hr] at hq

/-- **The setup's precondition at its entry** `m`, called at 1466 from the state `d`. -/
theorem setup_pre {off : Nat} {line : BitVec 64 × Nat} {d m : MachineData} (hS : 8 ≤ S) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hrt : RtPre rt (S + 8) σ d) (hal : (rspOf d).toNat % 16 = 0) (hdf : d.df = false) (hC : PadCold I rt S σ tb off line d)
    (A : AtSetupCall k 1467 (rspOf d - 16#64) setupRegs d m) : TopoInitPre rt S (ColdCall I rt S tb off line) σ m := by
  have hst := hrt.1
  have hreg : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI topology_obj)
  have hlow : ∀ q, InRange (rspOf d - 16#64) 16 q → scratchRet d (S + 8) q := fun q hq => low_scr hst hS hq
  have rm : rspOf m = rspOf d - 8#64 := by
    rw [A.rsp]
    bv_omega
  have scr : ∀ q, scratchRet m S q → scratchRet d (S + 8) q := fun q hq => scr_sub hst rm hq
  have hro : ∀ q, InRange (addrOf topologyLabel) 24 q → InRegions (imageRegions I tb) q := fun q hq => ⟨_, hreg, hq⟩
  have hcold : ColdAt I rt σ tb off line m := hC.cold.same hl hI A.kept (fun q hq => A.same q fun hx => by
    rcases hq with hq | ⟨hq, -⟩ | ⟨l, hl', hq⟩
    · exact hrt.2.2.2.1 q (hlow q hx) hq
    · exact (hC.stack q (hlow q hx)).1 hq
    · exact hrt.2.2.2.2.2 l hl' _ hq (by rw [add_sub_off]; exact hlow q hx)) fun q hq => by
    rw [A.same q fun hx => some_none (mem_byte hst.2.2 (hlow q hx)) (hC.cold.hole q hq)]
    exact hC.cold.hole q hq
  have hrtm : RtPre rt S σ m := RtPre.of_pushW_rt hrt (j := 8) rm (Kept.toRel A.kept) (W := InRange (rspOf d - 16#64) 16)
    (fun q hq => A.same q fun hx => hq (.inr hx)) (fun q hq => hrt.2.2.2.1 q (hlow q hq)) fun l hl' i hi hq => hrt.2.2.2.2.2 l hl' i hi (hlow _ hq)
  refine ⟨hrtm, (hcold.image _ hreg).1, hl.noWrap hreg, fun q hq hx => (hC.stack q (scr q hx)).1 (hro q hq), hl.got hreg, A.df.trans hdf, ?_, hcold,
    hC.once.of_agree fun i hi => A.same _ fun hx => (hC.stack _ (hlow _ hx)).1 (hro _ ?_), fun q hq => hC.stack q (scr q hq)⟩
  · have := hst.1
    rw [rm]
    bv_omega
  · rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) from ProverAsm.Runtime.add_ofNat_add _ 16 _]
    exact ProverAsm.Runtime.inRange_add (show 16 + i < 24 by omega)

/-- **`TOPOLOGY`'s setup** (1464 to 1467 and back to 1057): a stop of the setup, in any `Stp` that
takes the setups' stops, or `TOPOLOGY` detected, what it writes in `SetupKept`. -/
theorem pad_setup {Stp : MachineState → Prop} {off : Nat} (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) {line : BitVec 64 × Nat}
    (hset : SetupStops Stp rt tb off) (hspec : TopologyInitSpec rt S tb) (hS : 8 ≤ S) (hbS : rt.budget ≤ S) (hp : NativeRustcX64.Placed pe k)
    (hl : ImageLink I tb) (hI : setupImage.Sub I) (hpc : st.pc = Host.addrOf (k + 1464)) (hrt : RtPre rt (S + 8) σ st.data)
    (hal : (rspOf st.data).toNat % 16 = 0) (hdf : st.data.df = false) (hC : PadCold I rt S σ tb off line st.data) :
    Eventually (step1 Host.exe) (fun s => Stp s ∨ ∃ σ' T, T < 2 ^ 64 ∧ s.pc = Host.addrOf (k + 1057) ∧
      rspOf s.data = rspOf st.data ∧
      s.data.df = false ∧ (∀ r ∈ setupRegs, reg s.data r = reg st.data r) ∧ RtAt rt σ' s.data.dmem ∧ TopologyAt T s.data.dmem ∧
      SetupKept (S + 8) σ σ' tb (.static (topologyLabel, 24) :: topoObjs) st.data s.data) st := by
  have hst := hrt.1
  have hlow : ∀ q, InRange (rspOf st.data - 16#64) 16 q → scratchRet st.data (S + 8) q := fun q hq => low_scr hst hS hq
  have hlm : ∀ q, InRange (rspOf st.data - 16#64) 16 q → (st.data.dmem.get? q).isSome := fun q hq => mem_byte hst.2.2 (hlow q hq)
  have hok := setup_ok
  unfold setupOk at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨lv, hlv, ok1⟩ := any_some hok.1
  obtain ⟨lv', hlv', ok2⟩ := any_some hok.2
  have hnw : NoWrap (rspOf st.data - 16#64) 16 := by
    have := hst.1
    unfold NoWrap
    bv_omega
  have hQ : ∀ m m' : MachineData, ((∃ σ' T, TopoInitPost rt S (InStatics (topoStatics tb)) σ m m' σ' T) ∧ m'.df = false) →
      ∀ q, InRange (rspOf st.data - 16#64) 16 q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome := fun m m' ⟨⟨_, _, hpost⟩, _⟩ q hq hm =>
    hpost.1.keepOff q (hrt.2.2.2.1 q (hlow q hq)) hm
  have hc := cold_call hp hlv ok1 hlv' ok2 (hset.topoCold (line := line) hbS (hdk.up hbS).topology hspec hl hI σ) hQ (Nat.le_refl 16) hnw hpc
    (BitVec.sub_add_cancel _ _).symm (fun i hi => hlm _ (ProverAsm.Runtime.inRange_add hi)) fun m A => setup_pre hS hl hI hrt hal hdf hC A
  refine hc.mono fun s hs => hs.imp_right fun ⟨m, m', A, ⟨⟨σ', T, post⟩, hdf'⟩, p2, rsp2, mem2, regs2, df2⟩ => ?_
  obtain ⟨hp', hg, hlv2, htop, hlt, hh, hn2, -, -⟩ := post
  have rm : rspOf m = rspOf st.data - 8#64 := by
    rw [A.rsp]
    bv_omega
  have k2 : SetupKept S σ σ' tb (.static (topologyLabel, 24) :: topoObjs) m m' :=
    .of_post hp' rfl (fun q hq => hq.elim (fun hq => ⟨_, List.mem_cons_self, hq⟩) fun hq => by
      rw [topoStatics_eq] at hq
      obtain ⟨o, ho, hin⟩ := inStatics_objs hq
      exact ⟨o, List.mem_cons_of_mem _ ho, hin⟩) hg hn2 hlv2 hh
  have hsave : ∀ r ∈ setupRegs, calleeSaved r = true := by decide
  have hnone : ∀ q, (m.dmem.get? q).isNone → (st.data.dmem.get? q).isNone := fun q hq => by
    cases hx : st.data.dmem.get? q with
    | none => rfl
    | some _ => exact (some_none (A.kept q (by rw [hx]; rfl)) hq).elim
  refine ⟨σ', T, hlt, p2, rsp2.trans (BitVec.sub_add_cancel _ _), df2.trans hdf',
    fun r hr => (regs2 r hr).trans ((hp'.1.1 r (hsave r hr)).trans (A.regs r hr)), rtAt_same ⟨hp'.2.1, hp'.2.2.1, hp'.2.2.2.2.2.1⟩ mem2,
    topo_same htop mem2, ?_⟩
  exact {
    same := fun q hq ho hs hn => by
      rw [mem2 q, k2.same q (A.kept q hq) ho (fun hx => hs (scr_sub hst rm hx)) hn]
      exact A.same q fun hx => hs (hlow q hx)
    kept := fun q hq ho => by rw [mem2 q]; exact k2.kept q (A.kept q hq) ho
    own := fun q hq => (k2.own q hq).imp_right (hnone q)
    new := fun b hb hb' q hq => (k2.new b hb hb' q hq).imp_right (hnone q)
    live := k2.live
    hole := fun q hq hx => by
      rw [mem2 q]
      refine k2.hole q hq ?_
      rw [A.same q fun hy => some_none (hlm q hy) hx]
      exact hx }

omit [Host] in
/-- The store to `IN_TASK`, then the setup: what the two write. -/
theorem kept_both [Kraken.Labels] {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {m m1 m2 m' : MachineData} (hm : Mapped m.dmem (tb + addrOf inTaskDtpoffLabel) 1)
    (hr : rspOf m1 = rspOf m) (hk : Kept m.dmem m1.dmem) (hso : SameOutside m.dmem m1.dmem (InRange (tb + addrOf inTaskDtpoffLabel) 1))
    (k : SetupKept S σ σ' tb (.static (topologyLabel, 24) :: topoObjs) m1 m2) (hd : ∀ q, m'.dmem.get? q = m2.dmem.get? q) :
    SetupKept S σ σ' tb padObjs m m' := by
  have scr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq => by
    unfold scratchRet at hq ⊢
    rwa [hr] at hq
  have hnone : ∀ q, (m1.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq => by
    cases hx : m.dmem.get? q with
    | none => rfl
    | some _ => exact (some_none (hk q (by rw [hx]; rfl)) hq).elim
  exact {
    same := fun q hq ho hs hn => by
      rw [hd q, k.same q (hk q hq) ho (fun hx => hs (scr q hx)) fun o ho' => hn o (List.mem_cons_of_mem _ ho')]
      exact hso q (hn (.cell (inTaskDtpoffLabel, 1)) inTask_pad)
    kept := fun q hq ho => by rw [hd q]; exact k.kept q (hk q hq) ho
    own := fun q hq => (k.own q hq).imp_right (hnone q)
    new := fun b hb hb' q hq => (k.new b hb hb' q hq).imp_right (hnone q)
    live := k.live
    hole := fun q hq hx => by
      rw [hd q]
      refine k.hole q hq ?_
      rw [hso q fun hy => some_none (mem_byte hm hy) hx]
      exact hx }

omit [Host] in
private theorem topo_other : ∀ o ∈ Obj.static (topologyLabel, 24) :: topoObjs, o ∈ setupObjs ∧ Obj.cell (inTaskDtpoffLabel, 1) ≠ o := by decide +kernel

omit [Host] in
/-- `IN_TASK` stays set across the setup. -/
theorem inTask_after [Kraken.Labels] {I : Image} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {m m' : MachineData} (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (k : SetupKept S σ σ' tb (.static (topologyLabel, 24) :: topoObjs) m m')
    (hw : ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 1) (ho : ¬ σ.own (tb + addrOf inTaskDtpoffLabel))
    (hs : ¬ scratchRet m S (tb + addrOf inTaskDtpoffLabel)) : ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 1 := by
  have hin : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := ProverX64V3Clmul.DispKit.inRange_self _
  refine hw.of_agree fun i hi => ?_
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  rw [BitVec.add_zero]
  exact k.same _ (mem_byte hw.1 hin) ho hs fun o ho' =>
    obj_disjoint hl (setupObj_in hI inTask_mem) (setupObj_in hI (topo_other o ho').1) (topo_other o ho').2 hin

/-- **1050 to an end through `TOPOLOGY`'s setup**, in a process with no pool: a stop of the setup (`hset`: `Stp`
takes them), or an end. `hspec`: the setup's contract with `S` bytes of stack; `hdk`: no step sets the direction flag. -/
theorem pad_cold {Stp : MachineState → Prop} {off : Nat} (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) {line : BitVec 64 × Nat}
    (hset : SetupStops Stp rt tb off) (hspec : TopologyInitSpec rt S tb) (hS : 8 ≤ S) (hbS : rt.budget ≤ S) (hp : NativeRustcX64.Placed pe k)
    (hpc : st.pc = Host.addrOf (k + 1050)) (h : PadAt rt S σ base n st.data) (h14 : (reg st.data .r14).toNat = n) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hoff : PadOff σ tb base n st.data) (hC : PadCold I rt S σ tb off line st.data)
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 128#64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    (h0 : ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) :
    Eventually (step1 Host.exe) (fun s => Stp s ∨
      ∃ σ' T, T < 2 ^ 64 ∧ PadDone k rt S tb base n σ st.data σ' T s) st := by
  have hreg : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI topology_obj)
  have hri : (tb + addrOf inTaskDtpoffLabel, 1) ∈ imageRegions I tb := Obj.region (setupObj_in hI inTask_mem)
  have hnt : NoWrap (addrOf topologyLabel) 20 := ProverX64V3Clmul.DispKit.noWrap_le (hl.noWrap hreg) (show 20 ≤ 24 by decide)
  have hm24 : Mapped st.data.dmem (addrOf topologyLabel) 24 := (hC.cold.image _ hreg).1
  have hio : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → ¬ σ.own q := fun q hq => ((hC.cold.image _ hri).2 q hq).1
  refine Eventually.bind (pad_task hp hpc h.frame hl hI (fun q hq => (hoff q (.inl hq)).2 (.cell (inTaskDtpoffLabel, 1)) inTask_pad) hw h0
    (fun i hi => hm24 i (Nat.lt_of_lt_of_le hi (by decide))) hC.once (by decide)) fun s1 ⟨_, p1, r1, d1, k1, o1, w1⟩ => ?_
  replace p1 := p1 (by decide)
  have hrsp1 : rspOf s1.data = rspOf st.data := r1 .rsp (by simp)
  have hg : GotApart (tb + addrOf inTaskDtpoffLabel) 1 := hl.got (r := (tb + addrOf inTaskDtpoffLabel, 1)) hri
  have hrt1 : RtPre rt (S + 8) σ s1.data := rt_task h.rt hrsp1 k1 o1 (hio _ (ProverX64V3Clmul.DispKit.inRange_self _)) hg
  refine Eventually.bind (pad_setup hdk hset hspec hS hbS hp hl hI p1 hrt1 (by rw [hrsp1]; exact h.align)
      (d1.trans h.df) (hC.task hl hI hrsp1 k1 o1))
    fun s2 hs2 => ?_
  rcases hs2 with hs2 | ⟨σ', T, hlt, p2, rsp2, df2, regs2, hrt2, htop, k2⟩
  · exact .done _ (.inl hs2)
  have hr2 : ∀ r ∈ setupRegs, reg s2.data r = reg st.data r := fun r hr => (regs2 r hr).trans (r1 r (List.mem_cons_of_mem _ hr))
  refine (pad_count (n := n) hp p2 (by rw [hr2 .r14 (by simp)]; exact h14) (by have := h.noWrap; unfold NoWrap at this; omega) htop hlt hnt).mono
    fun s3 ⟨d3, f3, r3, e3⟩ => .inr ⟨σ', T, hlt, ?_⟩
  have hrs : rspOf s3.data = rspOf st.data := (r3 .rsp (by simp)).trans (rsp2.trans hrsp1)
  have hK : SetupKept (S + 8) σ σ' tb padObjs st.data s3.data := kept_both h0.1 hrsp1 k1 o1 k2 fun q => by rw [d3]
  have hin : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := ProverX64V3Clmul.DispKit.inRange_self _
  have hit : ProverAsm.Runtime.WordAt s3.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1 := by
    rw [d3]
    exact inTask_after hl hI k2 w1 (hio _ hin) fun hx => (hC.stack _ (by unfold scratchRet at hx ⊢; rwa [hrsp1] at hx)).1 ⟨_, hri, hin⟩
  have hP : PadAt rt S σ' base n s3.data := h.pass hoff hrs (f3.trans df2) (by rw [d3]; exact hrt2) hK
  exact {
    pad := hP
    kept := hK
    topo := by rw [d3]; exact htop
    inTask := hit
    rsp := hrs
    regs := fun r hr => (r3 r (done_regs r hr).2).trans (hr2 r (done_regs r hr).1)
    pc := e3 }

/-! ## The first chunk -/

/-- **The first chunk after 1178**: the code enters the inline loop and calls `memset` on it; at the return (1226) it is zero. So the premises of `pad_zero`
hold together at 1186 on each route to 1178. -/
theorem pad_first (hp : NativeRustcX64.Placed pe k) (hpc : st.pc = Host.addrOf (k + 1178)) (h : PadAt rt S σ base n st.data) (h0 : 0 < n)
    (hbx : (reg st.data .rbx).toNat = (n + 65535) / 65536) (hspec : MemsetSpec rt S) :
    Eventually (step1 Host.exe) (fun callee => callee.pc = Kraken.label! "memset" ∧ retOf callee.data = Host.addrOf (k + 1226) ∧
      reg callee.data .rdi = base ∧ (reg callee.data .rdx).toNat = 8 * min 65536 n ∧
      Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1226) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
        BytesAt s.data.dmem base (List.replicate (8 * min 65536 n) 0)) callee) st := by
  have hmem : "memset" ∈ runtimeSyms := by decide
  obtain ⟨hg, hgn, -⟩ := h.rt.2.2.2.2.1.1 _ hmem
  refine Eventually.bind (pad_enter hp hpc h.frame h.job hg hgn (apart_of_off h.frame.2 hgn (by decide) (by decide) fun t ht hq => ?_))
    fun s ⟨p1, d1, f1, r1, b1, r14, r15, rbp⟩ => ?_
  · refine h.got _ hmem _ hq ?_
    rw [add_sub_off]
    exact ProverAsm.Runtime.inRange_add ht
  have scr : ∀ q, scratchRet s.data (S + 8) q ↔ scratchRet st.data (S + 8) q := fun q => by unfold scratchRet; rw [r1]
  have hrt : RtPre rt (S + 8) σ s.data := RtPre.of_same h.rt (W := fun _ => False) r1 (by rw [d1]; exact fun _ h => h) (by rw [d1]; exact fun _ _ => rfl)
    (fun _ h => h.elim) fun _ _ _ _ h => h
  have := pad_zero rt S k σ s base n 0 hp p1 hrt (by rw [r1]; exact h.align) (f1.trans h.df) (by rw [d1, r1]; exact h.slice) (by rw [d1, r1]; exact h.chunk)
    (by rw [d1, r1]; exact h.len) (by rw [d1, r1]; exact h.env) (by rw [d1, r1]; exact h.view) (by rw [b1]; exact hbx) (by rw [r1]; exact r14)
    (by rw [r15]; rfl) rbp (by omega) (by rw [d1]; exact h.map) h.noWrap (fun q hq => ⟨fun hx => (h.off q hq).1 ((scr q).1 hx), (h.off q hq).2⟩) hspec
  simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero] at this
  exact this.mono fun _ ⟨⟨c1, _, c3, _⟩, _, _, c4, _, c5, c6⟩ => ⟨c1, c3, c4, c5, c6.mono fun _ ⟨a, b, c, d, _⟩ => ⟨a, b.trans r1, c, d⟩⟩

end

end

#guard_axioms pad_warm
#guard_axioms pad_cold
#guard_axioms pad_first

end ProverX64V3Clmul.Shim.ProveExec.Sites
