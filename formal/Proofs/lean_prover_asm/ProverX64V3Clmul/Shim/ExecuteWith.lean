module

public import ProverX64V3Clmul.Shim.ExecuteWithKit
public import ProverAsm.Contract.Prove.ReturnFact
public meta import ProverX64V3Clmul.Shim.ExecuteWithCuts
public meta import ProverX64V3Clmul.Shim.ExecuteWithKit
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import all Init.Data.Nat.Power2.Basic
import Elf.X64.Sym.Cfg.RtPost

/-!
# `execute_with` from `execute_once`'s contract

**`execute_with_spec`**: `execute::execute_with` meets `ExecuteWithShared` (`Contract/Prove/ExecuteShared.lean`), from
`execute_once`'s contract `ExecuteOnceShared` with the callees' stack `Sc`, `Sc + 672 ≤ S`. The state between the calls
is `Now` (`Shim/ExecuteWithKit.lean`).

The walk, from cut to cut (`Shim/ExecuteWithCuts.lean`):

1. `entry`: the call of `execute_once` with segments (`entry_step`) to `after1`, its result at `320(%rsp)`;
2. `after1`: `None` truncates the `Vec` (its length is `0` at the entry, so the truncation writes `0`) and calls
   `execute_once` without segments (`after1_step`) to `after2`, the result at `24(%rsp)`; an error or a run is copied to
   the result and returned (`exit_step`);
3. `after2`: an error or a run is copied and returned; `None` is dead (`OnceRuns.serial`), so `expect`'s panic is never
   reached.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (stack_ok word_toNat wordOf_at wordOf_known copyOk leaf_copy fieldOf_move
  fieldOf_zero resultAt_exec)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

variable {Trace Block : Type}

/-! ## The walks -/

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wAfter1 := run code (jumpTable code) cuts after1.i after1.S

sym_walk wAfter2 := run code (jumpTable code) cuts after2.i after2.S

/-! ## The run's facts -/

/-- The results at one cut, with the lanes. -/
abbrev OnceRes (Trace Block : Type) : Type :=
  Except (EntryTypes Trace Block).ExecError (Option (Execution (EntryTypes Trace Block))) → Blocks → Prop

/-- The second call's result, after a first one that was `None`. -/
def Rerun (R : OnceRel Trace Block) (program : ProverAsm.Model.Shim.Program) : OnceRes Trace Block :=
  fun o ks ↦ R program false o ks ∧ ∃ ks0, R program true (.ok none) ks0

/-- **What a result that `Q` allows gives**: `execute_with`'s run. -/
structure RunOk (C : Callees (EntryTypes Trace Block)) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (Q : OnceRes Trace Block) : Prop where
  ok : ∀ e ks, Q (.ok (some e)) ks →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)
  err : ∀ e ks, Q (.error e) ks →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.error e, ks)

/-- **The run's facts after a call of `execute_once`**, its result at the frame's region offset `off`: the state
(`Now`),
a result `o` with the lanes `ks` that `Q` allows, in the slot and in the `Vec`; a run comes with `TOPOLOGY` initialized.
-/
def OnceP [Kraken.Labels] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData)
    (XR : ExecRepr Trace Block) (rt : Runtime) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData)
    (Q : OnceRes Trace Block) (off : Nat) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ1 H1 o ks ebl kbl, Now V Z σz mz rt σ0 H0 m0 σ1 H1 (ebl ++ kbl) d ∧ Q o ks ∧ XR.vecAt d.dmem (reg m0 .r9) ks kbl ∧
    OnceSlot XR d.dmem (base m0 + BitVec.ofNat 64 off) ebl o ∧ ((∃ e, o = .ok (some e)) → ∃ T, TopologyAt T d.dmem)

/-- **The body of `ExecuteOncePost`**, for the runtime `σ'` and the heap `H'` that the call left. -/
def OnceLeft [Kraken.Labels] (V : ExecVocab) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop)
    (program : ProverAsm.Model.Shim.Program) (seg : Bool) (m m' : MachineData) (σ' : RtState) (H' : BitVec 64 → Prop) : Prop :=
  SharedStep V rt S σ σ' H H' (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ ∃ b ∈ onceBuf m, InRange b.1 b.2 p) (fun b ↦ b ∈ onceBuf m ∨ V.frees σ m.dmem H b) m m' ∧
    ∃ o ks ebl kbl, R program seg o ks ∧ XR.vecAt m'.dmem (reg m .r9) ks kbl ∧ HandedOut σ m (fun b ↦ b ∈ onceBuf m ∨ V.frees σ m.dmem H b) σ' H' (ebl ++ kbl) ∧
      OnceSlot XR m'.dmem (reg m .rdi) ebl o ∧ ((∃ e, o = .ok (some e)) → ∃ T, TopologyAt T m'.dmem)

/-- `OnceP` for the runtime `σ1` and the heap `H1` that the call left. -/
def OnceAt [Kraken.Labels] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) (XR : ExecRepr Trace Block) (rt : Runtime) (σ0 : RtState) (H0 : BitVec 64 → Prop)
    (m0 : MachineData) (Q : OnceRes Trace Block) (off : Nat) (σ1 : RtState) (H1 : BitVec 64 → Prop) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ o ks ebl kbl, Now V Z σz mz rt σ0 H0 m0 σ1 H1 (ebl ++ kbl) d ∧ Q o ks ∧ XR.vecAt d.dmem (reg m0 .r9) ks kbl ∧
    OnceSlot XR d.dmem (base m0 + BitVec.ofNat 64 off) ebl o ∧ ((∃ e, o = .ok (some e)) → ∃ T, TopologyAt T d.dmem)

/-- The function's return, its contract's. -/
def Done [Kraken.Labels] (V : ExecVocab) (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block)
    (rt : Runtime)
    (S : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ExecuteWithSharedPost V C XR rt S σ0 H0 x program m0 st.data

/-- **The state at `execute_with`'s first call of `execute_once`**, with segments, in the call of `execute_with` at `m0`: what the walk from the entry gives. -/
def AtFirstOnce [Host] (k : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  Match (entry.envAt k (g0 m0) m0) wEntry.S0 st.data ∧ Stop.Ok (entry.envAt k (g0 m0) m0) k st (.call executeOnceLabel after1.i)

/-- **The state at `execute_with`'s second call of `execute_once`**, in the call of `execute_with` at `m0`: the first call's result was `None`, with the blocks `ks`. The precondition is that of a run with no
segments, for the runtime `σ1` and the heap `H1`: `second_called` has it for those that the first call left. Each return with the postcondition is at `after2` with the second call's result. -/
def AtSecondOnce [Host] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) (PR : ProgramRepr) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime)
    (S Sc : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m0 : MachineData) (k : Nat) (σ1 : RtState)
    (H1 : BitVec 64 → Prop) (st1 : MachineState) : Prop :=
  ∃ ks, R program true (.ok none) ks ∧ st1.pc = Kraken.label! executeOnceLabel ∧ retOf st1.data = Host.addrOf (k + after2.i) ∧
    ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data ∧
    ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ1 H1 program false st1.data st2.data →
      ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after2 (OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32) g' st2 (rtRel (Rl V H0 σ0 m0))

/-! ## The walks' writes -/

section
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- **The entry.** -/
theorem entry_at (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) :
    At2 k m0 frameSize (Out V H0 σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ (rtRel (Rl V H0 σ0 m0)) := by
  have hv : (entry.envAt k (g0 m0) m0).base 2 = reg m0 .r9 :=
    Env.base_eq (region2 (entry_regions m0))
  obtain ⟨hmv, -, -⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hv2 : fieldOf m0.dmem (reg m0 .r9) 2 = 0 := H.pre.2.2.2.2.2.2.2.2.2.2.1
  refine At2.toRel ?_
  refine At2.entry2 (rest := [(5, 296), (9, 24)]) (labs := []) (lw := [⟨2, 16, 8, .lit 0⟩])
    (ret := 19) (ro := []) (entry_wf H hS) (fun w hw i hi ↦ ?_)
    (fun _ _ _ hr i hi ↦ (regions_ent H hS (entry_regions m0) hr).2 i hi |>.2) H.pre.2.1
  simp only [List.mem_singleton] at hw
  subst hw
  have hmap : Mapped m0.dmem (reg m0 .r9 + BitVec.ofNat 64 16) 8 := fun j hj ↦ by
    rw [addr_add]; exact hmv _ (by omega)
  have hw0 : word m0.dmem (reg m0 .r9 + BitVec.ofNat 64 16) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word_toNat hmap]
    unfold fieldOf at hv2
    simpa using hv2
  show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 (16 + i)) =
    some (Sym.byteOf ((Sym.lit 0).eval (entry.envAt k (g0 m0) m0)) i)
  rw [hv, ← addr_add, get?_of_word hmap hi, hw0]
  rfl

/-- A range of the frame's bytes is a range of region `0`. -/
theorem inLim_frame (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    {o n : Nat} (hq : (0, o, o + n) ∈ L) {a : BitVec 64}
    (h : InRange (base m0 + BitVec.ofNat 64 o) n a) (hn : 0 < n) (hon : o + n ≤ frameSize + 8) :
    InLim env L a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rtp
  have hfs : frameSize = 672 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  exact ⟨_, hq, base m0, frameSize + 8, region0 he, show (base m0).toNat + o ≤ a.toNat by omega,
    show a.toNat < (base m0).toNat + (o + n) by omega⟩

/-- The `Vec`'s bytes are a range of region `2`. -/
theorem inLim_vec (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (2, 0, 24) ∈ L) {a : BitVec 64} (h : InRange (reg m0 .r9) 24 a) : InLim env L a := by
  obtain ⟨-, hnw, -⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnw : NoWrap (reg m0 .r9) 24 := hnw
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .r9, 24, region2 he, by simp only; omega, by simp only; omega⟩

/-- The result's bytes are a range of region `1`. -/
theorem inLim_res (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (1, 0, 296) ∈ L) {a : BitVec 64} (h : InRange (reg m0 .rdi) 296 a) : InLim env L a := by
  obtain ⟨-, hnw, -⟩ := H.objsOk _ (List.mem_cons_self ..)
  replace hnw : NoWrap (reg m0 .rdi) 296 := hnw
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .rdi, 296, region1 he, by simp only; omega, by simp only; omega⟩

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0' (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a) : W0 m0 a :=
  inLim_w0 he hL h ((frame_facts H hS).1 _ (List.mem_cons_self ..)).1
    ((frame_facts H hS).1 (reg m0 .rdi, 296) (mem_frameRs_res m0)).1
    ((frame_facts H hS).1 (reg m0 .r9, 24) (mem_frameRs_v m0)).1

/-- A frame range of a walk's is on the call stack. -/
theorem inLim_stack (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {a : BitVec 64}
    (h : InLim env [(0, 0, frameSize)] a) : scratchRet m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [region0 he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rtp
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  simp only at h1 h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
    (by omega)
  exact scratchRet_frame H.rtp hS hi

/-- A byte of the frame's or the `Vec`'s ranges is on the call's stack or in the `Vec`. -/
theorem inLim_frame_vec (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ frameSize)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 24))) = true) {a : BitVec 64} (h : InLim env L a) :
    scratchRet m0 S a ∨ InRange (reg m0 .r9) 24 a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rtp
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwv, -⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnwv : NoWrap (reg m0 .r9) 24 := hnwv
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  rcases q with ⟨_ | _ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
      (by omega)
    exact .inl (scratchRet_frame H.rtp hS hi)
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    exact .inr ((inRange_iff hnwv).mpr ⟨by omega, by omega⟩)

/-- **A byte neither the function nor its callees write, at a cut**: the entry's. -/
theorem stable (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH c P g st (rtRel (Rl V H0 σ0 m0)))
    (hreg : c.regions g = frameRs m0)
    (hd : c.dirty.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ frameSize)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (ha : Fix V H0 σ0 S m0 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨hmap, hown, hoff, hv, hwr⟩ := ha
  refine hA.frame a fun h ↦ ?_
  rcases h with h | h | h | h
  · rcases inLim_frame_vec H hS (env := c.envAt k g st.data) hreg hd h with h | h
    · exact hoff h
    · exact hv h
  · exact h
  · rcases h with h | h | h
    · exact hown h
    · exact hoff (scratchRet_of_out hS h)
    · exact hwr h
  · exact some_of_not_unm hmap h

/-- **A byte the runtime may take**, kept by a leaf's writes to the function's writable bytes. -/
theorem leaf_keep_src (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) (hL : L.all okq = true) {a : BitVec 64}
    (ha : Src V H0 σ0 m0 a) : d.dmem.get? a = env.mem0.get? a :=
  hm.sameOutside_within hwf hw a fun h ↦ (H.mine (w0_facts H hS (inLim_w0' H hS he hL h)).1).2.1 ha

/-- A fact of the shared bytes across the function's own writes. -/
theorem Now.keeps_fact {σ1 : RtState} {H1 : BitVec 64 → Prop} {hd : List HeapBlock} {d d' : MachineData}
    (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) {Q : DataMem → Prop} (hQ : V.Keeps Q) (h : Q d.dmem) : Q d'.dmem :=
  (hQ N.state fun p hp ↦ hso p fun hw ↦ (N.mine H (w0_facts H hS hw).1).2.1 (.inl hp)).1 h

/-- `TOPOLOGY` across the function's own writes. -/
theorem Now.topo {σ1 : RtState} {H1 : BitVec 64 → Prop} {hd : List HeapBlock} {d d' : MachineData}
    (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) {T : Nat} (h : TopologyAt T d.dmem) : TopologyAt T d'.dmem :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun _ hi ↦ hso _ fun hw ↦
    (N.mine H (w0_facts H hS hw).1).2.1 (.inl (V.topology N.state _
      (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide)))))

end

/-! ## Words and comparisons -/

section
variable [Host] {m0 : MachineData}

/-- A word of the leaf in region `r`, as a field. -/
theorem field_at {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {r : Nat}
    {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S'.mem = some (v, t)) :
    fieldOf d.dmem (b + BitVec.ofNat 64 off) 0 = (v.eval env).toNat := by
  rw [fieldOf_zero]
  exact wordOf_at hm hb hoff hw

end

/-! ## The comparisons -/

section
variable [Kraken.Labels]

/-- The test of a word against a literal. -/
theorem eqLit_spec {env : Env} {j c : Nat} (hc : c < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.var j) (.lit c)).eval env = decide ((env.vars j).toNat = c) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : (env.vars j).toNat = c
  · have he : env.vars j = BitVec.ofNat 64 c :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h)
    rw [beq_iff_eq.mpr he, decide_eq_true h]
  · have he : env.vars j ≠ BitVec.ofNat 64 c := fun he ↦ h (by
      rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc])
    rw [beq_eq_false_iff_ne.mpr he, decide_eq_false h]

/-- `ja` on `0 > len` is never taken. -/
theorem ja0_spec {env : Env} {j : Nat} :
    ((SBool.cmp .ult .W64 (.lit 0) (.var j)).not.and (SBool.cmp .eq .W64 (.lit 0) (.var j)).not).eval
      env = false := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : env.vars j = 0#64
  · simp [h]
  · have : BitVec.ult (BitVec.ofNat 64 0) (env.vars j) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      exact Nat.pos_of_ne_zero fun h0 ↦ h (BitVec.eq_of_toNat_eq (by simp [h0]))
    simp [this]

end

section

/-- A one-byte word. -/
theorem wordAt1 {d : DataMem} {a : BitVec 64} {u : UInt8} (h : d.get? a = some u) :
    ProverAsm.Runtime.WordAt d a 1 u.toNat := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [h0, h]
    rfl
  · show ((List.range 1).map fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum =
      u.toNat
    simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero,
      Nat.mul_one, Nat.add_zero]
    rw [h0, h]
    rfl

end

/-! ## A call of `execute_once` -/

section
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}
  {σ1 : RtState} {H1 : BitVec 64 → Prop} {kbl0 : List HeapBlock} {d d2 : MachineData}

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratch d Sc a) : Out V H0 σ0 S m0 a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratch at ha
  rw [hd, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte of the function's is still data memory. -/
theorem mine_kept (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem) {a : BitVec 64} (h : Mine S m0 a) :
    (d.dmem.get? a).isSome := hk.getRt (fun hr ↦ (H.mine h).2.1 (rl_src hr)) (H.mine h).1

/-- **A callee's runtime precondition**: entered at the frame's base. -/
theorem rtpre_callee (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 kbl0 d) (hd : rspOf d = base m0)
    (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem) : RtPre rt Sc σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := id H.rtp
  have hb := base_toNat (m0 := m0) (by omega)
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi ↦ ?_⟩, N.inv, N.apart,
    fun a ha ↦ (N.mine H (.inl (scratchRet_callee H.rtp hS hd ha))).1, N.got,
    fun l hl i hi h ↦ hoff l hl i hi (scratchRet_callee H.rtp hS hd h)⟩
  exact mine_kept H hk (.inl (scratchRet_callee H.rtp hS hd (ProverAsm.Runtime.inRange_add hi)))

/-- **An object of a callee**: bytes of the function's, off the callee's stack. -/
theorem obj_callee (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 kbl0 d)
    (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem) {q : BitVec 64 × Nat}
    (hq : ∀ a, InRange q.1 q.2 a → Mine S m0 a) (hnw : NoWrap q.1 q.2)
    (hoff : ∀ i < q.2, ¬ scratchRet d Sc (q.1 + BitVec.ofNat 64 i)) :
    Mapped d.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧ ∀ i < q.2, ¬σ1.own (q.1 + BitVec.ofNat 64 i) ∧
      ¬scratchRet d Sc (q.1 + BitVec.ofNat 64 i) :=
  ⟨fun _ hi ↦ mine_kept H hk (hq _ (inRange_of hi)), hnw,
    fun i hi ↦ ⟨(N.mine H (hq _ (inRange_of hi))).1, hoff i hi⟩⟩

/-- **`execute_once`'s precondition at a call of the function's**, entered at the frame's base with the slot at the
frame's offset `o`, in the state `N`: the `Vec` empty, its buffer `kbl0` handed out since the entry. -/
theorem once_pre (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 kbl0 d) (hrsp : rspOf d = base m0)
    (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem)
    (hfix : ∀ a, Fix V H0 σ0 S m0 a → d.dmem.get? a = m0.dmem.get? a)
    (hrsi : reg d .rsi = reg m0 .rsi) (hrdx : reg d .rdx = reg m0 .rdx)
    (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : reg d .r8 = reg m0 .r8) (hr9 : reg d .r9 = reg m0 .r9)
    {o : Nat} (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o) (ho : 16 ≤ o) (hon : o + 296 ≤ frameSize + 8)
    (hv2 : fieldOf d.dmem (reg m0 .r9) 2 = 0) (hcap : 200 * fieldOf d.dmem (reg m0 .r9) 0 < 2 ^ 63)
    (hptr : BitVec.ofNat 64 (fieldOf d.dmem (reg m0 .r9) 1) ≠ 0 ∧
      (BitVec.ofNat 64 (fieldOf d.dmem (reg m0 .r9) 1)).toNat % 8 = 0)
    (hkb : kbl0 = vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1))
    {seg : Bool} (hflag : ProverAsm.Runtime.WordAt d.dmem (rspOf d + 8#64) 1 seg.toNat) :
    ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl seg d := by
  have hS1 : frameSize ≤ S := by omega
  obtain ⟨⟨hS0, hS0', -⟩, -⟩ := id H.rtp
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  have hcall : ∀ p, scratchRet d Sc p → scratchRet m0 S p := fun p hp ↦ scratchRet_callee H.rtp hS hrsp hp
  have hW : onceWr d = [(base m0 + BitVec.ofNat 64 o, 296), (reg m0 .r9, 24), (base m0 + BitVec.ofNat 64 8, 1)] := by
    unfold onceWr
    rw [hrdi, hr9, hrsp]
  have hR : onceRd d = [(reg m0 .rsi, 216), (reg m0 .r8, 48)] := by unfold onceRd; rw [hrsi, hr8]
  have hB : onceBuf d = kbl0 := by unfold onceBuf; rw [hr9]; exact hkb.symm
  have hfr : ∀ {o n : Nat}, o + n ≤ frameSize + 8 → ∀ p, InRange (base m0 + BitVec.ofNat 64 o) n p →
      scratchRet m0 S p :=
    fun ho _ hp ↦ scratchRet_of_frame H.rtp hS1 ho hp
  -- What the callee writes is on the function's stack, or the `Vec`.
  have hwr : ∀ q ∈ onceWr d, ∀ p, InRange q.1 q.2 p → scratchRet m0 S p ∨ InRange (reg m0 .r9) 24 p :=
    fun q hq p hp ↦ by
      simp only [hW, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl (hfr hon p hp)
      · exact .inr hp
      · exact .inl (hfr (o := 8) (n := 1) (by decide) p hp)
  have hmine : ∀ q ∈ onceWr d ++ onceRd d, ∀ p, InRange q.1 q.2 p → Mine S m0 p := fun q hq p hp ↦ by
    rcases List.mem_append.mp hq with hq | hq
    · exact (hwr q hq p hp).imp_right fun h ↦ ⟨_, mem_objs_v m0, h⟩
    · simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inr ⟨_, mem_objs_si m0, hp⟩
      · exact .inr ⟨_, mem_objs_r8 m0, hp⟩
  -- A range of the frame and a caller's object.
  have hsp : ∀ {o n : Nat}, 0 < n → o + n ≤ frameSize + 8 → ∀ q ∈ objs m0, 0 < q.2 →
      Apart (base m0 + BitVec.ofNat 64 o) n q.1 q.2 := fun {o n} hn hon q hq h0 ↦ by
    have h := apart_frame H.rtp hS1 h0 fun i hi ↦ ((H.objsOk q hq).2.2 i hi).2
    unfold Apart at h ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  -- A live block of the entry that has no held byte.
  have hinp : ∀ b ∈ σ0.live, ¬ Meets H0 b → ¬ Meets H1 b := fun b hb hm ⟨p, hp, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    exact (N.grow _ (.inl hp)).elim (free_off H.rtp.2.2.1 hb hm hin) (H.live_not_src hb (fr_not_blk H hb hm) hi)
  have hblive : ∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ1.live := fun b hb hm ↦ N.keeps b hb (fr_not_blk H hb hm)
  -- Such a block is off the `Vec`'s buffer, which was handed out since the entry.
  have hbufo : ∀ b ∈ σ0.live, ¬ Meets H0 b → ∀ i < b.2, ∀ q ∈ onceBuf d,
      ¬ InRange q.1 q.2 (b.1 + BitVec.ofNat 64 i) := fun b hb hm i hi q hq h ↦ by
    rw [hB] at hq
    obtain ⟨j, hj, he⟩ := range_offset h
    exact H.live_not_src hb (fr_not_blk H hb hm) hi (he ▸ (N.out.2 q hq).2.2.2 j hj)
  obtain ⟨hbm, wbl, hwit, hw⟩ := H.inputs
  have hwk : ∀ b ∈ wbl, ∀ i < b.2,
      d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hfix _ (H.fix_live (hw b hb).1 (hw b hb).2.1 hi ((hw b hb).2.2 i hi).1 ((hw b hb).2.2 i hi).2)
  have hoffb : ∀ q ∈ onceWr d ++ onceRd d, ∀ i < q.2, ¬ scratchRet d Sc (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi h ↦ by
      have hframe : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ frameSize + 8 → i < n →
          ¬ scratchRet d Sc (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho hon hi h ↦ by
        unfold scratchRet at h
        rw [hrsp, addr_add, inRange_iff (by rw [rsp_sub (by omega), hbt]; omega), rsp_sub (by omega), hbt,
          toNat_add_ofNat _ _ (by omega), hbt] at h
        omega
      have hobj : ∀ q ∈ objs m0, i < q.2 → ¬ scratchRet d Sc (q.1 + BitVec.ofNat 64 i) := fun q hq hi h ↦
        ((H.objsOk q hq).2.2 i hi).2 (hcall _ h)
      simp only [hW, hR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hframe (by omega) hon hi h
      · exact hobj _ (mem_objs_v m0) hi h
      · exact hframe (o := 8) (n := 1) (by decide) (by decide) hi h
      · exact hobj _ (mem_objs_si m0) hi h
      · exact hobj _ (mem_objs_r8 m0) hi h
  have hnw : ∀ q ∈ onceWr d ++ onceRd d, NoWrap q.1 q.2 := fun q hq ↦ by
    simp only [hW, hR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact (H.objsOk _ (mem_objs_v m0)).2.1
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact (H.objsOk _ (mem_objs_si m0)).2.1
    · exact (H.objsOk _ (mem_objs_r8 m0)).2.1
  exact {
    rt := rtpre_callee H hS N hrsp hk
    df := N.df
    align := by rw [hrsp]; exact align_frame H.align rfl
    prog := by
      rw [hrsi]
      exact ProgramRepr.programAt_copy H.pre.2.2.1
        (fun i hi ↦ hfix _ (H.fix_obj (q := (reg m0 .rsi, 216)) (List.mem_cons_self ..) hi))
        fun b hb i hi ↦ hfix _ (H.fix_blk hb hi)
    blLive := fun b hb ↦ hblive b (H.pre.2.2.2.1 b hb) (hbm b hb)
    blOff := fun b hb i hi ↦ ⟨fun h ↦ H.pre.2.2.2.2.1 b hb i hi (hcall _ h), fun q hq h ↦
      (List.mem_append.mp hq).elim
        (fun hq ↦ (hwr q hq _ h).elim (H.pre.2.2.2.2.1 b hb i hi) (H.vec.blocks b hb i hi))
        fun hq ↦ hbufo b (H.pre.2.2.2.1 b hb) (hbm b hb) i hi q hq h⟩
    slice := by rw [hrdx]; exact hwit _ hwk
    len := by rw [hrcx]; exact H.pre.2.2.2.2.2.2.2.1
    pub := fun j hj ↦ by
      rw [hr8, ← H.pre.2.2.2.2.2.2.2.2.1 j hj]
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hfix _ (H.fix_obj (q := (reg m0 .r8, 48)) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
          (by simp only; omega))
    len0 := by rw [hr9]; exact hv2
    cap := by rw [hr9]; exact hcap
    ptr := by rw [hr9]; exact hptr
    buf := fun b hb ↦ by
      rw [hB] at hb
      obtain ⟨-, h2, h3, h4⟩ := N.out.2 b hb
      exact ⟨h2, h3, fun i hi ↦ ⟨fun h ↦ (H.mine (.inl (hcall _ h))).2.1 (h4 i hi),
        fun q hq h ↦ (H.mine (hmine q hq _ h)).2.1 (h4 i hi)⟩⟩
    flag := hflag
    objs := fun q hq ↦ obj_callee H N hk (hmine q hq) (hnw q hq) (hoffb q hq)
    apart := by
      have h1 : (base m0 + BitVec.ofNat 64 o).toNat = (base m0).toNat + o := toNat_add_ofNat _ _ (by omega)
      have h2 : (base m0 + BitVec.ofNat 64 8).toNat = (base m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      rw [hW]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true, false_implies, implies_true]
      refine ⟨⟨hsp (by decide) hon _ (mem_objs_v m0) (Nat.succ_pos _), ?_⟩,
        (hsp (o := 8) (n := 1) (by decide) (by decide) _ (mem_objs_v m0) (Nat.succ_pos _)).symm⟩
      unfold Apart
      rw [h1, h2]
      omega
    apartRd := fun q hq q' hq' ↦ by
      simp only [hW, hR, List.mem_cons, List.not_mem_nil, or_false] at hq hq'
      have hq2 : q' ∈ objs m0 ∧ 0 < q'.2 ∧
          q' ∈ [((reg m0 .rdi, 296) : HeapBlock), (reg m0 .rsi, 216), (reg m0 .r8, 48)] := by
        rcases hq' with rfl | rfl
        · exact ⟨mem_objs_si m0, Nat.succ_pos _, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
        · exact ⟨mem_objs_r8 m0, Nat.succ_pos _,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
      rcases hq with rfl | rfl | rfl
      · exact hsp (by decide) hon _ hq2.1 hq2.2.1
      · exact (H.vec.objs q' hq2.2.2).symm
      · exact hsp (o := 8) (n := 1) (by decide) (by decide) _ hq2.1 hq2.2.1
    got := fun q hq l hl i hi h ↦ (hwr q hq _ h).elim (H.rtp.2.2.2.2.2 l hl i hi)
      (H.vec.got _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) l hl i hi)
    progGot := by rw [hrsi]; exact H.vec.prog
    shared := ⟨N.state, fun p hp ↦ ⟨fun h ↦ (N.mine H (.inl (hcall _ h))).2.1 hp,
      fun q hq h ↦ (N.mine H (hmine q hq _ h)).2.1 hp⟩⟩
    inputs := ⟨fun b hb ↦ hinp b (H.pre.2.2.2.1 b hb) (hbm b hb), wbl,
      fun d' hd' ↦ by rw [hrdx]; exact hwit d' fun b hb i hi ↦ (hd' b hb i hi).trans (hwk b hb i hi),
      fun b hb ↦ ⟨hblive b (hw b hb).1 (hw b hb).2.1, hinp b (hw b hb).1 (hw b hb).2.1, fun i hi ↦
        ⟨fun h ↦ ((hw b hb).2.2 i hi).1 (hcall _ h), fun ⟨q, hq, h⟩ ↦ (List.mem_append.mp hq).elim
          (fun hq ↦ (hwr q hq _ h).elim ((hw b hb).2.2 i hi).1 ((hw b hb).2.2 i hi).2)
          fun hq ↦ hbufo b (hw b hb).1 (hw b hb).2.1 i hi q hq h⟩⟩⟩
    run := ⟨N.seg, fun q hq ↦ hq.elim (fun h ↦ H.seg.2 q (.inl (hcall q h))) fun ⟨o, ho, h⟩ ↦
      H.seg.2 q ((hwr o ho q h).imp_right fun h ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩)⟩
    reads := by rw [hR]; exact H.reads
    held := fun q hq ↦ (N.grow q hq).elim (H.held q) fun h ↦ (H.src_seg h).heap
    notSrc := fun q hq ↦ H.notSrc q (hq.imp (hcall q) fun h ↦ hr9 ▸ h) }

/-- **The state after a call of `execute_once`**, for the runtime `σ2` and the heap `H2` that it left (`OnceLeft`): what the callee could take or hand out, the
function could (`Src`). -/
theorem once_left {σ2 : RtState} {H2 : BitVec 64 → Prop} (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 kbl0 d) (hrsp : rspOf d = base m0)
    (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem) (hr9 : reg d .r9 = reg m0 .r9) {o : Nat}
    (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o) (hon : o + 296 ≤ frameSize + 8)
    (hkb : kbl0 = vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1)) {seg : Bool}
    (hq : OnceLeft V R XR rt Sc σ1 H1 program seg d d2 σ2 H2) :
    OnceAt V Z σz mz XR rt σ0 H0 m0 (R program seg) o σ2 H2 (fun _ ↦ 0) d2 ∧
      SavedRel (rtRel fun a ↦ (Out V H0 σ0 S m0 a ∨ Unm m0 a) ∧ (Rl V H0 σ0 m0 a ∨ Unm m0 a)) d d2 ∧
      SameOutside d.dmem d2.dmem fun p ↦
        InRange (base m0 + BitVec.ofNat 64 o) 296 p ∨ InRange (reg m0 .r9) 24 p ∨ Out V H0 σ0 S m0 p ∨ Unm m0 p := by
  obtain ⟨hS2, on, ks, ebl, kbl, hR, hvec, ⟨hnd, hout⟩, hslot, htop⟩ := hq
  have hB : onceBuf d = kbl0 := by unfold onceBuf; rw [hr9]; exact hkb.symm
  rw [hB] at hS2 hout
  rw [hr9, hrdi] at hS2
  rw [hr9] at hvec
  rw [hrdi] at hslot
  have hfd : ∀ {b : HeapBlock}, (b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) → ∀ {p}, InRange b.1 b.2 p → Src V H0 σ0 m0 p :=
    fun hb _ hp ↦ hb.elim (fun hb ↦ N.hd_src hb hp) fun hb ↦ N.fr_src hb hp
  have tr : ∀ {p}, Source σ1 d (fun b ↦ b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) p → Src V H0 σ0 m0 p := fun {p} h ↦ by
    rcases h with h | h | ⟨b, hb, hp⟩
    · exact N.own p h
    · exact kept_none hk h
    · exact hfd hb hp
  obtain ⟨hsaved, hinv, hla, hso, -, hgot⟩ := hS2.post
  have hrel : ∀ p, (σ1.own p ∨ ∃ b, (b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) ∧ InRange b.1 b.2 p) → Src V H0 σ0 m0 p :=
    fun p h ↦ h.elim (N.own p) fun ⟨b, hb, hp⟩ ↦ hfd hb hp
  -- What the callee changes, the run from `mz` may write.
  have hchg : ∀ q, (σ1.own q ∨ scratch d Sc q ∨ ((InRange (base m0 + BitVec.ofNat 64 o) 296 q ∨
      InRange (reg m0 .r9) 24 q ∨ ∃ b ∈ kbl0, InRange b.1 b.2 q) ∨ V.writes σ1 d.dmem H1 q ∨
      ∃ b, (b ∈ kbl0 ∨ V.frees σ1 d.dmem H1 b) ∧ InRange b.1 b.2 q) ∨ (d.dmem.get? q).isNone) → HeapByte Z σz mz q :=
    fun q h ↦ by
      rcases h with h | h | ((h | h | ⟨b, hb, h⟩) | h | ⟨b, hb, h⟩) | h
      · exact (N.seg.own q h).heap
      · exact H.seg.2 q (.inl (scratchRet_callee H.rtp hS hrsp (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))))
      · exact H.seg.2 q (.inl (scratchRet_of_frame H.rtp (by omega) hon h))
      · exact H.seg.2 q (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩)
      · exact (H.src_seg (N.hd_src hb h)).heap
      · exact (N.next q h).elim (fun h ↦ H.held q (V.writes_held H.shared.1 h)) fun h ↦ (H.src_seg h).heap
      · exact (H.src_seg (hfd hb h)).heap
      · exact (N.seg.gone q h).heap
  refine ⟨⟨on, ks, ebl, kbl, ?_, hR, hvec, hslot, htop⟩, SavedRel.of_contract
    ⟨hsaved.1, fun p hp hm ↦ hsaved.2 p (fun h ↦ hp ⟨src_out (hrel p h), src_rl (hrel p h)⟩) hm⟩, hso.mono fun p h ↦ ?_⟩
  · exact
      { df := hS2.df
        hole := N.hole.trans hS2.hole
        inv := hinv
        apart := hla
        got := hgot
        own := fun p hp ↦ tr (hS2.own p hp)
        live := fun b hb ↦ (hS2.live b hb).elim (N.live b) fun h ↦ .inr fun i hi ↦ tr (h i hi)
        keeps := fun b hb hn ↦ by
          have h0 : 0 < b.2 := (H.rtp.2.2.1.2.2 b hb).2.2.2.2.1
          exact hS2.keeps b (N.keeps b hb hn) fun h ↦ H.live_not_src hb hn h0 (hfd h (inRange_of h0))
        state := hS2.state
        grow := fun p hp ↦ (hS2.grow p hp).elim (N.grow p) fun h ↦ .inr (tr h)
        next := fun p hp ↦ (hS2.next p hp).elim (N.next p) fun h ↦ .inr (tr h)
        nextFrees := fun b hb ↦ (hS2.nextFrees b hb).elim
          (fun h ↦ h.elim (fun h ↦ .inr fun i hi ↦ N.hd_src h (inRange_of hi)) (N.nextFrees b))
          fun h ↦ .inr fun i hi ↦ tr (h i hi)
        out := ⟨hnd, fun b hb ↦ ⟨(hout b hb).1, (hout b hb).2.1, (hout b hb).2.2.1, fun i hi ↦
          tr ((hout b hb).2.2.2 i hi)⟩⟩
        seg :=
          { own := fun q hq ↦ H.src_seg (tr (hS2.own q hq))
            live := fun b hb q hq ↦ (hS2.live b hb).elim (fun h ↦ N.seg.live b h q hq) fun h ↦ by
              obtain ⟨i, hi, rfl⟩ := range_offset hq
              exact H.src_seg (tr (h i hi))
            gone := fun q hq ↦ by
              refine Classical.byContradiction fun hn ↦ ?_
              have hm : (d.dmem.get? q).isSome := by
                cases h : d.dmem.get? q with
                | none => exact absurd (N.seg.gone q (by rw [h]; rfl)) hn
                | some _ => rfl
              have h2 := hsaved.2 q (fun h ↦ hn (H.src_seg (hrel q h))) hm
              rw [Option.isNone_iff_eq_none.mp hq] at h2
              cases h2
            same := fun q hq ↦ (hso q fun h ↦ hq (hchg q h)).trans (N.seg.same q hq)
            hole := N.seg.hole.trans hS2.hole } }
  · rcases h with h | h | ((h | h | ⟨b, hb, h⟩) | h | ⟨b, hb, h⟩) | h
    · exact .inr (.inr (src_out (N.own p h)))
    · exact .inr (.inr (.inl (scratch_out H.rtp hS hrsp h)))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (src_out (N.hd_src hb h)))
    · exact .inr (.inr (N.wr_out h))
    · exact .inr (.inr (src_out (hfd hb h)))
    · exact .inr (.inr (src_out (kept_none hk h)))

/-- **The state after a call of `execute_once`**, from its contract: what the callee could take or hand out, the
function could (`Src`). -/
theorem once_post (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 kbl0 d) (hrsp : rspOf d = base m0)
    (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem) (hr9 : reg d .r9 = reg m0 .r9) {o : Nat}
    (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o) (hon : o + 296 ≤ frameSize + 8)
    (hkb : kbl0 = vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1)) {seg : Bool}
    (hq : ExecuteOncePost V R XR rt Sc σ1 H1 program seg d d2) :
    OnceP V Z σz mz XR rt σ0 H0 m0 (R program seg) o (fun _ ↦ 0) d2 ∧
      SavedRel (rtRel fun a ↦ (Out V H0 σ0 S m0 a ∨ Unm m0 a) ∧ (Rl V H0 σ0 m0 a ∨ Unm m0 a)) d d2 ∧
      SameOutside d.dmem d2.dmem fun p ↦
        InRange (base m0 + BitVec.ofNat 64 o) 296 p ∨ InRange (reg m0 .r9) 24 p ∨ Out V H0 σ0 S m0 p ∨ Unm m0 p :=
  hq.elim fun _ h ↦ h.elim fun _ h ↦ (once_left H hS N hrsp hk hr9 hrdi hon hkb h).imp_left fun h ↦ ⟨_, _, h⟩

end

/-! ## The entry and the first call -/

section
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- At the first call of `execute_once` the program counter is at its label. -/
theorem AtFirstOnce.pc {st1 : MachineState} (h : AtFirstOnce k m0 st1) : st1.pc = Kraken.label! executeOnceLabel := h.2.1

/-- The first call of `execute_once` returns to the cut after it. -/
theorem AtFirstOnce.ret {st1 : MachineState} (h : AtFirstOnce k m0 st1) : retOf st1.data = Host.addrOf (k + after1.i) := h.2.2

/-- **From `execute_with`'s entry to its first call of `execute_once`.** -/
theorem once_called (hp : Placed code k) (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    Eventually (step1 Host.exe) (AtFirstOnce k m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.walk hp (entry_at (k := k) H hS) (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  exact .done _ ⟨hm, hpc⟩

/-- No run in memory. -/
private def noRepr : ExecRepr Unit Unit where
  execAt _ _ _ _ := False
  execAt_move h _ _ := h
  lanesAt _ _ _ _ := False
  lanesAt_frame h _ := h
  lanesAt_ptr h := h.elim

/-- **What holds at that call**: `execute_once`'s precondition, and a return with its postcondition, for the runtime `σ1` and the heap `H1` that it left,
is at `after1` with the call's result. -/
private theorem first_once {st1 : MachineState} (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h : AtFirstOnce k m0 st1) :
    ExecuteOncePre V Z σz mz PR rt Sc σ0 H0 x program bl true st1.data ∧
    ∀ (st2 : MachineState) (σ1 : RtState) (H1 : BitVec 64 → Prop), st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → OnceLeft V R XR rt Sc σ0 H0 program true st1.data st2.data σ1 H1 →
      ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceAt V Z σz mz XR rt σ0 H0 m0 (R program true) 328 σ1 H1) g' st2 (rtRel (Rl V H0 σ0 m0)) := by
  obtain ⟨hm, hpc⟩ := h
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hA := entry_at (k := k) H hS1
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rtp
  have hbt := base_toNat (m0 := m0) (by omega)
  have hb0 := base0 hreg
  have hptr : ∀ {r : Reg64} {o : Nat}, wEntry.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hvar : ∀ (r : Reg64), wEntry.S0.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
    fun r h ↦ (hm.regs _ _ h).trans (g0_reg r)
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 328 := hptr (by heavy_decide)
  have hr9 : reg st1.data .r9 = reg m0 .r9 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region2 hreg)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1r : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem st1.data.dmem := Kept.toRel hk1
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by heavy_decide)
  have hkeepS : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha ↦ hso1 a fun h ↦ ha (inLim_stack H hS1 hreg h)
  have hso1' : SameOutside m0.dmem st1.data.dmem (W0 m0) :=
    hso1.mono fun a h ↦ inLim_w0' H hS1 hreg (by decide) h
  -- the `Vec`, off the stack: as at the entry
  obtain ⟨hmv, hnwv, hov⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hvk : ∀ j < 3, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf m0.dmem (reg m0 .r9) j :=
    fun j hj ↦ by
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hkeepS _ (hov _ (by omega)).2
  have hv0' : fieldOf st1.data.dmem (reg m0 .r9) 0 = 0 := (hvk 0 (by decide)).trans H.pre.2.2.2.2.2.2.2.2.2.1
  have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (true : Bool).toNat := by
    have hb := hm.mem 0 _ _ (region0 hreg) 8 (by decide)
    rw [show memByte (entry.envAt k (g0 m0) m0) wEntry.S0.mem 0 (base m0) 8 =
      some (Sym.byteOf ((Sym.lit 1).eval (entry.envAt k (g0 m0) m0)) 0) by
        unfold memByte; rw [show findWrite 0 8 wEntry.S0.mem = some (.lit 1, 0) by heavy_decide]]
      at hb
    rw [hrsp, show (true : Bool).toNat = (Sym.byteOf ((Sym.lit 1).eval
      (entry.envAt k (g0 m0) m0)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
    exact wordAt1 hb
  have N1 := H.now.walk H hS1 hm.df (Kept.toRel (Kept.refl _)) hk1 hso1'
  have hkb : ([] : List HeapBlock) = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
      (fieldOf st1.data.dmem (reg m0 .r9) 1) := by rw [hv0']; rfl
  have hPre : ExecuteOncePre V Z σz mz PR rt Sc σ0 H0 x program bl true st1.data :=
    once_pre H hS N1 hrsp hk1r (fun a ha ↦ hkeepS a ha.2.2.1) (hvar .rsi (by heavy_decide))
      (hvar .rdx (by heavy_decide)) (hvar .rcx (by heavy_decide)) (hvar .r8 (by heavy_decide)) hr9
      hrdi (by decide) (by decide) ((hvk 2 (by decide)).trans H.pre.2.2.2.2.2.2.2.2.2.2.1)
          (by rw [hv0']; decide) (by rw [hvk 1 (by decide)]; exact H.vec.ptr) hkb hflag
  refine ⟨hPre, fun st2 σ1 H1 hpc2 hsp2 hq ↦ ⟨_, At2.call_result (Qc := fun d d2 ↦ OnceLeft V R XR rt Sc σ0 H0 program true d d2 σ1 H1) (H' := NoH) hA hm (i := after1.i) rfl
    (σ := []) (res := []) (resM := resOf 2 0 20 3 ++ resOf 0 328 30 37) (p := 3)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 328, 624), (2, 0, 24)]) (cp := [])
    (Rc := fun a ↦ Out V H0 σ0 S m0 a ∨ Unm m0 a)
    (B := after1) (P' := OnceAt V Z σz mz XR rt σ0 H0 m0 (R program true) 328 σ1 H1)
    (by heavy_decide) (hpc2.trans hpc.2) hsp2 hq ?_⟩⟩
  clear hq hsp2 hpc2 st2
  intro st2 hq
  obtain ⟨hP, hsv, hso2⟩ := once_left H hS N1 hrsp hk1r hr9 hrdi (by decide) hkb hq
  refine ⟨⟨hso2.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
      not_ent h ((regions_ent H hS1 hreg hr).2 i hi), hsv.kept.map_rt fun _ h ↦ h, hsv.regs⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : after1.rs.length ≤ 3),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 2 0 20 3 ++ resOf 0 328 30 37))
      (gC_gok _ _ _ _ _) (by heavy_decide) (h.elim id False.elim)), ?_⟩
  · rcases h with h | h | h
    · exact .inl (inLim_frame H hS1 hreg (o := 328) (n := 296) (by decide) h (by decide) (by decide))
    · exact .inl (inLim_vec H hreg (by decide) h)
    · exact .inr (.inl h)
  · exact hP

/-- At the first call of `execute_once` its precondition holds, if its stack fits in `S`. -/
theorem AtFirstOnce.pre {st1 : MachineState} (h : AtFirstOnce k m0 st1) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    ExecuteOncePre V Z σz mz PR rt Sc σ0 H0 x program bl true st1.data := by
  exact (first_once (Trace := Unit) (Block := Unit) (R := fun _ _ _ _ ↦ False) (XR := noRepr) hS H h).1

/-- **`AtFirstOnce.back` for the runtime `σ1` and the heap `H1` that the first call left** (`OnceLeft`). -/
theorem AtFirstOnce.back_left {σ1 : RtState} {H1 : BitVec 64 → Prop} {st1 st2 : MachineState} (h : AtFirstOnce k m0 st1) (hS : Sc + frameSize ≤ S)
    (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h1 : st2.pc = retOf st1.data) (h2 : rspOf st2.data = rspOf st1.data + 8#64)
    (h3 : OnceLeft V R XR rt Sc σ0 H0 program true st1.data st2.data σ1 H1) :
    ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceAt V Z σz mz XR rt σ0 H0 m0 (R program true) 328 σ1 H1) g' st2 (rtRel (Rl V H0 σ0 m0)) :=
  (first_once hS H h).2 st2 σ1 H1 h1 h2 h3

/-- After a return of the first call of `execute_once` with its postcondition, the run is at the cut after it. -/
theorem AtFirstOnce.back {st1 st2 : MachineState} (h : AtFirstOnce k m0 st1) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (h1 : st2.pc = retOf st1.data)
    (h2 : rspOf st2.data = rspOf st1.data + 8#64) (h3 : ExecuteOncePost V R XR rt Sc σ0 H0 program true st1.data st2.data) :
    ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g' st2 (rtRel (Rl V H0 σ0 m0)) :=
  h3.elim fun σ1 h4 ↦ h4.elim fun H1 h3 ↦ (h.back_left hS H h1 h2 h3).imp fun _ hA ↦ { hA with p := ⟨σ1, H1, hA.p⟩ }

/-- **The entry's walk**: the call of `execute_once` with segments. -/
theorem entry_step {Stp : MachineState → Prop} (hp : Placed code k)
    (hone : ExecuteOnceSharedIn Stp V PR R XR rt Sc x Z σz mz)
    (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ g',
      At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1
        (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g' st' (rtRel (Rl V H0 σ0 m0)))
      ⟨m0, Host.addrOf k⟩ :=
  (once_called hp (by omega) H).bind fun st1 h ↦ by
    have h1 := hone σ0 H0 program bl true st1.data (h.pre hS H)
    rw [show (⟨st1.data, Kraken.label! executeOnceLabel⟩ : MachineState) = st1 by rw [← h.pc]] at h1
    exact h1.mono fun st2 h2 ↦ h2.elim (fun ⟨a1, a2, a3⟩ ↦ .inr (h.back hS H a1 a2 a3)) .inl

end

/-! ## The returns -/

section
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- The ranges of a leaf that writes the frame, the result, and the `Vec` from its byte `lo`. -/
def okv (lo : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296)) ||
    (q.1 == 2 && decide (lo ≤ q.2.1))

/-- **The `Vec`'s bytes below `lo`**, kept by a leaf that writes the frame, the result and the
`Vec` from `lo` on. -/
theorem leaf_keep_vec (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) {lo : Nat} (hL : L.all (okv lo) = true) {i : Nat} (hi : i < lo)
    (hi24 : i < 24) :
    d.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) = env.mem0.get? (reg m0 .r9 + BitVec.ofNat 64 i) := by
  obtain ⟨hff, hpair⟩ := frame_facts H hS
  have hpair' : List.Pairwise (fun q q' : BitVec 64 × Nat ↦ Apart q.1 q.2 q'.1 q'.2)
      [(base m0, frameSize + 8), (reg m0 .rdi, 296), (reg m0 .r9, 24)] := hpair
  have hfv : Apart (base m0) (frameSize + 8) (reg m0 .r9) 24 :=
    (List.pairwise_cons.mp hpair').1 (reg m0 .r9, 24) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hrv : Apart (reg m0 .rdi) 296 (reg m0 .r9) 24 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpair').2).1 (reg m0 .r9, 24)
      (List.mem_singleton_self _)
  have hnwv : NoWrap (reg m0 .r9) 24 := (hff (reg m0 .r9, 24) (mem_frameRs_v m0)).1
  have hr := range_of_addr hnwv hi24
  refine hm.sameOutside_within hwf hw _ fun h ↦ ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  unfold Apart at hfv hrv
  rcases q with ⟨_ | _ | _ | r, qlo, qhi⟩ <;> simp [okv] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    unfold NoWrap at hnwv
    rw [toNat_add_ofNat _ _ (by omega)] at h1
    omega

/-- **A return from a cut after a call of `execute_once`**: the slot at the frame's region offset
`off` (an execution, copied whole, or an error, its fields copied under the niche `-1`), the run
that `Q` allows, and `execute_with`'s contract. -/
theorem exit_step (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {c : Cut2}
    {Q : OnceRes Trace Block} (hrun : RunOk C x program Q) {off : Nat}
    (hoff : off + 296 ≤ frameSize) {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH c (OnceP V Z σz mz XR rt σ0 H0 m0 Q off)
        g st (rtRel (Rl V H0 σ0 m0)))
    (hreg : c.regions g = frameRs m0) (hk30 : ⟨0, off, 8, .var 30⟩ ∈ c.S.known)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut S' (.var 16) [(0, 0, frameSize), (1, 0, 296)] = true)
    (hL : (c.dirty ++ [(0, 0, frameSize), (1, 0, 296)]).all okq = true)
    (hw : writesWithin S' [(0, 0, frameSize), (1, 0, 296)] = true)
    (hcase : (copyOk S' 1 0 0 off 296 = true ∧ (g 30).toNat ≠ 2 ^ 64 - 1 ∧
        (g 30).toNat ≠ 2 ^ 64 - 2) ∨
      (copyOk S' 1 8 0 (off + 8) 104 = true ∧
        (∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 18446744073709551615, t)) ∧
        (g 30).toNat = 2 ^ 64 - 2)) :
    Done V C XR rt S σ0 H0 x program m0 st' := by
  have hfs : frameSize = 672 := rfl
  have hreg' : (c.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨σ1, H1, o, ks, ebl, kbl, N, hR, hvec, hslot, htop⟩ := hA.p
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hso : SameOutside st.data.dmem st'.data.dmem (W0 m0) :=
    (hm.sameOutside_within hA.wf hw).mono fun a h ↦ inLim_w0' H hS hreg' (by decide) h
  have N' := N.walk H hS hm.df hA.kept hk1 hso
  have hfr : ∀ a, Src V H0 σ0 m0 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ leaf_keep_src H hS hreg' hm hA.wf hw (by decide) ha
  -- the slot's first word, the cut's ghost `30`
  have h30 : (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) 0 := by
    have := wordOf_known hA.m hk30 rfl
    rw [hb0] at this
    rw [fieldOf_zero]
    exact this.symm
  -- the `Vec`, which the leaf does not write
  have hvk : ∀ i < 24, st'.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
    leaf_keep_vec H hS hreg' hm hA.wf hw (lo := 24) (by decide) hi hi
  have hvf : ∀ j < 3, fieldOf st'.data.dmem (reg m0 .r9) j = fieldOf st.data.dmem (reg m0 .r9) j :=
    fun j hj ↦ fieldOf_move (N := 24) hvk (by omega)
  have hvec' : XR.vecAt st'.data.dmem (reg m0 .r9) ks kbl := by
    obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
    unfold ExecRepr.vecAt
    rw [hvf 0 (by decide), hvf 1 (by decide), hvf 2 (by decide)]
    refine ⟨hle, hcap, XR.lanesAt_frame hlanes fun i hi ↦ hfr _ ?_, hkbl⟩
    have hc0 : fieldOf st.data.dmem (reg m0 .r9) 0 ≠ 0 := fun h ↦ by
      rw [h] at hle
      have : fieldOf st.data.dmem (reg m0 .r9) 2 = 0 := by omega
      rw [this] at hi
      omega
    have hkm : (BitVec.ofNat 64 (fieldOf st.data.dmem (reg m0 .r9) 1),
        200 * fieldOf st.data.dmem (reg m0 .r9) 0) ∈ ebl ++ kbl := by
      rw [hkbl]
      simp [vecBlock, hc0]
    exact (N.out.2 _ hkm).2.2.2 i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))
  have hebl : ∀ b ∈ ebl, ∀ i < b.2, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hfr _ ((N.out.2 b (List.mem_append_left _ hb)).2.2.2 i hi)
  have hstep : SharedStep V rt S σ0 σ1 H0 H1 (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ InRange (reg m0 .r9) 24 p)
      (Fr V H0 σ0 m0) m0 st'.data :=
    { post := by
        refine ⟨saved_rt _ h3 fun _ h ↦ h, N'.inv, N'.apart, h4.mono fun a h ↦ ?_, fun p hp ↦ ?_, N'.got⟩
        · rcases h with h | h | h | h
          · exact .inr ((w0_facts H hS (inLim_w0' H hS hreg' hL h)).2.2.1.imp_right fun h ↦ .inl (.inl h))
          · exact h.elim
          · rcases h with h | h | h
            · exact .inl h
            · refine .inr (.inl ?_)
              unfold scratch
              unfold InRange at h ⊢
              omega
            · exact .inr (.inr (.inl (.inr h)))
          · exact .inr (.inr (.inr h))
        · exact (N'.own p hp).imp_right (Or.imp_right fun h ↦ .inr (.inr h))
      own := N'.own
      live := N'.live
      keeps := N'.keeps
      df := N'.df
      hole := N'.hole
      state := N'.state
      grow := N'.grow
      next := N'.next
      nextFrees := N'.nextFrees }
  refine ⟨h1, h2, σ1, H1, hstep, ebl, kbl, ?_⟩
  rcases hcase with ⟨hcp, hn1, hn2⟩ | ⟨hcp, hw0, hn2⟩
  · -- an execution, copied whole
    rw [h30] at hn1 hn2
    have hmove : ∀ i < 296,
        st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
          st.data.dmem.get? (base m0 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := fun i hi ↦ by
      have := (leaf_copy hm (region1 hreg') (region0 hreg') (by omega) (by omega) hcp hi).1
      rw [Nat.zero_add] at this
      rw [this, addr_add]
      rfl
    match o, hR, hslot with
    | .ok none, _, hs => exact absurd hs.1 hn1
    | .error e, _, hs => exact absurd hs.1 hn2
    | .ok (some e), hR, ⟨_, _, hx⟩ =>
      rw [hrun.ok e ks hR]
      obtain ⟨T, hT⟩ := htop ⟨e, rfl⟩
      refine ⟨hvec', N'.out, ?_, XR.execAt_move hx hmove hebl, T, N.topo H hS hso hT⟩
      rw [fieldOf_move (N := 296) hmove (by decide)]
      exact hn1
  · -- an error, its fields copied under the niche `-1`
    rw [h30] at hn2
    have hres0 : fieldOf st'.data.dmem (reg m0 .rdi) 0 = 2 ^ 64 - 1 := by
      have := field_at hm (region1 hreg') (off := 0) (by decide) hw0
      rw [BitVec.add_zero] at this
      rw [this]
      rfl
    have hcpy : ∀ t < 104, st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (8 + t)) =
        st.data.dmem.get? (base m0 + BitVec.ofNat 64 (off + (8 + t))) := fun t ht ↦ by
      rw [← Nat.add_assoc]
      exact (leaf_copy (rd := 1) (dst := 8) (rs := 0) (src := off + 8) (n := 104) hm (region1 hreg')
        (region0 hreg') (by omega) (by omega) hcp ht).1
    have hf : ∀ j < 13, fieldOf st'.data.dmem (reg m0 .rdi) (j + 1) =
        fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) (j + 1) := fun j hj ↦ by
      unfold fieldOf
      exact CpuProve.wordOf_move fun t ht ↦ by
        simp only [addr_add, Nat.add_assoc]
        rw [show 8 * (j + 1) + t = 8 + (8 * j + t) by omega, hcpy _ (by omega)]
    match o, hR, hslot with
    | .ok none, _, hs => exact absurd (hs.1.symm.trans hn2) (by decide)
    | .ok (some e), _, hs => exact absurd hn2 hs.2.1
    | .error e, hR, ⟨_, hres⟩ =>
      rw [hrun.err e ks hR]
      exact ⟨hvec', N'.out, hres0, resultAt_exec (resultAt_congr (fun j hj ↦ hf j hj) hres)⟩

end

/-! ## After the first call: the rerun or the return -/

section
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- The slot's first word, the cut's ghost `30`. -/
theorem ghost30 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {off : Nat} (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH c P g st (rtRel (Rl V H0 σ0 m0)))
    (hreg : c.regions g = frameRs m0) (hk30 : ⟨0, off, 8, .var 30⟩ ∈ c.S.known) :
    (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) 0 := by
  have := wordOf_known hA.m hk30 rfl
  rw [base0 (env := c.envAt k g st.data) hreg] at this
  rw [fieldOf_zero]
  exact this.symm

/-- **From the first call's return**: an error or an execution returns from `execute_with`; `None`, whose first word is `2 ^ 64 - 1`, comes to the second call, with the
runtime and the heap that the first call left. -/
theorem second_called (hp : Placed code k) (hrun : OnceRuns C R x program) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {g : Nat → BitVec 64} {st : MachineState} {σ1 : RtState} {H1 : BitVec 64 → Prop}
    (hA1 : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceAt V Z σz mz XR rt σ0 H0 m0 (R program true) 328 σ1 H1) g st (rtRel (Rl V H0 σ0 m0))) :
    Eventually (step1 Host.exe) (fun st' ↦ (fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 ≠ 2 ^ 64 - 1 ∧ Done V C XR rt S σ0 H0 x program m0 st') ∨
      fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 ∧ AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st') st := by
  have hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g st (rtRel (Rl V H0 σ0 m0)) := { hA1 with p := ⟨σ1, H1, hA1.p⟩ }
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hreg : after1.regions g = frameRs m0 := mk_regions hA
  have hreg' : (after1.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rtp
  have hbt := base_toNat (m0 := m0) (by omega)
  have h30 := ghost30 hA hreg (off := 328) (by heavy_decide)
  have hv30 : (after1.envAt k g st.data).vars 30 = g 30 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfter1 ⟨rfl, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- `ja` on `0 > len`: never
    rintro st1 ⟨-, hc, -⟩
    have h0 : ((SBool.cmp .ult .W64 (.lit 0) (.var 22)).not.and
        (SBool.cmp .eq .W64 (.lit 0) (.var 22)).not).eval (after1.envAt k g st.data) = true := hc.1
    rw [ja0_spec] at h0
    cases h0
  · -- `None`: the rerun
    rintro st1 ⟨hm, hc, hpc⟩
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = true := hc.2.1
    rw [eqLit_spec (by decide), hv30, h30] at hc2
    have hn1 : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 :=
      of_decide_eq_true hc2
    obtain ⟨o, ks, ebl, kbl, N, hR, hvec, hslot, -⟩ := hA1.p
    -- the first run is `None`
    have ho : o = .ok none := by
      match o, hslot with
      | .ok none, _ => rfl
      | .ok (some r), hs => exact absurd hn1 hs.1
      | .error e, hs => exact absurd (hs.1.symm.trans hn1) (by decide)
    subst ho
    have hptr : ∀ {r : Reg64} {o : Nat}, wAfter1.S1.reg r = some (.ptr 0 o) →
        reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
      show st1.data.regs.get64 _ = _
      rw [hm.regs _ _ h]
      show (after1.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
      rw [hb0]
      rfl
    have hvar : ∀ (r : Reg64), wAfter1.S1.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
      fun r h ↦ (hm.regs _ _ h).trans (hA.fixed.regs r)
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 32 := hptr (by heavy_decide)
    have hr9 : reg st1.data .r9 = reg m0 .r9 := by
      show st1.data.regs.get64 .r9 = _
      rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
      show (after1.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (region2 hreg')]
      exact BitVec.add_zero _
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hw1 : writesWithin wAfter1.S1 [(0, 0, frameSize), (2, 16, 24)] = true := by heavy_decide
    have hso1 := hm.sameOutside_within hA.wf hw1
    have hso1' : SameOutside st.data.dmem st1.data.dmem (W0 m0) :=
      hso1.mono fun a h ↦ inLim_w0' H hS1 hreg' (by decide) h
    obtain rfl : ebl = [] := hslot.2
    have N1 := N.walk H hS1 hm.df hA.kept hk1 hso1'
    have hfix : ∀ a, Fix V H0 σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha ↦
      (hm.sameOutside_within hA.wf hw1 a fun h ↦
        (inLim_frame_vec H hS1 hreg' (by decide) h).elim ha.2.2.1 ha.2.2.2.1).trans
            (stable H hS1 hA hreg (by decide) ha)
    -- the `Vec`: its capacity and buffer as the first run left them, its length `0`
    have hvk : ∀ i < 16, st1.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
      leaf_keep_vec H hS1 hreg' hm hA.wf hw1 (lo := 16) (by decide) hi (by omega)
    have hvf : ∀ j < 2, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf st.data.dmem (reg m0 .r9) j :=
      fun j hj ↦ fieldOf_move (N := 16) hvk (by omega)
    have hv2 : fieldOf st1.data.dmem (reg m0 .r9) 2 = 0 := by
      have := field_at hm (region2 hreg') (off := 16) (v := .lit 0) (by decide) (by heavy_decide)
      unfold fieldOf at this ⊢
      rw [BitVec.add_zero] at this
      rw [show 8 * 2 = 16 from rfl, this]
      rfl
    obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
    have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (false : Bool).toNat := by
      have hb := hm.mem 0 _ _ (region0 hreg') 8 (by decide)
      rw [show memByte (after1.envAt k g st.data) wAfter1.S1.mem 0 (base m0) 8 =
        some (Sym.byteOf ((Sym.lit 0).eval (after1.envAt k g st.data)) 0) by
          unfold memByte; rw [show findWrite 0 8 wAfter1.S1.mem = some (.lit 0, 0) by heavy_decide]]
        at hb
      rw [hrsp, show (false : Bool).toNat = (Sym.byteOf ((Sym.lit 0).eval
        (after1.envAt k g st.data)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
      exact wordAt1 hb
    have hkb : [] ++ kbl = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
        (fieldOf st1.data.dmem (reg m0 .r9) 1) := by
      rw [hvf 0 (by decide), hvf 1 (by decide), ← hkbl]
      rfl
    have hPre : ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data :=
      once_pre H hS N1 hrsp hk01 hfix (hvar .rsi (by heavy_decide)) (hvar .rdx (by heavy_decide))
        (hvar .rcx (by heavy_decide)) (hvar .r8 (by heavy_decide)) hr9 hrdi (by decide) (by decide) hv2
        (by rw [hvf 0 (by decide)]; exact hcap) (by rw [hvf 1 (by decide)]; exact XR.lanesAt_ptr hlanes) hkb hflag
    refine .done _ (.inr ⟨hn1, ks, hR, hpc.1, hpc.2, hPre, fun st2 hpc2 hsp2 hq ↦ ⟨_, At2.call_result (Qc := ExecuteOncePost V R XR rt Sc σ1 H1 program false) (H' := NoH) hA hm (i := after2.i) rfl
      (σ := []) (res := []) (resM := resOf 0 32 30 37) (p := 3)
      (lim := [(0, 0, frameSize), (2, 16, 24)]) (clim := [(0, 32, 328), (2, 0, 24)]) (cp := [])
      (Rc := fun a ↦ Out V H0 σ0 S m0 a ∨ Unm m0 a)
      (B := after2) (P' := OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32)
      (by heavy_decide) (hpc2.trans hpc.2) hsp2 hq ?_⟩⟩)
    clear hq hsp2 hpc2 st2
    intro st2 hq
    obtain ⟨hP, hsv, hso2⟩ := once_post H hS N1 hrsp hk01 hr9 hrdi (by decide) hkb hq
    refine ⟨⟨hso2.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
        not_ent h ((regions_ent H hS1 hreg' hr).2 i hi), hsv.kept.map_rt fun _ h ↦ h, hsv.regs⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : after2.rs.length ≤ 3),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 0 32 30 37))
        (gC_gok _ _ _ _ _) (by heavy_decide) (h.elim id False.elim)), ?_⟩
    · rcases h with h | h | h
      · exact .inl (inLim_frame H hS1 hreg' (o := 32) (n := 296) (by decide) h (by decide) (by decide))
      · exact .inl (inLim_vec H hreg' (by decide) h)
      · exact .inr (.inl h)
    · obtain ⟨σ2, H2, on, ks2, ebl2, kbl2, h1, h2, h3⟩ := hP
      exact ⟨σ2, H2, on, ks2, ebl2, kbl2, h1, ⟨h2, ks, hR⟩, h3⟩
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ (.inl ⟨fun h ↦ absurd (h.symm.trans (h30.symm.trans (of_decide_eq_true hc1))) (by decide), exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inr ⟨by heavy_decide, by heavy_decide, of_decide_eq_true hc1⟩)⟩)
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = false := hc.2.1
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ (.inl ⟨fun h ↦ of_decide_eq_false hc2 (h30.trans h), exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inl ⟨by heavy_decide, of_decide_eq_false hc2, of_decide_eq_false hc1⟩)⟩)

/-- **After the first `execute_once`**: `None` truncates the `Vec` (to `0`) and calls
`execute_once` without segments; an error or an execution returns. -/
theorem after1_step {Stp : MachineState → Prop} (hp : Placed code k)
    (hone : ExecuteOnceSharedIn Stp V PR R XR rt Sc x Z σz mz)
    (hrun : OnceRuns C R x program) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1
      (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g st (rtRel (Rl V H0 σ0 m0))) :
    Eventually (step1 Host.exe) (fun st' ↦ Done V C XR rt S σ0 H0 x program m0 st' ∨
      Stp st' ∨ ∃ g', At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after2
        (OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32) g' st' (rtRel (Rl V H0 σ0 m0))) st := by
  obtain ⟨σ1, H1, hp1⟩ := hA.p
  refine (second_called (C := C) hp hrun hS H { hA with p := hp1 }).bind fun st1 h ↦ ?_
  rcases h with ⟨-, h⟩ | ⟨-, ks, -, hpc, -, hPre, hback⟩
  · exact .done _ (.inl h)
  have h1 := hone σ1 H1 program bl false st1.data hPre
  rw [show (⟨st1.data, Kraken.label! executeOnceLabel⟩ : MachineState) = st1 by rw [← hpc]] at h1
  exact h1.mono fun st2 h2 ↦ h2.elim (fun ⟨a1, a2, a3⟩ ↦ .inr (.inr (hback st2 a1 a2 a3))) fun h ↦ .inr (.inl h)

/-- The end of `execute_with` keeps a fact `K` of the shared bytes. -/
private theorem exit_fact (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S) {c : Cut2} {Q : OnceRes Trace Block} {off : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH c (OnceP V Z σz mz XR rt σ0 H0 m0 Q off) g st (rtRel (Rl V H0 σ0 m0))) (hreg : c.regions g = frameRs m0)
    (hm : Match (c.envAt k g st.data) S' st'.data) (hw : writesWithin S' [(0, 0, frameSize), (1, 0, 296)] = true) {K : DataMem → Prop} (hK : V.Keeps K) (hs : K st.data.dmem) : K st'.data.dmem := by
  have hreg' : (c.envAt k g st.data).regions = frameRs m0 := hreg
  obtain ⟨σ1, H1, o, ks, ebl, kbl, N, -⟩ := hA.p
  exact N.keeps_fact H hS ((hm.sameOutside_within hA.wf hw).mono fun a h ↦ inLim_w0' H hS hreg' (by decide) h) hK hs

/-- `None` is in the slot after a first call that gave it. -/
private theorem none_slot {Q : OnceRes Trace Block} {off : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : OnceP V Z σz mz XR rt σ0 H0 m0 Q off g d) (hQ : ∀ o ks, Q o ks → o = .ok none) :
    fieldOf d.dmem (base m0 + BitVec.ofNat 64 off) 0 = 2 ^ 64 - 1 := by
  obtain ⟨_, _, o, ks, _, _, -, hR, -, hs, -⟩ := h
  obtain rfl := hQ o ks hR
  exact hs.1

/-- **After the first `execute_once`, with a run or an error**: `execute_with` returns, and a fact `K` of the shared bytes still holds. -/
private theorem first_fact (hp : Placed code k) (hrun : OnceRuns C R x program) (hS1 : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g st (rtRel (Rl V H0 σ0 m0)))
    (hn : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 ≠ 2 ^ 64 - 1) {K : DataMem → Prop} (hK : V.Keeps K) (hs : K st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Done V C XR rt S σ0 H0 x program m0 st' ∧ K st'.data.dmem) st := by
  have hreg : after1.regions g = frameRs m0 := mk_regions hA
  have h30 := ghost30 hA hreg (off := 328) (by heavy_decide)
  have hv30 : (after1.envAt k g st.data).vars 30 = g 30 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfter1 ⟨rfl, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- `ja` on `0 > len`: never
    rintro st1 ⟨-, hc, -⟩
    have h0 : ((SBool.cmp .ult .W64 (.lit 0) (.var 22)).not.and
        (SBool.cmp .eq .W64 (.lit 0) (.var 22)).not).eval (after1.envAt k g st.data) = true := hc.1
    rw [ja0_spec] at h0
    cases h0
  · -- `None`: not here
    rintro st1 ⟨-, hc, -⟩
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = true := hc.2.1
    rw [eqLit_spec (by decide), hv30, h30] at hc2
    exact absurd (of_decide_eq_true hc2) hn
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ ⟨exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inr ⟨by heavy_decide, by heavy_decide, of_decide_eq_true hc1⟩), exit_fact H hS1 hA hreg hm (by heavy_decide) hK hs⟩
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = false := hc.2.1
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ ⟨exit_step H hS1 ⟨hrun.ok, hrun.err⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inl ⟨by heavy_decide, of_decide_eq_false hc2, of_decide_eq_false hc1⟩), exit_fact H hS1 hA hreg hm (by heavy_decide) hK hs⟩

/-- **`after2_step` with a fact `K` of the shared bytes** that holds at the second call's return. -/
private theorem after2_fact (hp : Placed code k) (hrun : OnceRuns C R x program) (hS : frameSize ≤ S)
    (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after2
      (OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32) g st (rtRel (Rl V H0 σ0 m0)))
    {K : DataMem → Prop} (hK : V.Keeps K) (hs : K st.data.dmem) : Eventually (step1 Host.exe) (fun st' ↦ Done V C XR rt S σ0 H0 x program m0 st' ∧ K st'.data.dmem) st := by
  have hreg : after2.regions g = frameRs m0 := mk_regions hA
  have h30 := ghost30 hA hreg (off := 32) (by heavy_decide)
  have hv30 : (after2.envAt k g st.data).vars 30 = g 30 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfter2 ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  · -- `None`: dead
    rintro st1 ⟨-, hc, -⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after2.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30, h30] at hc1
    have hn1 : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 32) 0 = 2 ^ 64 - 1 :=
      of_decide_eq_true hc1
    obtain ⟨σ1, H1, o, ks, ebl, kbl, -, hR, -, hslot, -⟩ := hA.p
    exfalso
    match o, hR, hslot with
    | .ok none, hR, _ => exact hrun.serial ks hR.1
    | .ok (some r), _, hs => exact hs.1 hn1
    | .error e, _, hs => exact absurd (hs.1.symm.trans hn1) (by decide)
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after2.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data) = false := by
      have h : (!(SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data)) = true := hc.2.1
      simpa using h
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ ⟨exit_step H hS
      ⟨fun e ks h ↦ h.2.elim fun ks0 h0 ↦ hrun.rerunOk e ks ks0 h0 h.1,
        fun e ks h ↦ h.2.elim fun ks0 h0 ↦ hrun.rerunErr e ks ks0 h0 h.1⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inl ⟨by heavy_decide, of_decide_eq_false hc1, of_decide_eq_false hc2⟩), exit_fact H hS hA hreg hm (by heavy_decide) hK hs⟩
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data) = true := by
      have h : (!(SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data)) = false := hc.1
      simpa using h
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ ⟨exit_step H hS
      ⟨fun e ks h ↦ h.2.elim fun ks0 h0 ↦ hrun.rerunOk e ks ks0 h0 h.1,
        fun e ks h ↦ h.2.elim fun ks0 h0 ↦ hrun.rerunErr e ks ks0 h0 h.1⟩ (by decide) hA hreg (by heavy_decide) hm hpc
      (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (.inr ⟨by heavy_decide, by heavy_decide, of_decide_eq_true hc1⟩), exit_fact H hS hA hreg hm (by heavy_decide) hK hs⟩

/-- **After the second `execute_once`**: an error or an execution returns; `None` is dead, the
serial run is never `None`, so `expect`'s panic is never reached. -/
theorem after2_step (hp : Placed code k) (hrun : OnceRuns C R x program) (hS : frameSize ≤ S)
    (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after2
      (OnceP V Z σz mz XR rt σ0 H0 m0 (Rerun R program) 32) g st (rtRel (Rl V H0 σ0 m0))) :
    Eventually (step1 Host.exe) (Done V C XR rt S σ0 H0 x program m0) st :=
  (after2_fact hp hrun hS H hA (K := fun _ ↦ True) .true trivial).mono fun _ ↦ And.left

end

section
variable [Host] {Trace Block : Type} {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc : Nat} {x : Input} {k : Nat}

/-- **`execute_with_spec` with a fact `K` of the shared bytes at the return**, from the contract of `execute_once` with it. After a first call that gives `None` nothing is asked of `K`: the second call has no segments, so it does
not give `None`. -/
theorem execute_with_fact {Stp : MachineState → Prop} (hp : Placed code k) (hrun : ∀ program, OnceRuns C R x program) {K : DataMem → Prop} (hK : V.Keeps K) (hone : ExecuteOnceFact Stp V K PR R XR rt Sc x Z σz mz) (hS : Sc + 672 ≤ S) :
    ExecuteWithFact Stp V K PR C XR rt S x Z σz mz := by
  rintro σ0 H0 program bl m0 ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have H : In V Z σz mz PR rt S σ0 H0 x program bl m0 := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hS' : Sc + frameSize ≤ S := hS
  have hS1 : frameSize ≤ S := by omega
  rw [show Kraken.label! executeWithLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.mono (?_ : Eventually (step1 Host.exe) (fun st' ↦ (Done V C XR rt S σ0 H0 x program m0 st' ∧ K st'.data.dmem) ∨ Stp st') _) fun _ ↦ Or.imp_left fun ⟨⟨a, b, c⟩, d⟩ ↦ ⟨a, b, c, d⟩
  refine (once_called hp hS1 H).bind fun st1 h ↦ ?_
  have e1 := hone σ0 H0 program bl true st1.data (h.pre hS' H)
  rw [show (⟨st1.data, Kraken.label! executeOnceLabel⟩ : MachineState) = st1 by rw [← h.pc]] at e1
  refine e1.bind fun st2 e2 ↦ ?_
  rcases e2 with ⟨a1, a2, a3⟩ | e2
  swap
  · exact .done _ (.inr e2)
  by_cases hn : fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1
  · -- `None`: the second call
    obtain ⟨σ1, H1, h3⟩ := a3.post
    obtain ⟨g, hA⟩ := h.back_left hS' H a1 a2 h3
    refine (second_called (C := C) hp (hrun program) hS' H hA).bind fun st3 e3 ↦ ?_
    rcases e3 with ⟨e3, -⟩ | ⟨-, ks, -, hpc, -, hPre, hback⟩
    · exact absurd hn e3
    have e4 := hone σ1 H1 program bl false st3.data hPre
    rw [show (⟨st3.data, Kraken.label! executeOnceLabel⟩ : MachineState) = st3 by rw [← hpc]] at e4
    refine e4.bind fun st4 e4 ↦ ?_
    rcases e4 with ⟨b1, b2, b3⟩ | e4
    swap
    · exact .done _ (.inr e4)
    rcases b3 with ⟨b3, hs⟩ | ⟨_, _, -, o, ks', _, _, ⟨hR, rfl⟩, -⟩
    · obtain ⟨g', hA'⟩ := hback st4 b1 b2 b3
      exact (after2_fact hp (hrun program) hS1 H hA' hK hs).mono fun _ ↦ .inl
    · exact absurd hR ((hrun program).serial ks')
  · rcases a3 with ⟨a3, hs⟩ | a3
    · obtain ⟨g, hA⟩ := h.back hS' H a1 a2 a3
      exact (first_fact hp (hrun program) hS1 H hA hn hK hs).mono fun _ ↦ .inl
    · obtain ⟨g, hA⟩ := h.back hS' H a1 a2 a3
      exact absurd (none_slot hA.p fun _ _ h ↦ h.2) hn

end

/-- **`execute_with` meets `ExecuteWithShared`**, from `execute_once`'s contract with the callees' stack `Sc`,
`Sc + 672 ≤ S` (the frame: the six pushes, the 616 bytes, the callees' return address), and from what `execute_with`'s
run is in terms of `execute_once`'s results (`OnceRuns`). `Stp`: where `execute_once`'s contract may end. -/
theorem execute_with_spec [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k) {V : ExecVocab}
    {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc : Nat} {x : Input}
    {Stp : MachineState → Prop} (hrun : ∀ program, OnceRuns C R x program)
    (hone : ExecuteOnceSharedIn Stp V PR R XR rt Sc x Z σz mz) (hS : Sc + 672 ≤ S) :
    ExecuteWithShared Stp V PR C XR rt S x Z σz mz :=
  (execute_with_fact hp hrun (K := fun _ ↦ True) .true hone.fact hS).shared

#guard_axioms execute_with_spec
#guard_axioms AtFirstOnce.back_left
#guard_axioms second_called

end

end ProverX64V3Clmul.Shim.ExecuteWith
