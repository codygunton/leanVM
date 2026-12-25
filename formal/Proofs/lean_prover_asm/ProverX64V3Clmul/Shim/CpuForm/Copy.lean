module

public import ProverX64V3Clmul.Shim.CpuForm.Entry
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `cpu::prove` on the one form: the copy of the run, and the test for an error

- `Now.write_stack`: the state across writes to the function's stack; `Now.topology`: `TOPOLOGY` too;
- `afterExec_step`: the call of `memcpy`, which copies `execute_with`'s result to `672(%rsp)`: `RunP` there;
- `afterCopy_step`: the niche test, to `okRun` (`OkP`: an `Execution`) or `errRun` (`ErrP`: an error).
-/

namespace ProverX64V3Clmul.Shim.CpuForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Contract.Prove.Form (EnvVocab Leaves Source Freed Clean)
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)
open ProverX64V3Clmul.Shim.CpuProve (afterExec afterCopy okRun errRun base frameRs base_toNat scratchRet_frame
  mk_regions region0 base0 wordOf_known fieldOf_move fieldOf_zero resultAt_exec niche_spec copyRes)
open ProverX64V3Clmul.Hints (GPowHdr)

set_option Elab.async false

@[expose] public section

variable {Trace Block : Type}

sym_walk wAfterExec := run code (jumpTable code) CpuProve.cuts afterExec.i afterExec.S

sym_walk wAfterCopy := run code (jumpTable code) CpuProve.cuts afterCopy.i afterCopy.S

/-! ## Writes to the function's stack -/

section
variable [Host] {V : EnvVocab} {rt : Runtime} {S Sc : Nat} {σ0 σ1 : RtState} {E E1 : V.Env} {dt dt1 : Option GPowHdr}
  {m0 d d' : MachineData} {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl hd : List HeapBlock}

/-- A frame byte below the return address is on the function's scratch stack. -/
theorem scratch_frame (hrt : RtPre rt S σ0 m0) (hS : CpuProve.frameSize ≤ S) {i : Nat}
    (hi : i < CpuProve.frameSize) : scratch m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A byte of a range of the frame is on the function's scratch stack. -/
theorem scratch_of_frame (hrt : RtPre rt S σ0 m0) (hS : CpuProve.frameSize ≤ S) {o n : Nat}
    (hon : o + n ≤ CpuProve.frameSize) {p : BitVec 64} (h : InRange (base m0 + BitVec.ofNat 64 o) n p) :
    scratch m0 S p := by
  obtain ⟨i, hi, rfl⟩ := InRange.offset h
  rw [addr_add]
  exact scratch_frame hrt hS (by omega)

/-- A byte that a walk wrote in the frame is on the function's scratch stack. -/
theorem inLim_scratch (hrt : RtPre rt S σ0 m0) (hS : CpuProve.frameSize ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ CpuProve.frameSize)) = true) {a : BitVec 64}
    (h : InLim env L a) : scratch m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨hr, hhi⟩ := hq'
  rw [hr, region0 he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := CpuProve.frameSize) (by omega) (by omega)
  exact scratch_frame hrt hS hi

omit [Host] in
/-- The scratch stack is on the call's stack. -/
theorem scratchRet_of_scratch {a : BitVec 64} (h : scratch m0 S a) : scratchRet m0 S a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- A byte of the function's scratch stack is clean. -/
theorem In.stack_clean (H : In V PR rt S σ0 E dt x PW program bl m0) {a : BitVec 64} (h : scratch m0 S a) :
    Clean V E σ0 dt [] m0 a := by
  have hs := scratchRet_of_scratch h
  obtain ⟨h1, h2, h3, h4⟩ := H.mine (.inl hs)
  exact ⟨h1, h2, h3, h4, fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil,
    gotApart_one fun l hl j hj he ↦ H.rt.2.2.2.2.2 l hl j hj (he ▸ hs)⟩

/-- **The state across writes to the function's scratch stack**, its own or `memcpy`'s. -/
theorem Now.write_stack (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    (hdf : d'.df = false) (hk : Kept d.dmem d'.dmem) (hso : SameOutside d.dmem d'.dmem (scratch m0 S)) :
    Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d' :=
  ⟨Leaves.write H.laws N.leaves hso hk ⟨fun _ _ ↦ rfl, N.leaves.post.1.2.trans hk⟩ H.df
    fun _ hp ↦ ⟨H.stack_clean hp, .inr hp⟩, hdf⟩

/-- `TOPOLOGY` across them. -/
theorem Now.topology (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    (hso : SameOutside d.dmem d'.dmem (scratch m0 S)) {T : Nat} (h : TopologyAt T d.dmem) : TopologyAt T d'.dmem :=
  H.laws.topology_keep (E := E1) (fun q hq ↦ hso q fun hs ↦
    (N.leaves.clean H.laws (H.stack_clean hs)).2.2 (.inl hq)) h

/-- A byte that the runtime may have handed out since the entry is kept by them. -/
theorem In.src_kept (H : In V PR rt S σ0 E dt x PW program bl m0)
    (hso : SameOutside d.dmem d'.dmem (scratch m0 S)) {a : BitVec 64} (h : Source σ0 m0 (Freed V E []) a) :
    d'.dmem.get? a = d.dmem.get? a :=
  hso a fun hs ↦ H.not_src (.inl (scratchRet_of_scratch hs)) h

end

/-! ## The run's facts -/

/-- `RunP` in memory with the same bytes and DF. -/
theorem RunP.congr [Kraken.Labels] {V : EnvVocab} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {E : V.Env}
    {dt : Option GPowHdr} {σ0 : RtState} {m0 : MachineData} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {off : Nat} {g : Nat → BitVec 64} {d d' : MachineData} (h : RunP V XR rt S E dt σ0 m0 x program off g d)
    (hdf : d'.df = d.df) (hdm : d'.dmem = d.dmem) : RunP V XR rt S E dt σ0 m0 x program off g d' := by
  obtain ⟨h1, h4, σ1, E1, dt1, ebl, kbl, N, htop, run, hrel, h⟩ := h
  exact ⟨h1, h4, σ1, E1, dt1, ebl, kbl, ⟨by rw [hdm]; exact N.leaves, hdf.trans N.df⟩, by rw [hdm]; exact htop, run,
    hrel, by rw [hdm]; exact h⟩

/-- `RunP` reads ghosts `20` to `22` only. -/
theorem RunP.ghosts [Kraken.Labels] {V : EnvVocab} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {E : V.Env}
    {dt : Option GPowHdr} {σ0 : RtState} {m0 : MachineData} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {off : Nat} {g g' : Nat → BitVec 64} {d : MachineData} (h20 : g' 20 = g 20) (h21 : g' 21 = g 21)
    (h22 : g' 22 = g 22) (h : RunP V XR rt S E dt σ0 m0 x program off g d) :
    RunP V XR rt S E dt σ0 m0 x program off g' d := by
  unfold RunP at h ⊢
  rw [h20, h21, h22]
  exact h

/-- After `execute_with`'s result is checked: an `Execution`, the slot's first word not the error's niche. -/
def OkP [Kraken.Labels] (V : EnvVocab) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (E : V.Env)
    (dt : Option GPowHdr) (σ0 : RtState) (m0 : MachineData) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunP V XR rt S E dt σ0 m0 x program 680 g d ∧ fieldOf d.dmem (base m0 + BitVec.ofNat 64 680) 0 ≠ 2 ^ 64 - 1

/-- After `execute_with`'s result is checked: an error. -/
def ErrP [Kraken.Labels] (V : EnvVocab) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (E : V.Env)
    (dt : Option GPowHdr) (σ0 : RtState) (m0 : MachineData) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunP V XR rt S E dt σ0 m0 x program 680 g d ∧ fieldOf d.dmem (base m0 + BitVec.ofNat 64 680) 0 = 2 ^ 64 - 1

section
variable [Host] {V : EnvVocab} {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : V.Env} {dt : Option GPowHdr}
  {m0 : MachineData} {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **`RunP` moved**: the 296 bytes at the frame's offset `o` copied to `o'`, nothing else written but the function's
scratch stack. -/
theorem RunP.move {o o' : Nat} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : RunP V XR rt S E dt σ0 m0 x program o g d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    (hdf : d'.df = false) (hk : Kept d.dmem d'.dmem) (hso : SameOutside d.dmem d'.dmem (scratch m0 S))
    (hmove : ∀ i < 296, d'.dmem.get? (base m0 + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) =
      d.dmem.get? (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    RunP V XR rt S E dt σ0 m0 x program o' g d' := by
  obtain ⟨hr1, hr4, σ1, E1, dt1, ebl, kbl, N, htop, ⟨r, ks⟩, hrel, hle, hcap, hlanes, hkbl, hrun⟩ := h
  have hblk : ∀ b ∈ ebl ++ kbl, ∀ i < b.2, d'.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      d.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ H.src_kept hso ((N.leaves.out.2 b hb).2.2 i hi)
  refine ⟨hr1, hr4, σ1, E1, dt1, ebl, kbl, N.write_stack H hdf hk hso, N.topology H hso htop, (r, ks), hrel, hle, hcap,
    XR.lanesAt_frame hlanes fun i hi ↦ ?_, hkbl, ?_⟩
  · -- a lane's byte is the lanes' block's
    have hc0 : (g 20).toNat ≠ 0 := fun h ↦ by
      rw [h] at hle
      have h0 : (g 22).toNat = 0 := by omega
      rw [h0] at hi
      omega
    have hb : (BitVec.ofNat 64 (g 21).toNat, 200 * (g 20).toNat) ∈ ebl ++ kbl := by
      rw [hkbl]
      simp [vecBlock, hc0]
    have := hblk _ hb i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have hebl : ∀ b ∈ ebl, ∀ i < b.2, d'.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        d.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb ↦ hblk b (List.mem_append_left _ hb)
    cases r with
    | ok e =>
      obtain ⟨h0, hx, hs⟩ := hrun
      exact ⟨by rwa [fieldOf_move (N := 296) hmove (by decide)], XR.execAt_move hx hmove hebl, hs⟩
    | error e =>
      obtain ⟨h0, hx⟩ := hrun
      exact ⟨by rwa [fieldOf_move (N := 296) hmove (by decide)], resultAt_exec (d := d.dmem)
        (resultAt_congr (fun j hj ↦ fieldOf_move (N := 296) hmove (by omega)) hx)⟩

/-- **The call of `memcpy`**: `execute_with`'s result copied from `376(%rsp)` to `672(%rsp)`. -/
theorem afterExec_step (hp : Placed code k) (hmc : MemcpySpec Sc) (hS : Sc + CpuProve.frameSize ≤ S)
    (H : In V PR rt S σ0 E dt x PW program bl m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH afterExec
      (RunP V XR rt S E dt σ0 m0 x program 384) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH
      afterCopy (RunP V XR rt S E dt σ0 m0 x program 680) g' st') st := by
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have hfs : CpuProve.frameSize = 1024 := rfl
  have hreg : (afterExec.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  have hb0 := base0 hreg
  obtain ⟨⟨hS0, hS2, -⟩, -⟩ := id H.rt
  have hbt := base_toNat (m0 := m0) (by omega)
  refine At2.walk hp hA (cuts := CpuProve.cuts) (jt := jumpTable code) wAfterExec ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨-, -, σ1, E1, dt1, ebl, kbl, N, -⟩ := id hA.p
  have hptr : ∀ {r : Reg64} {o : Nat}, wAfterExec.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (afterExec.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by decide +kernel)]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 680 := hptr (by decide +kernel)
  have hrsi : reg st1.data .rsi = base m0 + BitVec.ofNat 64 384 := hptr (by decide +kernel)
  have hrdx : (reg st1.data .rdx).toNat = 296 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx (.lit 296) (by decide +kernel)]
    rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel)
  have hst1 : SameOutside st.data.dmem st1.data.dmem (scratch m0 S) :=
    hso1.mono fun a h ↦ inLim_scratch H.rt hS1 hreg (by decide) h
  have N1 := N.write_stack H (hm.df.trans N.df) hk1 hst1
  have hk01 : Kept m0.dmem st1.data.dmem := N1.leaves.post.1.2
  have hent : ∀ i < CpuProve.frameSize + 8, Ent V E dt σ0 S m0 (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ent_frame H hS1 hi
  have hframe : ∀ {o n : Nat}, o + n ≤ CpuProve.frameSize + 8 → 0 < n →
      Mapped st1.data.dmem (base m0 + BitVec.ofNat 64 o) n ∧
        NoWrap (base m0 + BitVec.ofNat 64 o) n := fun hon hn ↦
    ⟨fun i hi ↦ by rw [addr_add]; exact hk01 _ (hent _ (by omega)).1,
      by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  -- the source, kept by the leaf's write of the return address
  have hsrc : ∀ i < 296, st1.data.dmem.get? (base m0 + BitVec.ofNat 64 (384 + i)) =
      st.data.dmem.get? (base m0 + BitVec.ofNat 64 (384 + i)) := fun i hi ↦ by
    refine hso1 _ fun h ↦ ?_
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    simp only [List.mem_singleton] at hq
    subst hq
    rw [region0 hreg, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h2
    rw [toNat_add_ofNat _ _ (by omega)] at h2
    omega
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sc ∧ st1.data.df = false := by
    refine ⟨⟨⟨by omega, by rw [hrsp]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (rtpre_callee H hS N1 hrsp).1, N1.df⟩
    · rw [hrsp]
      have := (hframe (o := 0) (n := 8) (by omega) (by omega)).1 i (by omega)
      simpa using this
    · rw [hrdi, hrdx]; exact (hframe (by omega) (by omega)).1
    · rw [hrsi, hrdx]; exact (hframe (by omega) (by omega)).1
    · rw [hrdi, hrdx]; exact (hframe (by omega) (by omega)).2
    · rw [hrsi, hrdx]; exact (hframe (by omega) (by omega)).2
    · rw [hrdi, hrsi, hrdx]
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hrdi, hrdx, hrsp]
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  refine Eventually.mono (At2.call hA hm hpc hmc hPc rfl (B := afterCopy) (H' := CpuProve.NoH)
    (P' := RunP V XR rt S E dt σ0 m0 x program 680) (σ := []) (res := []) (resM := copyRes) (p := 4)
    (lim := [(0, 0, 8)]) (clim := [(0, 680, 976)]) (cp := [])
    (Rc := fun a ↦ scratch st1.data Sc a) (by decide +kernel) ?_) fun st2 h ↦ ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨-, hby, hsame, hsv⟩, hsc⟩, hk2⟩, hdf2⟩
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsame
  have hout : ∀ a, scratch st1.data Sc a → Out V E dt σ0 S m0 a :=
    fun a h ↦ .inr (.inl (scratch_callee H.rt hS hrsp h).2)
  have hnotsc : ∀ i < CpuProve.frameSize + 8, ¬scratch st1.data Sc (base m0 + BitVec.ofNat 64 i) :=
    fun i hi h ↦ (hent i hi).2 (hout _ h)
  -- memory after the copy: the destination holds the source, the rest off the scratch stack is kept
  have hdst : ∀ i < 296, st2.data.dmem.get? (base m0 + BitVec.ofNat 64 680 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (base m0 + BitVec.ofNat 64 384 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hmap := hk01 _ (hent (384 + i) (by omega)).1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hmap
    rw [hsc _ (by rw [addr_add]; exact hnotsc _ (by omega)),
      hby i (by simpa [NativeRustcX64.bytesOf] using hi), addr_add, ← hsrc i hi]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [addr_add, hy]
    rfl
  have hst2 : SameOutside st1.data.dmem st2.data.dmem (scratch m0 S) := fun a ha ↦ by
    rw [hsc a fun h ↦ ha (scratch_callee H.rt hS hrsp h).1]
    exact hsame a fun h ↦ ha (scratch_of_frame H.rt hS1 (o := 680) (n := 296) (by decide) h)
  have hg : ∀ j, j < 30 → gC [] [] copyRes (afterExec.envAt k g st.data) st2.data j = g j :=
    fun j hj ↦ by
      have : copyRes.find? (fun q ↦ q.2.2 == j) = none := by
        rw [List.find?_eq_none]
        intro q hq
        simp only [copyRes, List.mem_map, List.mem_range] at hq
        obtain ⟨i, -, rfl⟩ := hq
        simp only [beq_iff_eq]
        omega
      simp only [gC, List.find?_nil, this]
      rfl
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ .inl (hout a h),
      fun r b n hr i hi h ↦ ((regions_ent H hS1 hreg hr).2 i hi).2 (hout _ h), hk2, fun r hr ↦ hsv.1 r hr⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : afterCopy.rs.length ≤ 4),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] copyRes) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)),
    RunP.ghosts (hg 20 (by decide)) (hg 21 (by decide)) (hg 22 (by decide))
      (hA.p.move H hdf2 (hk1.trans hk2) (fun a ha ↦ (hst2 a ha).trans (hst1 a ha)) hdst)⟩
  -- the callee's footprint: the copy's destination and its stack
  rw [hsc a fun h ↦ ha (.inr (.inl h))]
  exact hsame a fun h ↦ ha (.inl (inLim_frame H hS1 hreg (o := 680) (n := 296)
    (by decide) h (by decide) (by decide)))

/-- **The niche test**: an `Execution` to `okRun`, an error to `errRun`. -/
theorem afterCopy_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH afterCopy
      (RunP V XR rt S E dt σ0 m0 x program 680) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH okRun
        (OkP V XR rt S E dt σ0 m0 x program) g' st') ∨
      (∃ g', At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH errRun
        (ErrP V XR rt S E dt σ0 m0 x program) g' st')) st := by
  have hreg : (afterCopy.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  have h30 : (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 680) 0 := by
    have := wordOf_known hA.m (w := ⟨0, 680, 8, .var 30⟩) (by decide +kernel) rfl
    rw [base0 hreg] at this
    rw [fieldOf_zero, show (afterCopy.envAt k g st.data).mem0 = st.data.dmem from rfl] at *
    rw [this]
    rfl
  refine At2.walk hp hA (cuts := CpuProve.cuts) (jt := jumpTable code) wAfterCopy ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the niche: an error
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (afterCopy.envAt k g st.data) = true := hc.1
    rw [niche_spec] at hc1
    have hn : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 680) 0 = 2 ^ 64 - 1 := by
      rw [← h30]; exact of_decide_eq_true hc1
    have hmem : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by decide +kernel)
    exact .done _ (.inr ⟨_, hA.next (B := errRun) hm hpc (σ := []) (p := 4) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨RunP.congr hA.p hm.df hmem, by rw [hmem]; exact hn⟩⟩)
  · -- an `Execution`
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (afterCopy.envAt k g st.data) = false := hc.1
    rw [niche_spec] at hc1
    have hn : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 680) 0 ≠ 2 ^ 64 - 1 := by
      rw [← h30]; exact of_decide_eq_false hc1
    have hmem : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by decide +kernel)
    exact .done _ (.inl ⟨_, hA.next (B := okRun) hm hpc (σ := []) (p := 4) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨RunP.congr hA.p hm.df hmem, by rw [hmem]; exact hn⟩⟩)

end

#guard_axioms Now.write_stack
#guard_axioms RunP.move
#guard_axioms afterExec_step
#guard_axioms afterCopy_step

end

end ProverX64V3Clmul.Shim.CpuForm
