module

public import ProverX64V3Clmul.Shim.CpuForm.Copy
public import ProverAsm.Contract.Prove.FormFree
public import ProverAsm.Contract.Prove.FormJoin
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `cpu::prove` on the one form: a run that failed, and the return

- `FinP`: the result written, before the return;
- `errRun_step`: `Execution`'s error copied to the result, the lanes' buffer freed when its capacity is not `0`
  (`Leaves.free`), to `tail 96` or the return;
- `tail_step`: the return.
-/

namespace ProverX64V3Clmul.Shim.CpuForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Contract.Prove.Form (EnvVocab Leaves Source Freed Clean RunOf not_source_of_live)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (unm_of_kept)
open ProverX64V3Clmul.Shim.CpuProve (errRun tail base frameRs mk_regions region0 base0 resultAt_exec err_fields
  fieldOf_move proveBytes_err)
open ProverX64V3Clmul.Shim.ExecuteWith (inRange_of)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

set_option Elab.async false

@[expose] public section

variable {Trace Block : Type}

sym_walk wErrRun := run code (jumpTable code) CpuProve.cuts errRun.i errRun.S

sym_walk wTail67 := run code (jumpTable code) CpuProve.cuts (tail 67).i (tail 67).S

sym_walk wTail96 := run code (jumpTable code) CpuProve.cuts (tail 96).i (tail 96).S

/-- **Before the return**: the state (`Now`) with the result's blocks handed out, the result none of the runtime's; for
a rate in `1..=4` a run that the model allows (`RunOf`); the slot holds the model's bytes on it. -/
def FinP [Kraken.Labels] (V : EnvVocab) (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (E : V.Env) (dt : Option GPowHdr) (m0 : MachineData) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ1 E1 dt1 rbl C', Now V rt S E dt σ0 m0 σ1 E1 dt1 rbl d ∧ SlotsKept σ1 [(reg m0 .rdi, 296)] ∧
    (1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4 → RunOf C (V.threads E1) x program C') ∧
    ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc) (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
      (fieldOf d.dmem (reg m0 .rdi)) d.dmem
      (proveBytes C' x.prog x.input program program.decoded.witness (reg m0 .r9).toNat) rbl

section
variable [Host] {V : EnvVocab} {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 σ1 : RtState} {E E1 : V.Env}
  {dt dt1 : Option GPowHdr} {m0 d : MachineData} {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl hd : List HeapBlock}

/-- The result's slot is none of the runtime's. -/
theorem Now.slot (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0) :
    SlotsKept σ1 [(reg m0 .rdi, 296)] := fun q hq i hi ↦ by
  obtain rfl := List.mem_singleton.mp hq
  exact N.not_own H (.inr ⟨_, List.mem_cons_self, inRange_of (H.objsOk _ List.mem_cons_self).2.1 hi⟩)

/-- **The state after `free` of blocks `F` handed out since the entry**, the blocks `hd'` left: `free` writes its stack,
the runtime's memory and `F`, and gives the runtime `F` only. -/
theorem Now.free {F hd' : List HeapBlock} {σ2 : RtState} {d2 : MachineData}
    (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 (hd' ++ F) d) (H : In V PR rt S σ0 E dt x PW program bl m0) (hW : V.Swaps)
    (hS : Sc + CpuProve.frameSize ≤ S) (hrsp : rspOf d = base m0)
    (hpost : RtPost rt Sc σ1 σ2 (InRegions F) d d2) (hdf : d2.df = false) (hhole : HoleKept d d2)
    (hsub : ∀ b ∈ σ2.live, b ∈ σ1.live) (hkeep : ∀ b ∈ σ1.live, b ∉ F → b ∈ σ2.live) :
    Now V rt S E dt σ0 m0 σ2 E1 dt1 hd' d2 := by
  have hnd := List.pairwise_append.mp N.leaves.out.1
  have hbF : ∀ b ∈ F, b ∈ hd' ++ F := fun b hb ↦ List.mem_append_right _ hb
  have hbd : ∀ b ∈ hd', b ∈ hd' ++ F := fun b hb ↦ List.mem_append_left _ hb
  have off : ∀ p, InRegions (hd' ++ F) p → ¬ V.Bytes E1 d.dmem p ∧ ¬ TableMem dt1 p := fun p hp ↦
    ⟨fun h ↦ (N.leaves.bytes p h).2.1 hp, fun h ↦ (N.leaves.tableOff p h).2 hp⟩
  refine ⟨Leaves.free H.laws hW N.leaves (m' := { m0 with dmem := d2.dmem }) (R := scratch d Sc) (F := F)
    (hpost.2.2.2.1.mono fun a h ↦ ?_) hpost.1.2 ⟨fun _ _ ↦ rfl, N.leaves.post.1.2.trans hpost.1.2⟩ H.df hhole
    ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩ (fun p hp ↦ ?_) (fun p ⟨b, hb, hp⟩ ↦ ⟨?_, off p ⟨b, hbF b hb, hp⟩⟩)
    (fun b hb hl ↦ ?_) (fun p hp ↦ hpost.2.2.2.2.1 p hp) hsub hkeep
    ⟨hnd.1, fun b hb ↦ ⟨(N.leaves.out.2 b (hbd b hb)).1, ?_, (N.leaves.out.2 b (hbd b hb)).2.2⟩⟩
    fun p ⟨b, hb, hp⟩ ↦ off p ⟨b, hbd b hb, hp⟩, hdf⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · have hs := (scratch_callee H.rt hS hrsp hp).1
    exact ⟨H.stack_clean hs, .inr hs⟩
  · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    exact (N.leaves.out.2 b (hbF b hb)).2.2 i hi
  · by_contra hn
    obtain ⟨hpos, -, hsrc⟩ := N.leaves.out.2 b (hbF b hb)
    exact not_source_of_live H.rt.2.2.1 (fun c hc h0 ↦ hc.elim (fun h ↦ absurd h List.not_mem_nil)
      fun h ↦ H.laws.lines_live H.state c h h0) hl hn hpos (hsrc 0 hpos)
  · exact hkeep b (N.leaves.out.2 b (hbd b hb)).2.1 fun h ↦ hnd.2.2 b hb b h rfl

/-- **An error**: `Execution`'s error copied to the result, the lanes' buffer freed when its capacity is not `0`. -/
theorem errRun_step (hp : Placed code k) (hfree : FreeSpec rt Sc) (hW : V.Swaps) (hS : Sc + CpuProve.frameSize ≤ S)
    (H : In V PR rt S σ0 E dt x PW program bl m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH errRun (ErrP V XR rt S E dt σ0 m0 x program)
      g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done V C rt S σ0 E dt m0 x program st' ∨
      ∃ g', At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH (tail 96)
        (FinP V C rt S σ0 E dt m0 x program) g' st') st := by
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have hreg : (errRun.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  obtain ⟨⟨hr1, hr4, σ1, E1, dt1, ebl, kbl, N, htop, ⟨run, ks⟩, hrel, -, -, -, hkbl, hrun⟩, hniche⟩ := hA.p
  cases run with
  | ok e => exact absurd hniche hrun.1
  | error e =>
  obtain ⟨-, hres⟩ := hrun
  have hpb : proveBytes (withRun C (.error e, ks)) x.prog x.input program program.decoded.witness
      (reg m0 .r9).toNat = .error (.execution e) := proveBytes_err ⟨hr1, hr4⟩ rfl
  have hof : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4 →
      RunOf C (V.threads E1) x program (withRun C (.error e, ks)) := fun _ ↦ ⟨_, hrel, rfl⟩
  -- the result after the leaf's copy
  have hresult : ∀ {S' : SState} {d : MachineData}, Match (errRun.envAt k g st.data) S' d →
      (∀ j < 13, ∀ t < 8, findWrite 1 (8 * j + t) S'.mem = some (.var (31 + j), t)) →
      (∀ j < 13, ⟨0, 680 + 8 * (j + 1), 8, .var (31 + j)⟩ ∈ S'.known) →
      ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf d.dmem (reg m0 .rdi)) d.dmem
        (proveBytes (withRun C (.error e, ks)) x.prog x.input program program.decoded.witness (reg m0 .r9).toNat)
        ebl := fun hm hw hk ↦ by
    rw [hpb]
    exact resultAt_exec (resultAt_congr (fun j hj ↦ err_fields hreg hm hw hk hj) hres)
  have hcap0 : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval
      (errRun.envAt k g st.data) = b → b = decide (g 20 = 0) := fun h ↦
    ProverAsm.Runtime.X64.FinishGrow.cZero_spec (x := .var 20) h
  refine At2.walk hp hA (cuts := CpuProve.cuts) (jt := jumpTable code) wErrRun ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- capacity `0`: the return
    intro st' ⟨hm, hc, hpc⟩
    have h0 : g 20 = 0 := of_decide_eq_true (hcap0 hc.1).symm
    have hk0 : kbl = [] := by rw [hkbl, h0]; rfl
    rw [hk0, List.append_nil] at N
    obtain ⟨h1, h2, hL, -⟩ := exit_now H hS1 hA hreg hm hpc
      (lim := [(0, 0, CpuProve.frameSize), (1, 0, 104)]) (by decide +kernel) (by decide +kernel) N
    exact .done _ (.inl ⟨h1, h2, σ1, E1, dt1, ebl, _, hL, N.slot H, hof,
      hresult hm (by decide +kernel) (by decide +kernel)⟩)
  · -- the call of `free` of the lanes' buffer
    intro st1 ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval
        (errRun.envAt k g st.data) = false := hc.1
    have h0 : g 20 ≠ 0 := of_decide_eq_false (hcap0 hc1).symm
    have hc0 : (g 20).toNat ≠ 0 := fun h ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hkb : kbl = [(g 21, 200 * (g 20).toNat)] := by
      rw [hkbl]
      simp [vecBlock, hc0]
    have hkm : (g 21, 200 * (g 20).toNat) ∈ ebl ++ kbl :=
      List.mem_append_right _ (by rw [hkb]; exact List.mem_singleton_self _)
    have hkin := (N.leaves.out.2 _ hkm).2.1
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) (by decide +kernel)]
      show (errRun.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [base0 hreg]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 21 := hm.regs .rdi (.var 21) (by decide +kernel)
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, CpuProve.frameSize), (1, 0, 104)]) (by decide +kernel)
    have N1 : Now V rt S E dt σ0 m0 σ1 E1 dt1 (ebl ++ kbl) st1.data := N.walk H hS1 hm.df (hm.kept_ro hA.wf)
      (hso1.mono fun a h ↦ inLim_w0' H hS1 hreg (by decide +kernel) h)
    have hrt := rtpre_callee H hS N1 hrsp
    have hlm := hrt.2.2.1.2.2 _ hkin
    have hPc : FreePre rt Sc σ1 (200 * (g 20).toNat) st1.data ∧ st1.data.df = false :=
      ⟨⟨hrt, .inr ⟨by rw [hrdi]; exact hkin, by rw [hrdi]; exact hlm.1, by rw [hrdi]; exact hlm.2.1⟩⟩, N1.df⟩
    have hres1 := hresult hm (by decide +kernel) (by decide +kernel)
    have hin : ∀ a, InRange (g 21) (200 * (g 20).toNat) a → InRegions kbl a := fun a h ↦ by
      rw [hkb]
      exact ⟨_, List.mem_singleton_self _, h⟩
    refine Eventually.mono (At2.call hA hm hpc (hfree σ1 (200 * (g 20).toNat)) hPc rfl
      (B := tail 96) (H' := CpuProve.NoH) (P' := FinP V C rt S σ0 E dt m0 x program) (σ := []) (res := [])
      (resM := []) (p := 4) (lim := [(0, 0, CpuProve.frameSize), (1, 0, 104)]) (clim := []) (cp := [])
      (Rc := fun a ↦ Out V E dt σ0 S m0 a ∨ Unm m0 a) (by decide +kernel) ?_) fun st2 h ↦ .inr ⟨_, h⟩
    rintro st2 ⟨⟨σ', hcase, hhole⟩, hdf2⟩
    rw [hrdi] at hcase
    obtain ⟨hpost, hlv⟩ : RtPost rt Sc σ1 σ' (InRange (g 21) (200 * (g 20).toNat)) st1.data
        st2.data ∧ σ'.live = σ1.live.erase (g 21, 200 * (g 20).toNat) := by
      rcases hcase with ⟨h, -⟩ | ⟨-, h, hl⟩
      · exact absurd h hlm.2.2.1
      · exact ⟨h, hl⟩
    -- what `free` writes
    have hRc : ∀ a, (σ1.own a ∨ scratch st1.data Sc a ∨ InRange (g 21) (200 * (g 20).toNat) a ∨
        (st1.data.dmem.get? a).isNone) → Out V E dt σ0 S m0 a ∨ Unm m0 a := fun a h ↦ by
      rcases h with h | h | h | h
      · exact H.src_out (N1.leaves.own a h)
      · exact .inl (.inr (.inl (scratch_callee H.rt hS hrsp h).2))
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h
        exact H.src_out ((N1.leaves.out.2 _ hkm).2.2 i hi)
      · exact .inr (unm_of_kept N1.leaves.post.1.2 h)
    have N2 : Now V rt S E dt σ0 m0 σ' E1 dt1 ebl st2.data := by
      refine N1.free H hW hS hrsp ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_,
        hpost.2.2.2.2.2⟩ hdf2 hhole (fun b hb ↦ ?_) fun b hb hn ↦ ?_
      · exact h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left (hin a)
      · exact (hpost.2.2.2.2.1 a h).imp_right fun h ↦ h.imp_right (hin a)
      · rw [hlv] at hb
        exact List.mem_of_mem_erase hb
      · rw [hlv]
        exact (List.mem_erase_of_ne fun e ↦ hn (by rw [hkb, e]; exact List.mem_singleton_self _)).mpr hb
    refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ .inr (.inl (hRc a h)), fun a h ↦ h, fun r b n hr i hi h ↦
        not_ent h ((regions_ent H hS1 hreg hr).2 i hi), hpost.1.2, hpost.1.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : (tail 96).rs.length ≤ 4),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
        (h.elim id False.elim)), σ', E1, dt1, ebl, _, N2, N2.slot H, hof, ?_⟩
    -- the result kept by `free`
    have hresk : ∀ i < 296, st2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦
      hpost.2.2.2.1 _ fun h ↦ not_ent (hRc _ h) (ent_obj H hS1 (q := (reg m0 .rdi, 296)) List.mem_cons_self hi)
    rw [hpb] at hres1 ⊢
    exact resultAt_exec (resultAt_congr (fun j hj ↦ fieldOf_move (N := 296) hresk (by omega)) hres1)

/-- **The return.** -/
theorem tail_step (hp : Placed code k) (hS : CpuProve.frameSize ≤ S) (H : In V PR rt S σ0 E dt x PW program bl m0)
    {i : Nat} (hi : i = 67 ∨ i = 96) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH (tail i)
      (FinP V C rt S σ0 E dt m0 x program) g st) :
    Eventually (step1 Host.exe) (Done V C rt S σ0 E dt m0 x program) st := by
  have hreg : ((tail i).envAt k g st.data).regions = frameRs m0 := mk_regions hA
  obtain ⟨σ1, E1, dt1, rbl, C', N, hsl, hof, hres⟩ := hA.p
  have hwalk : ∀ {lv : List Leaf}, run code (jumpTable code) CpuProve.cuts (tail i).i (tail i).S = some lv →
      AllOf (fun lf ↦ lf.stop.RetOk ((tail i).envAt k g st.data) k) lv →
      AllOf (fun lf ↦ ∀ st', lf.Holds ((tail i).envAt k g st.data) k st' →
        Eventually (step1 Host.exe) (Done V C rt S σ0 E dt m0 x program) st') lv →
      Eventually (step1 Host.exe) (Done V C rt S σ0 E dt m0 x program) st :=
    fun hw hr hc ↦ At2.walk hp hA hw hr hc
  -- the one `ret` leaf of either tail
  have hleaf : ∀ {S' : SState} {st' : MachineState}, Match ((tail i).envAt k g st.data) S' st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((tail i).envAt k g st.data)) →
      exitOk CpuProve.frameSize (tail i).toCut S' (.var 16) [] = true → S'.mem = [] →
      Done V C rt S σ0 E dt m0 x program st' := by
    intro S' st' hm hpc hok hmem
    obtain ⟨h1, h2, hL, -⟩ := exit_now H hS hA hreg hm hpc hok rfl N
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
    exact ⟨h1, h2, σ1, E1, dt1, rbl, C', hL, hsl, hof, by rw [hd]; exact hres⟩
  rcases hi with rfl | rfl
  · refine hwalk wTail67 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
    exact hleaf hm hpc (by decide +kernel) (by decide +kernel)
  · refine hwalk wTail96 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
    exact hleaf hm hpc (by decide +kernel) (by decide +kernel)

end

#guard_axioms Now.free
#guard_axioms errRun_step
#guard_axioms tail_step

end

end ProverX64V3Clmul.Shim.CpuForm
