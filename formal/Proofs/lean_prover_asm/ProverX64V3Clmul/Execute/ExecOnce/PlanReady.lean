module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanCall
public import ProverX64V3Clmul.Execute.ExecOnce.CallReady
import ProverAsm.Heavy

/-!
# `PlanIn` at `segments::run`'s call (x86-64)

`planIn_call`: the plan's bytes (`PlanSrc`, from `planSrc_call`) and the model's facts of `planNew` are `PlanIn`, for
the kit whose shared reads are `R`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)

public section

variable [Host] {c : Call} {hs : List (Nat × List RHint)} {cp : Compiled} {wit : List (String × List (List E))}
  {g1 : Nat → BitVec 64} {Es : List Region} {F : DataMem → Prop} {ph : Nat → PartHdr} {pn : Nat → Nat → BitVec 64}
  {hp : BitVec 64} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {lp : BitVec 64} {L : Nat}
  {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {G : DataMem → Prop} {mf nc : Nat} {v0 v1 : E} {g : Nat → BitVec 64}
  {h : GPowHdr} {pt : VecHdr}
  {pg : Nat → BitVec 64} {d0 d : MachineData} {R : BitVec 64 → Prop} {K : HeldLaws} {pr : LeanIsaProgram}
  {hdr : PlanHdr}

/-- **The plan at the call.** `hsrc`: its bytes; `hwf`, `hins`: `start`'s program. -/
theorem planIn_call (hn : cp.prog.size = nc) (hh : cp.hints = hs) (hd : SegIn c d0 d)
    (hC : CallMem c (planPCx c nc hs wit g1 Es F ph pn hp) H ss ps hsv lp L lq ln fs G mf nc v0 v1 g h pt pg d.dmem)
    (hsrc : PlanSrc R d.dmem (reg d .rsi) cp (planIds cp wit) (planMark cp wit)
      (hmFold cp.prog.size cp.hints cp.hints.length).1 hdr) (hf : hdr.lfirst = planFirst cp)
    (hpr : hdr.program = c.prog)
    (hwf : PlanWF (planNew cp wit).1) (hins : InsMatch (planNew cp wit).1 pr) (h0 : 0 < nc) (h32 : nc < 2 ^ 32)
    (hm : nc + 2 < ProverAsm.Model.Hints.maxIndex) :
    PlanIn (fixedKit R K) (planNew cp wit).1 pr nc
      (callState (planPCx c nc hs wit g1 Es F ph pn hp) mf nc v0 v1) d where
  shared := by
    refine ⟨hdr, fun d' hag ↦ hsrc.shared (hf ▸ planLists_new) (hn ▸ h0) (hn ▸ h32) (hn ▸ hm) hag, ?_⟩
    have e : memA c + BitVec.ofNat 64 728 = c.fr.base + BitVec.ofNat 64 2224 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hd.rdx, hpr]
    exact e.symm ▸ hC.s.w.prog
  wf := hwf
  ins := hins
  size := hn
  streams := streams_call hn hh mf
  marks := marks_call hn hh

#guard_axioms planIn_call

end

end ProverX64V3Clmul.Execute.ExecOnce
