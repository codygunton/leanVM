module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanReady
public import ProverX64V3Clmul.Execute.ExecOnce.SrcCall
public import ProverX64V3Clmul.Execute.ExecOnce.ListsFrom
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.Glue2
import ProverAsm.Heavy

/-!
# The plan at the call, from the state at 1216 (x86-64)

`planIn_1229`: `PlanIn` for the plan `planNew cp wit`, from the cut's words, the parts' loop's memory (`CallMem`), the
index table (`IdxAt`, what the dispatch must hand over) and the entry's program (`ProgSrc`, `HintsAt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.Execute
open ProverAsm.Model.End (ReadsIn)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {cp : Compiled}
  {wit : List (String × List (List E))} {g1 : Nat → BitVec 64} {Es : List Region} {F : DataMem → Prop}
  {ph : Nat → PartHdr} {pn : Nat → Nat → BitVec 64} {hp : BitVec 64} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat}
  {lp : BitVec 64} {lq : Nat → BitVec 64} {G : DataMem → Prop} {mf : Nat} {v0 v1 : E} {g : Nat → BitVec 64}
  {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64} {st : MachineState} {d : MachineData} {σ' : RtState}
  {B wb E' : List Region} {K : HeldLaws} {pr : LeanIsaProgram} {ops : BitVec 64}

/-- **The plan's bytes at the call from 1216.** `hnd`, `hB`: the plan's buffers are blocks of the function's. -/
theorem planSrc_1229 (he : Entry c) (hA : AtD k c D c1216 P g st) (hd : SegIn c st.data d) (hrt : c.fr.RtNow σ' B d)
    (hC : CallMem c (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) H ss ps hsv lp cp.hints.length lq
      (listLen cp.hints) (listFirst cp.prog.size cp.hints) G mf cp.prog.size v0 v1 g h pt pg d.dmem)
    (hw : WitOf c wit (witWe c)) (hP : PSt c (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) (eoTasks cp.hints) H
      ss ps hsv) (hlen : hsv.length = (hmFold cp.prog.size cp.hints cp.hints.length).2.2)
    (h31 : g 31 = BitVec.ofNat 64 cp.prog.size) (h34 : g 34 = lp) (h45 : g 45 = BitVec.ofNat 64 cp.hints.length)
    (h66 : g 66 = BitVec.ofNat 64 hsv.length) (h70 : g 70 = hp) (h64 : hsv.length < 2 ^ 64)
    (hB : ∀ b ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E', b ∈ B)
    (hI : AtOk d.dmem (g 32) cp.prog.size (hmFold cp.prog.size cp.hints cp.hints.length).1)
    (hIb : (g 32, 4 * cp.prog.size) ∈ E') (hQ : HintsAt c c.m0.dmem cp lq) (hO : ProgSrc c c.m0.dmem cp ops)
    (hs0 : ∀ q, ProgIn c q → d.dmem.get? q = c.m0.dmem.get? q) (h32 : cp.prog.size < 2 ^ 32) :
    ∃ hdr, PlanSrc (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E')) d.dmem (reg d .rsi) cp
      (planIds cp wit) (planMark cp wit) (hmFold cp.prog.size cp.hints cp.hints.length).1 hdr ∧ hdr.lfirst = planFirst cp ∧ hdr.program = c.prog := by
  have nw : ∀ {b : Region}, b ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E' →
      NoWrap b.1 b.2 := fun hb ↦ (hrt.at'.2.1.2.2 _ ((hrt.live _).mpr (.inl (hB _ hb)))).2.1
  have hmemS : hsv.length ≠ 0 → (hp, 4 * hsv.length) ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp)
      lp cp.hints.length E' := fun hne ↦ by
    refine List.mem_append_left _ ?_
    show _ ∈ hsBlk (hmFold cp.prog.size cp.hints cp.hints.length).2.2 hp
    unfold hsBlk
    rw [← hlen, ite_eq_right hne]
    exact List.mem_singleton_self _
  have hmemL : cp.hints.length ≠ 0 → (lp, 32 * cp.hints.length) ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F
      ph pn hp) lp cp.hints.length E' := fun hne ↦ by
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    unfold lsBlk
    rw [ite_eq_right hne]
    exact List.mem_singleton_self _
  have hmemI : (g 32, 4 * cp.prog.size) ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp
      cp.hints.length E' := List.mem_append_right _ (List.mem_append_right _ hIb)
  -- A buffer without a byte does not wrap.
  have nw0 : ∀ {a : BitVec 64} {n m : Nat}, (n ≠ 0 → NoWrap a (m * n)) → NoWrap a (m * n) := fun {a n m} hh ↦ by
    by_cases hz : n = 0
    · subst hz
      exact Nat.le_of_lt (by simpa using a.isLt)
    · exact hh hz
  have hW := planWords_1229 hA hd h31 (by omega)
  have hL32 : cp.hints.length < 2 ^ 64 := by
    by_cases hz : cp.hints.length = 0
    · omega
    · have := nw (hmemL hz)
      unfold NoWrap at this
      dsimp only at this
      omega
  have hln : ∀ j (hj : j < cp.hints.length), listLen cp.hints j = cp.hints[j].2.length := fun j hj ↦ by
    unfold listLen
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  refine ⟨_, planSrc_call (cp := cp) (ops := ops) hw hP (modelAt_plan rfl rfl) hC.cnt.1.1 hW
    hd.rsi rfl hln (fun j _ ↦ rfl) (fun j hj ↦ ?_) h34 ?_ ?_ h70 ⟨hI, nw hmemI⟩ hQ hO hs0 ?_ (fun _ ↦ hmemI)
    ⟨nw0 fun hz ↦ nw (hmemL hz), hmemL⟩ ⟨nw0 fun hz ↦ nw (hmemS hz), fun i hi ↦ ?_⟩, rfl, rfl⟩
  · rw [hlen]
    exact listFirst_le hj
  · rw [h45, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL32]
  · rw [h66, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  · exact (win_safe he hrt hd.rsp hd.keeps (o := 608) (n := 72) (by decide) (by decide) (by decide)).1
  · exact .inr (.inr (.inr ⟨_, hmemS (by omega), ProverAsm.Runtime.inRange_add hi⟩))

#guard_axioms planSrc_1229

/-- **The plan at the call from 1216.** `hnd`, `hB`: the plan's buffers are blocks of the function's. -/
theorem planIn_1229 (he : Entry c) (hA : AtD k c D c1216 P g st) (hd : SegIn c st.data d) (hrt : c.fr.RtNow σ' B d)
    (hC : CallMem c (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) H ss ps hsv lp cp.hints.length lq
      (listLen cp.hints) (listFirst cp.prog.size cp.hints) G mf cp.prog.size v0 v1 g h pt pg d.dmem)
    (hw : WitOf c wit (witWe c)) (hP : PSt c (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) (eoTasks cp.hints) H
      ss ps hsv) (hlen : hsv.length = (hmFold cp.prog.size cp.hints cp.hints.length).2.2)
    (h31 : g 31 = BitVec.ofNat 64 cp.prog.size) (h34 : g 34 = lp) (h45 : g 45 = BitVec.ofNat 64 cp.hints.length)
    (h66 : g 66 = BitVec.ofNat 64 hsv.length) (h70 : g 70 = hp) (h64 : hsv.length < 2 ^ 64)
    (hB : ∀ b ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E', b ∈ B)
    (hI : AtOk d.dmem (g 32) cp.prog.size (hmFold cp.prog.size cp.hints cp.hints.length).1)
    (hIb : (g 32, 4 * cp.prog.size) ∈ E') (hQ : HintsAt c c.m0.dmem cp lq) (hO : ProgSrc c c.m0.dmem cp ops)
    (hs0 : ∀ q, ProgIn c q → d.dmem.get? q = c.m0.dmem.get? q) (hwf : PlanWF (planNew cp wit).1)
    (hins : InsMatch (planNew cp wit).1 pr) (h0 : 0 < cp.prog.size) (h32 : cp.prog.size < 2 ^ 32)
    (hm : cp.prog.size + 2 < ProverAsm.Model.Hints.maxIndex) :
    PlanIn (fixedKit (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length
      E')) K) (planNew cp wit).1 pr cp.prog.size
      (callState (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) mf cp.prog.size v0 v1) d := by
  obtain ⟨hdr, h1, h2, h3⟩ := planSrc_1229 (wb := wb) (E' := E') he hA hd hrt hC hw hP hlen h31 h34 h45 h66 h70 h64 hB hI hIb hQ hO hs0 h32
  exact planIn_call rfl rfl hd hC h1 h2 h3 hwf hins h0 h32 hm

#guard_axioms planIn_1229

end

end ProverX64V3Clmul.Execute.ExecOnce
