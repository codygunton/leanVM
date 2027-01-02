module

public import ProverAsm.Commit.X64.Keep.RunPublish
public import ProverAsm.Commit.X64.Keep.SegTail
import ProverAsm.Heavy

/-!
# A call past the initializer runs to its claim

At boundary `5` every call is past the initializer (`RunPast`). This module runs the program's own instructions from
there to the claim's `xchgb`, in the memory now.

- `PastCall.back`: from `initialize` right after `Once::call`, back into `absorb`. The other two places are in `absorb`.
- `runPast_claim`: from `RunPast` to a stop or to the claim's `xchgb` (`ClaimAt`), the block's flag clear. Its result is
  that of `sinkCut_claim`, which is for a call of `Once::call` that is one step.

Not here: the `xchgb` itself.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i : Nat} {m : MachineData} {γ : Ghost} {s : DataMem × (Claim → RLoc)}

/-- **`absorb` past the initializer**, with RSP and the frame of the load's cut, at the claim or at `initialize`'s
return. -/
structure InAbsorb (rt : Runtime) (Ss : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (ka first : Nat)
    (xs : List K) (m : MachineData) (st : MachineState) : Prop where
  df : st.data.df = false
  frame : ClaimFrame rt Ss m0 pin cx ka first xs m st.data.regs.get64 st.data.dmem
  pc : st.pc = Host.addrOf (ka + 83) ∨ st.pc = Host.addrOf (ka + 295)
  rsp : rspOf st.data = frameBase m + 8#64

/-- **From each of the three places into `absorb`.** `initialize` pops its frame and returns. It reads its return
address, and writes nothing. -/
theorem PastCall.back {ka ki first : Nat} {xs : List K} {st : MachineState}
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : PastCall rt Ss m0 pin cx ka ki first xs m st) (hF : Absorb.fsz + 8 ≤ (rspOf m).toNat)
    (hT : (rspOf m).toNat + 8 ≤ 2 ^ 64) (hm : Mapped st.data.dmem (frameBase m) 8) :
    Eventually (step1Acc (InRange (frameBase m) 8) (fun _ ↦ False) Host.exe)
      (fun s' ↦ s'.data.dmem = st.data.dmem ∧ InAbsorb rt Ss m0 pin cx ka first xs m s') st := by
  rcases h.place with ⟨hpc, hrsp⟩ | ⟨hpc, hrsp, hslot⟩
  · exact .done _ ⟨rfl, h.df, h.frame, hpc, hrsp⟩
  let mi : MachineData := { m with regs := m.regs.set64 .rsp (frameBase m), dmem := st.data.dmem }
  have hr : rspOf mi = frameBase m := by
    show (m.regs.set64 .rsp (frameBase m)).get64 .rsp = _
    exact get64_set64_self _ _ _
  have e1 : (frameBase m).toNat = (rspOf m).toNat - Absorb.fsz := sub_toNat_of_le (by omega)
  have hst : StackOk mi 0 := by
    refine ⟨Nat.zero_le _, ?_, fun j hj ↦ ?_⟩
    · rw [hr, e1]
      omega
    · show (st.data.dmem.get? (rspOf mi - BitVec.ofNat 64 0 + BitVec.ofNat 64 j)).isSome
      rw [hr, show frameBase m - BitVec.ofNat 64 0 = frameBase m from BitVec.sub_zero _]
      exact hm j (by omega)
  have hrun := OnceInit.back_ret hpi hst hpc (by rw [stackBelow, hr]; exact hrsp) fun _ _ ↦ rfl
  rw [hr] at hrun
  refine hrun.monoR fun s' ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h5, h4.trans h.df, ?_, .inr (h1.trans (hslot mi hr rfl)), h2⟩
  rw [h5]
  exact h.frame.of_regs h3

/-- **A call past the initializer runs to its claim's `xchgb`**, or a stop, in the memory now. Each step is one
instruction. It reads within `callRd` and writes only the call's stack. At the `xchgb` the call is at `ClaimAt` for its
entry taken in the memory now, and for the builder of the configuration `x` that this memory represents. Memory still
represents the model's state (`ClaimRep`), and the block's flag is clear. The call's return address is the entry's. -/
theorem runPast_claim {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (hP : RunPast rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hSs : Absorb.fsz + 8 ≤ Ss) :
    ∃ d0 x, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (st.data.dmem, canonLs x.2) x ∧
      AtStart (x.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) ∧
      retOf { m with dmem := st.data.dmem } = retOf m ∧
      (∀ m1, Sink.Tail { m with dmem := st.data.dmem } m1 → AbsorbPreW rt Ss lanes γ.rt x.1 pin.np pin.up pin.ups
        (flagsOf (frameAt m0 1344) st.data.dmem) (flagsDone (frameAt m0 1344) st.data.dmem)
        (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1) ∧
      Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
        (fun s' ↦ Stp s' ∨
          (ClaimAt rt Ss γ.rt x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st.data.dmem)
              (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka
              { m with dmem := st.data.dmem } s' ∧
            ClaimRep cx σ0 T sc lanes m0 pin w (dropRun s) (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s' ∧
            s'.data.dmem.get? (flagsPtr (frameAt m0 1344) s'.data.dmem +
              BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) = some 0)) st := by
  have hJ := hP.job
  have hC : RunClosed cx σ0 T sc lanes m0 pin a w st.data.dmem γ s := by
    rcases hJ.rep.2 with h | ⟨_, _, h⟩
    · exact h
    · exact absurd hP.once h.not_done
  have honce : OnceDone (frameAt m0 1344) st.data.dmem :=
    (samePRep_once (J := readJ m0 lanes pin) readJ_header hC.rep.1).mpr hP.once
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hSs' : Absorb.fsz ≤ Ss := Nat.le_of_add_right_le hSs
  obtain ⟨n1, n2, hmq⟩ := hJ.nums
  -- the call's precondition in the memory now
  obtain ⟨hpre, hI⟩ := hJ.callPre hC hs
  obtain ⟨d0, x, hR, hst, hA⟩ := apreW_of_sinkCallP hs.pre hs.stack hps hs.ctx hpre hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hword : word st.data.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  obtain ⟨hrt, -, -, -, -, -, -, hsJ, -⟩ := id hJ.call
  have hgs := hrt.2.2.2.2.1
  -- `absorb`'s state at its load of the word
  have hfrm : ∀ j < Absorb.fsz + 8, scratchRet m Ss (frameBase m + BitVec.ofNat 64 j) :=
    fun j hj ↦ scratchRet_frame hSs' hj
  have hback := hP.past.back hpi (by omega) n2 fun j hj ↦ hmq _ (hfrm j (by omega))
  obtain ⟨xl, xc, xn⟩ := repP_shape hR
  have hf : flagsOf (frameAt m0 1344) st.data.dmem =
      some (flagsPtr (frameAt m0 1344) st.data.dmem, flagsLen (frameAt m0 1344) st.data.dmem) := flagsOf_done honce
  -- the block passes `absorb`'s checks, so there is no panic
  have hwh := whole_of_fits hs.pre hs.stack hps hs.ctx hC.rep.1 hJ.fits hR
  rw [hf] at hwh
  -- to the `xchgb`, writing only the stack
  have hrun : Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
      (fun s' ↦ Stp s' ∨ ClaimAt rt Ss γ.rt x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st.data.dmem)
        (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka
        { m with dmem := st.data.dmem } s') st := by
    refine hback.thenR (fun _ _ h' ↦ .single (Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun _ h ↦ h.elim) h'))
      fun s' ⟨hd, hB⟩ ↦ ?_
    · have hq' := hfrm _ (Nat.lt_of_lt_of_le hq (Nat.le_add_left 8 Absorb.fsz))
      rw [← ProverAsm.Runtime.eq_add_of_inRange hq] at hq'
      exact .inl (.inl hq')
    obtain ⟨d, pc⟩ := s'
    have hd : d.dmem = st.data.dmem := hd
    obtain ⟨hdf, hfr, hpc, hrsp⟩ := hB
    obtain ⟨σ₁, e, m1, s0, b, fp, g, ht, hr1, -, ⟨hbl, hbc, hbn⟩, hL, hreg, hfr⟩ := hfr
    have hrs1 : rspOf m1 = rspOf m := (Sink.rspOf_tail ht :)
    have eB : rspOf m1 - BitVec.ofNat 64 Absorb.fsz = frameBase m := by rw [hrs1]
    -- `memcpy`'s GOT slot holds its address in both memories
    have hgot : ∀ j < 8, d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 j) =
        s0.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 j) := by
      obtain ⟨-, ⟨-, -, hgs2, -⟩, -⟩ := id hL.p
      have h1 := (hgs.1 "memcpy" (by decide)).1
      have h2 := (hgs2.1 "memcpy" (by decide)).1
      rw [hd]
      exact fun j hj ↦ (ProverAsm.Runtime.WordAt.byte h1 hj).trans (ProverAsm.Runtime.WordAt.byte h2 hj).symm
    have hrs0 : rspOf s0.data = frameBase m + 8#64 := by
      have hb0 : (Absorb.cLd.envAt ka g s0.data).regions[0]? =
          some (rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8) := by
        rw [Absorb.rs3_regions (k := ka) hL rfl rfl (d := s0.data)]
        rfl
      have h1 := (hL.m.regs .rsp (.ptr 0 8) (by decide +kernel)).trans (eval_ptr hb0 8)
      rw [eB] at h1
      exact h1
    have hO : AtO ka b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1
        ⟨d, Host.addrOf (ka + Absorb.cO.i)⟩ := by
      refine atO_of_load hL hL.p.2.2.1 hL.p.2.2.2.1 hreg (hrsp.trans hrs0.symm) hdf (fun j h8 hj ↦ ?_) (fun j hj ↦ ?_)
        hgot ?_
      · rw [eB]
        exact hfr j h8 hj
      · rw [eB, hd]
        exact hmq _ (hfrm j hj)
      · rw [hr1, hd]
        exact hJ.header hs
    -- `absorb`'s precondition in the memory now, for the configuration it represents
    have hT1 : Sink.Tail { m with dmem := st.data.dmem } { m1 with dmem := d.dmem } :=
      ⟨hd, ht.2.1, hr1.trans hword.symm, ht.2.2.2⟩
    have hA1 := hA _ hT1
    rw [hf] at hA1
    have hLift : Absorb.LiftL Ss { m1 with dmem := d.dmem }
        (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe) := fun s P h' ↦
      (liftL_call (S := Ss) hT1 s P h').of_imp fun _ _ h ↦ Kraken.Effects.AllAcc.mono (fun q hq ↦ .inr (.inl hq)) (fun _ h ↦ h) h
    have hsh : x.1.leaves = b.leaves ∧ x.1.cut = b.cut ∧ x.1.numLeaves = b.numLeaves :=
      ⟨xl.trans hbl.symm, xc.trans hbc.symm, xn.trans hbn.symm⟩
    rcases hpc with hpc | hpc
    · have hpc : pc = Host.addrOf (ka + Absorb.c13.i) := hpc
      subst hpc
      exact (tail_found hpa hO hSs' hsh hA1 hLift).monoR fun _ h' ↦ h'.imp (fun h ↦ absurd hwh h.2) fun h' ↦ ⟨_, hT1, by rw [hf]; exact h'⟩
    · have hpc : pc = Host.addrOf (ka + Absorb.cO.i) := hpc
      subst hpc
      exact (tail_back hpa hO hSs' hsh hA1 hLift).monoR fun _ h' ↦ h'.imp (fun h ↦ absurd hwh h.2) fun h' ↦ ⟨_, hT1, by rw [hf]; exact h'⟩
  have hret : retOf { m with dmem := st.data.dmem } = retOf m := by
    rw [retOf_eq_word, retOf_eq_word]
    exact congrArg Int64.ofBitVec hP.past.frame.ret
  refine ⟨d0, x, hR, hst, hret, hA, (eventually_accFrame hrun).monoR fun s' ⟨hs', hk⟩ ↦ hs'.imp_right fun hs' ↦ ?_⟩
  -- memory represents the model's state, in which the block is at its first step
  obtain ⟨⟨-, d1, y, hRy, -⟩, -⟩ := id hC.rep.1
  obtain ⟨hxs, d2, z, hRz, hz, -⟩ := id hJ.pre
  have hy := (atStart_detP (d := s.1) (ls' := (dropRun s).2) (layout_of_pin hs.pre hs.stack hps) hRz hRy
    (lt_of_atStartP hRz hz)).mp hz
  have hr := claimAt_repP (m := { m with dmem := st.data.dmem }) hs.pre hs.stack hps hs.ctx hpa hword hxs hsJ hR
    hC.rep.1 hk hs'
  exact ⟨hs', hr, hr.2.2.2.2 d1 _ y hRy hy⟩

end

end

#guard_axioms PastCall.back
#guard_axioms runPast_claim

end ProverAsm.Commit.X64.Keep
