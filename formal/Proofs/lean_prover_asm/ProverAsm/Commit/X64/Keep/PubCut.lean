module

public import ProverAsm.Commit.X64.Keep.PubBound
public import ProverAsm.Commit.X64.Keep.PubFlag
import ProverAsm.Heavy

/-!
# A cold sink call from boundary `1` to its claim's `xchgb`

The call waited at the return of its `Once::call` (`SinkCut`), and other claims' steps can have changed memory. This
module runs the program's own instructions from there.

- `scratchRet_frame`: the bytes of a frame below RSP are the call's stack.
- `sinkCut_claim`: from `SinkCut` to the claim's `xchgb`, the block's flag clear. `whole_of_sinkAt0`: the block passes
the checks of `absorb`, so the call makes no stop.

The route: `initialize` returns in the memory now (`back_here`), so `absorb` is at its cut `cO`. The call's precondition
holds of the memory now, so `absorb`'s does, for the configuration that this memory represents (`apreW_of_sinkCallP`).
That gives `absorb`'s own facts at `cO` (`AtO.to_cO`), and its checks lead to the `xchgb` (`claim_tailR`).

Not here: the `xchgb` itself, and the field `seg` at boundary `1`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- Byte `j` of a frame of `F` bytes below RSP, or of the return address above it, is in the call's `S` bytes of
stack. -/
theorem scratchRet_frame {m : MachineData} {S F j : Nat} (hF : F ≤ S) (hj : j < F + 8) :
    scratchRet m S (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 j) := by
  have e : rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 j =
      rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F + j) := by bv_omega
  rw [e]
  exact ProverAsm.Runtime.inRange_add (by omega)

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **A block that fits passes the checks of `absorb`** (`Fits`, in the model's memory), for the builder of each
configuration that the memory `d` represents. -/
theorem whole_of_fits (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    {first : Nat} {xs : List K} {d : DataMem} {s : DataMem × (Claim → MLoc)}
    (hM : readPRep cx σ0 T sc lanes m0 pin w d s)
    (hF : (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b first xs.length s.1) {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (d, canonLs x.2) x) :
    Absorb.Whole x.1 first xs (flagsOf (frameAt m0 1344) d) := by
  obtain ⟨hxl, hxc, hxn⟩ := repP_shape hR
  obtain ⟨⟨hi, -⟩, -⟩ := id hM
  obtain ⟨f1, f2, f3, -, f5⟩ : MerkleFits (frameAt m0 1344) cx.sh.b first xs.length s.1 := hF
  rw [inv_rows hi] at f1
  rw [inv_leaves hi] at f3
  rw [inv_cut hi] at f5
  have hbh : cx.sh.b ≤ cx.sh.h := by
    rw [hcx.hb, hcx.hh]; exact Nat.le_trans (Nat.le_add_right _ _) (b_of_pin h hps).2
  refine ⟨cx.sh.b, by rw [hxl, hcx.hlh]; exact f1, f2, by rw [hxn, hcx.hh]; exact f3, ?_, fun f hf ↦ ?_⟩
  · rw [hxc, hcx.hc]
    by_cases hc : (builder0 lanes m0).cut = 0
    · rw [hc]; exact Nat.zero_le _
    · exact f5 hc
  · by_cases ho : OnceDone (frameAt m0 1344) d
    · rw [flagsOf_done ho] at hf
      rw [← Option.some.inj hf, hxn]
      exact (samePRep_flags (layout_of_pin h hS hps) hM ho).2.trans (Nat.pow_div hbh (by decide)).symm
    · unfold flagsOf at hf
      rw [ite_eq_right ho] at hf
      cases hf

/-- **The call's block passes the checks of `absorb`**, for the builder of each configuration that the memory
represents: the job's clause `fits` says so of the model's memory. -/
theorem whole_of_sinkAt0 (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg)
    {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s) {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (st.data.dmem, canonLs x.2) x) :
    Absorb.Whole x.1 (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
      (flagsOf (frameAt m0 1344) st.data.dmem) :=
  whole_of_fits h hS hps hcx h0.rep h0.fits hR

/-- **A cold call from boundary `1` to its claim's `xchgb`**. The call is at `SinkCut` in the state `st`, its
memory representing the model's state `s`, and `σ₀` is a runtime state that the pool's machine can be in (`SinkSees`).
Each step is one instruction. It reads within `callRd` and writes only the call's stack.

At the `xchgb` the call is at `ClaimAt` for its entry taken in the memory of `st`, and for the builder of the
configuration `x` that this memory represents. Memory still represents `s` (`ClaimRep`), and the block's flag is clear.
The call's return address is the one of its entry `m`. `absorb`'s precondition holds of the memory of `st`. -/
theorem sinkCut_claim {ka ki Sc : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hs : SinkCut rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s)
    {σ₀ : RtState}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) :
    ∃ d0 x, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (st.data.dmem, canonLs x.2) x ∧
      AtStart (x.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) ∧
      retOf { m with dmem := st.data.dmem } = retOf m ∧
      (∀ m1, Sink.Tail { m with dmem := st.data.dmem } m1 → AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups
        (flagsOf (frameAt m0 1344) st.data.dmem) (flagsDone (frameAt m0 1344) st.data.dmem)
        (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1) ∧
      Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
        (fun s' ↦
          (ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st.data.dmem)
              (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka
              { m with dmem := st.data.dmem } s' ∧
            ClaimRep cx σ0 T sc lanes m0 pin w s (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) s' ∧
            s'.data.dmem.get? (flagsPtr (frameAt m0 1344) s'.data.dmem +
              BitVec.ofNat 64 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) = some 0)) st := by
  -- the call's precondition in the memory now, from the runtime state `σ₀`
  obtain ⟨σ, hpre0⟩ := hs.entry.callPre h hS hps hfa
  have hpre1 := sinkCallPre_sees hpre0 (sinkSees_data (m' := { m with dmem := st.data.dmem }) rfl hsees)
  have hpre := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre1
  have hI := claimImage_of_readP h hRI hpre (live_of_sees hsees)
  obtain ⟨d0, x, hR, hst, hA⟩ := apreW_of_sinkCallP h hS hps hcx hpre hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hword : word st.data.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  obtain ⟨hrt, -, -, -, -, hInv, -, -, -, -, -, hsJ, -⟩ := id hpre
  obtain ⟨-, -, -, -, hgs, -⟩ := hrt
  -- the return of `Once::call`, in the memory `dc`
  obtain ⟨d, dc, σ₁, b, fp, done, ⟨hbl, hbc, hbn⟩, hw, ⟨m1, ht, hb⟩, hag⟩ := hs.back
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail ht).trans rfl
  have hp1 : reg m1 .rdi = frameAt m0 1344 := ht.2.2.1.trans hw
  have hfrm : ∀ j < Absorb.fsz + 8, scratchRet m Ss (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j) :=
    fun j hj ↦ by rw [hrsp]; exact scratchRet_frame hSs hj
  -- `memcpy`'s GOT slot holds its address in both memories
  have hgot : ∀ i < 8, st.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      dc.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) := by
    obtain ⟨_, _, _, hrt2, -⟩ := hb.runtime
    obtain ⟨-, -, hgs2⟩ := hrt2
    have h1 := (hgs.1 "memcpy" (by decide)).1
    have h2 := (hgs2.1 "memcpy" (by decide)).1
    exact fun i hi ↦ (ProverAsm.Runtime.WordAt.byte h1 hi).trans (ProverAsm.Runtime.WordAt.byte h2 hi).symm
  have hhdr : Mapped st.data.dmem (reg m1 .rdi) 328 := by
    rw [hp1]
    exact fun i hi ↦ (readHeap_composes (msg := msg) h hS hps hfa).mapped _ _ hInv (readJ_header i hi)
  -- `initialize` returns in the memory now
  have hback : Eventually (step1Acc (InRange (rspOf m1 - BitVec.ofNat 64 Absorb.fsz) 8) (fun _ ↦ False) Host.exe)
      (fun s' ↦ s'.data.dmem = st.data.dmem ∧
        AtO ka b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1 s') st :=
    back_here hpi hb (M' := st.data.dmem) (fun j hj ↦ hag _ (hfrm j hj)) hgot hhdr
  -- `absorb`'s precondition in the memory now, for the configuration it represents
  have hT : Sink.Tail { m with dmem := st.data.dmem } { m1 with dmem := st.data.dmem } :=
    ⟨rfl, ht.2.1, hp1.trans hword.symm, ht.2.2.2⟩
  have hf : flagsOf (frameAt m0 1344) st.data.dmem =
      some (flagsPtr (frameAt m0 1344) st.data.dmem, flagsLen (frameAt m0 1344) st.data.dmem) := flagsOf_done hs.once
  have hA1 : AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st.data.dmem)
      (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
      { m1 with dmem := st.data.dmem } := hA _ hT
  have hA2 := hA1
  rw [hf] at hA2
  obtain ⟨hxl, hxc, hxn⟩ := repP_shape hR
  have hL : Absorb.LiftL Ss { m1 with dmem := st.data.dmem }
      (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe) := fun s P h' ↦
    Eventually.accMono (fun q hq ↦ .inr (.inl hq)) (fun _ h ↦ h) (liftL_call (S := Ss) hT s P h')
  have hwh := whole_of_sinkAt0 h hS hps hcx hs.entry hR
  -- to the `xchgb`, writing only the stack
  have hrun : Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
      (fun s' ↦ ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) st.data.dmem)
        (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) ka
        { m with dmem := st.data.dmem } s') st := by
    refine hback.thenR (fun _ _ h' ↦ .step _ _ (Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun _ h ↦ h.elim) h') fun _ h ↦ .done _ h)
      fun s' ⟨hd, hO⟩ ↦ ?_
    · have hq' := hfrm _ (Nat.lt_of_lt_of_le hq (Nat.le_add_left 8 Absorb.fsz))
      rw [← eq_add_of_inRange hq] at hq'
      exact .inl (.inl hq')
    · have hA3 : AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups
          (some (flagsPtr (frameAt m0 1344) st.data.dmem, flagsLen (frameAt m0 1344) st.data.dmem))
          (flagsDone (frameAt m0 1344) st.data.dmem) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
          { m1 with dmem := s'.data.dmem } := by rw [hd]; exact hA2
      have hF := hO.to_cO hSs ⟨hxl.trans hbl.symm, hxc.trans hbc.symm, hxn.trans hbn.symm⟩ hA3
      rw [hd] at hF
      obtain ⟨g, hF⟩ := hF
      exact (Absorb.claim_tailR hL hpa hA2 hSs (.inl hF)).monoR fun _ h' ↦
        ⟨_, hT, by rw [hf]; exact h'.resolve_left fun h' ↦ h'.2 (hf ▸ hwh)⟩
  have hret : retOf { m with dmem := st.data.dmem } = retOf m := by
    rw [retOf_eq_word, retOf_eq_word]; exact congrArg Int64.ofBitVec hs.ret
  refine ⟨d0, x, hR, hst, hret, hA, (eventually_accFrame hrun).monoR fun s' ⟨hs', hk⟩ ↦ ?_⟩
  -- memory represents the model's state, in which the block is at its first step
  obtain ⟨⟨-, d1, y, hRy, -⟩, -⟩ := id hs.entry.rep
  obtain ⟨hxs, d2, z, hRz, hz, -⟩ := id hs.entry.pre
  have hy := (atStart_detP (d := s.1) (ls' := s.2) (layout_of_pin h hS hps) hRz hRy (lt_of_atStartP hRz hz)).mp hz
  have hr := claimAt_repP (m := { m with dmem := st.data.dmem }) h hS hps hcx hpa hword hxs hsJ hR hs.entry.rep hk hs'
  exact ⟨hs', hr, hr.2.2.2.2 d1 _ y hRy hy⟩

end

end

#guard_axioms scratchRet_frame
#guard_axioms sinkCut_claim

end ProverAsm.Commit.X64.Keep
