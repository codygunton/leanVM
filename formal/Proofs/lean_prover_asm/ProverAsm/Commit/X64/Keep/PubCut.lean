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
variable [Host] {rt : Runtime} {S Ss : Nat} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **A block that fits passes the checks of `absorb`** (`Fits`, in the model's memory), for the builder of each
configuration that the memory `d` represents. -/
theorem whole_of_fits (h : P.Ok) (hcx : P.CtxOk cx lanes)
    {first : Nat} {xs : List K} {d : DataMem} {s : DataMem × (Claim → MLoc)}
    (hM : P.readPRep cx w d s)
    (hF : (P.readJobP cx a).Fits cx.sh.b first xs.length s.1) {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut d0
      P.Arena P.Free 0 (d, canonLs x.2) x) :
    Absorb.Whole x.1 first xs (flagsOf P.hdr d) := by
  obtain ⟨hxl, hxc, hxn⟩ := repP_shape hR
  obtain ⟨⟨hi, -⟩, -⟩ := id hM
  obtain ⟨f1, f2, f3, -, f5⟩ : MerkleFits P.hdr cx.sh.b first xs.length s.1 := hF
  rw [inv_rows hi] at f1
  rw [inv_leaves hi] at f3
  rw [inv_cut hi] at f5
  have hbh : cx.sh.b ≤ cx.sh.h := by
    rw [hcx.hb, hcx.hh]; exact Nat.le_trans (Nat.le_add_right _ _) h.kb
  refine ⟨cx.sh.b, by rw [hxl, hcx.hlh]; exact f1, f2, by rw [hxn, hcx.hh]; exact f3, ?_, fun f hf ↦ ?_⟩
  · rw [hxc, hcx.hc]
    by_cases hc : P.cut = 0
    · rw [hc]; exact Nat.zero_le _
    · exact f5 hc
  · by_cases ho : OnceDone P.hdr d
    · rw [flagsOf_done ho] at hf
      rw [← Option.some.inj hf, hxn]
      exact (samePRep_flags h.layout hM ho).2.trans (Nat.pow_div hbh (by decide)).symm
    · unfold flagsOf at hf
      rw [ite_eq_right ho] at hf
      cases hf

/-- **The call's block passes the checks of `absorb`**, for the builder of each configuration that the memory
represents: the job's clause `fits` says so of the model's memory. -/
theorem whole_of_sinkAt0 (h : P.Ok) (hcx : P.CtxOk cx lanes)
    {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss P cx a w c i m st s) {d0 : DataMem} {x : MerkleConf}
    (hR : RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut d0
      P.Arena P.Free 0 (st.data.dmem, canonLs x.2) x) :
    Absorb.Whole x.1 (callRow cx P w i) (callRows cx P w i)
      (flagsOf P.hdr st.data.dmem) :=
  whole_of_fits h hcx h0.rep h0.fits hR

/-- **A cold call from boundary `1` to its claim's `xchgb`**. The call is at `SinkCut` in the state `st`, its
memory representing the model's state `s`, and `σ₀` is a runtime state that the pool's machine can be in (`SinkSees`).
Each step is one instruction. It reads within `callRd` and writes only the call's stack.

At the `xchgb` the call is at `ClaimAt` for its entry taken in the memory of `st`, and for the builder of the
configuration `x` that this memory represents. Memory still represents `s` (`ClaimRep`), and the block's flag is clear.
The call's return address is the one of its entry `m`. `absorb`'s precondition holds of the memory of `st`. -/
theorem sinkCut_claim {ka ki Sc : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : P.Ok) (hRI : P.Image)
    (hcx : P.CtxOk cx lanes)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hs : SinkCut rt Ss Sc P cx a ka ki w c i m st s)
    {σ₀ : RtState}
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) :
    ∃ d0 x, RepP cx P.hdr P.np P.uptr (2 ^ P.N) P.cut d0
        P.Arena P.Free 0 (st.data.dmem, canonLs x.2) x ∧
      AtStart (x.2 (callRow cx P w i / 2 ^ cx.sh.b)) ∧
      retOf { m with dmem := st.data.dmem } = retOf m ∧
      (∀ m1, Sink.Tail { m with dmem := st.data.dmem } m1 → AbsorbPreW rt Ss lanes σ₀ x.1 P.np P.up P.ups
        (flagsOf P.hdr st.data.dmem) (flagsDone P.hdr st.data.dmem)
        (callRow cx P w i) (callRows cx P w i) m1) ∧
      Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
        (fun s' ↦
          (ClaimAt rt Ss σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr st.data.dmem)
              (flagsDone P.hdr st.data.dmem) (callRow cx P w i) (callRows cx P w i) ka
              { m with dmem := st.data.dmem } s' ∧
            ClaimRep cx P w s (callRow cx P w i / 2 ^ cx.sh.b) s' ∧
            s'.data.dmem.get? (flagsPtr P.hdr s'.data.dmem +
              BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b)) = some 0)) st := by
  -- the call's precondition in the memory now, from the runtime state `σ₀`
  obtain ⟨σ, hpre0⟩ := hs.entry.callPre h hfa
  have hpre1 := sinkCallPre_sees hpre0 (sinkSees_data (m' := { m with dmem := st.data.dmem }) rfl hsees)
  have hpre := sinkCallPre_sub (readHeap_sub) hpre1
  have hI := claimImage_of_readP hRI hpre (live_of_sees hsees)
  obtain ⟨d0, x, hR, hst, hA⟩ := apreW_of_sinkCallP h hcx hpre hI
  have hrdi : reg m .rdi = P.env := hpre.2.1
  have hword : word st.data.dmem (reg m .rdi) = P.hdr := by rw [hrdi]; exact hI.env
  obtain ⟨hrt, -, -, -, -, hInv, -, -, -, -, -, hsJ, -⟩ := id hpre
  obtain ⟨-, -, -, -, hgs, -⟩ := hrt
  -- the return of `Once::call`, in the memory `dc`
  obtain ⟨d, dc, σ₁, b, fp, done, ⟨hbl, hbc, hbn⟩, hw, ⟨m1, ht, hb⟩, hag⟩ := hs.back
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail ht).trans rfl
  have hp1 : reg m1 .rdi = P.hdr := ht.2.2.1.trans hw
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
    exact fun i hi ↦ (readHeap_composes h hfa).mapped _ _ hInv (readJ_header i hi)
  -- `initialize` returns in the memory now
  have hback : Eventually (step1Acc (InRange (rspOf m1 - BitVec.ofNat 64 Absorb.fsz) 8) (fun _ ↦ False) Host.exe)
      (fun s' ↦ s'.data.dmem = st.data.dmem ∧
        AtO ka b (callRow cx P w i) (callRows cx P w i) m1 s') st :=
    back_here hpi hb (M' := st.data.dmem) (fun j hj ↦ hag _ (hfrm j hj)) hgot hhdr
  -- `absorb`'s precondition in the memory now, for the configuration it represents
  have hT : Sink.Tail { m with dmem := st.data.dmem } { m1 with dmem := st.data.dmem } :=
    ⟨rfl, ht.2.1, hp1.trans hword.symm, ht.2.2.2⟩
  have hf : flagsOf P.hdr st.data.dmem =
      some (flagsPtr P.hdr st.data.dmem, flagsLen P.hdr st.data.dmem) := flagsOf_done hs.once
  have hA1 : AbsorbPreW rt Ss lanes σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr st.data.dmem)
      (flagsDone P.hdr st.data.dmem) (callRow cx P w i) (callRows cx P w i)
      { m1 with dmem := st.data.dmem } := hA _ hT
  have hA2 := hA1
  rw [hf] at hA2
  obtain ⟨hxl, hxc, hxn⟩ := repP_shape hR
  have hL : Absorb.LiftL Ss { m1 with dmem := st.data.dmem }
      (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe) := fun s P h' ↦
    Eventually.accMono (fun q hq ↦ .inr (.inl hq)) (fun _ h ↦ h) (liftL_call (S := Ss) hT s P h')
  have hwh := whole_of_sinkAt0 h hcx hs.entry hR
  -- to the `xchgb`, writing only the stack
  have hrun : Eventually (step1Acc (callRd Ss { m with dmem := st.data.dmem }) (scratchRet m Ss) Host.exe)
      (fun s' ↦ ClaimAt rt Ss σ₀ x.1 P.np P.up P.ups (flagsOf P.hdr st.data.dmem)
        (flagsDone P.hdr st.data.dmem) (callRow cx P w i) (callRows cx P w i) ka
        { m with dmem := st.data.dmem } s') st := by
    refine hback.thenR (fun _ _ h' ↦ .step _ _ (Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun _ h ↦ h.elim) h') fun _ h ↦ .done _ h)
      fun s' ⟨hd, hO⟩ ↦ ?_
    · have hq' := hfrm _ (Nat.lt_of_lt_of_le hq (Nat.le_add_left 8 Absorb.fsz))
      rw [← eq_add_of_inRange hq] at hq'
      exact .inl (.inl hq')
    · have hA3 : AbsorbPreW rt Ss lanes σ₀ x.1 P.np P.up P.ups
          (some (flagsPtr P.hdr st.data.dmem, flagsLen P.hdr st.data.dmem))
          (flagsDone P.hdr st.data.dmem) (callRow cx P w i) (callRows cx P w i)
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
  have hy := (atStart_detP (d := s.1) (ls' := s.2) h.layout hRz hRy (lt_of_atStartP hRz hz)).mp hz
  have hr := claimAt_repP (m := { m with dmem := st.data.dmem }) h hcx hpa hword hxs hsJ hR hs.entry.rep hk hs'
  exact ⟨hs', hr, hr.2.2.2.2 d1 _ y hRy hy⟩

end

end

#guard_axioms scratchRet_frame
#guard_axioms sinkCut_claim

end ProverAsm.Commit.X64.Keep
