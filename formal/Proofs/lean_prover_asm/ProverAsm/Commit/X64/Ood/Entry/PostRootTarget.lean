import ProverAsm.Commit.X64.Ood.Entry.Producer
import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Heavy

/-!
# C5.06: from the commitment's end to the evaluation at the sampled point

`PostRootToMle`: in `cpu::prove_execution`, from directive 3673 the root is added to the transcript (3676), `sample_vec` draws the point (3680), and
`mle_eval_par` is called (3689). The text says what holds at 3677 and at the entry of `mle_eval_par`.
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym (addr_add toNat_add_ofNat inRange_iff)
open ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Commit.X64.Keep (CommitEnd)
open ProverAsm.Contract.Prove (CommitSizes)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Statement.TranscriptTier (rootObserved)

/-- **C5.06, from the commitment's end to the call of `mle_eval_par`.** `m0` is the state at the commitment's start (3267), `m1` the state at its end
(3673). The run reaches 3677 or stops in `add_root`; if the proof has less than `2^61` bytes, that stop is a failed allocation (`AllocStopIf`). At 3677 the root is in the
transcript (`AtOodHeld`), and from there the run reaches the entry of `mle_eval_par`, or an allocation failed (`AllocStop`).

At that entry the arguments are the committed message at its address and the point that the transcript gives after the root. The message's length is not
zero, at most `2 ^ log_n`, and a whole number of rows, so the callee's assertions hold for it. The point is in a block that is new since 3677, and the callee's precondition
`MleEvalParPre` holds. No contract of `mle_eval_par` is a premise. -/
def PostRootToMle [Host] : Prop :=
  ∀ (rt : Runtime) (S Sx Sr : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
      (msg : List K) (sponge : Sponge) (proof : List UInt8) (pv : ProverAsm.Statement.TranscriptTier.VecHdr)
      (p : BitVec 64) (m0 m1 : MachineData) (k km : Nat),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km →
    ProverAsm.Commit.X64.AddRootSpecH rt Sx →
    ProverAsm.Statement.TranscriptTier.addRootStack Sx + 8 ≤ S →
    ProverAsm.Transcript.X64Tier.SampleVec.CallSpec rt Sr → Sr + 8 ≤ S →
    CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m0 → CommitSizes msg m0 →
    OodEntry S σ T pool wp cell sc msg sponge proof pv p m0 →
    CommitEnd rt S σ T pool wp cell sc msg m0 m1 → m1.df = false →
    Eventually (step1 Host.exe) (fun pre => AllocStopIf (proof.length < 2 ^ 61) pre ∨ pre.pc = Host.addrOf (k + 3677) ∧
      ProverAsm.Commit.X64.Ood.Entry.AtOodHeld rt S σ T pool wp cell sc msg sponge proof pv m0 pre.data ∧
      Eventually (step1 Host.exe) (fun st => AllocStop st ∨
        let point := (sampledN (rootObserved sponge (commitRoot m0 msg)) (proveCommitLoc.logN m0)).1
        st.pc = Kraken.label! mleEvalParLabel ∧ retOf st.data = Host.addrOf (k + 3690) ∧
        rspOf st.data = rspOf pre.data - 8#64 ∧
        reg st.data .rdi = frameAt m0 1344 ∧ reg st.data .rsi = proveCommitLoc.msg m0 ∧
        0 < msg.length ∧ msg.length ≤ 2 ^ point.length ∧ msg.length % 2 ^ min point.length 10 = 0 ∧
        ∃ σpre σ' lines cap,
          RtAt rt σpre pre.data.dmem ∧
          VecAt st.data.dmem (frameAt m0 320) (reg st.data .rcx) point.length ∧
          UsizeAt st.data.dmem (frameAt m0 320) cap ∧
          Fresh S σpre σ' pre.data st.data (reg st.data .rcx) (24 * cap) ∧
          MleEvalParPre rt Sr σ' T pool wp cell { sc with lines := lines } msg point st.data) pre)
      ⟨m1, Host.addrOf (k + 3673)⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {stack : List K} {sponge : Sponge}
  {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {m : MachineData} {k : Nat}

/-- **From `ood_sample`'s start to the entry of `mle_eval_par`**: the arguments, the point's `Vec` in the frame and its block, new since the start, and
the callee's precondition; or a failed allocation. -/
theorem sample_to_mle (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hsv : ProverAsm.Transcript.X64Tier.SampleVec.CallSpec rt Sr)
    (hSr : Sr + 8 ≤ S) (h : OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m) :
    Eventually (step1 Host.exe) (fun st => AllocStop st ∨
      let point := (sampledN sponge (proveOodLoc.logN m)).1
      st.pc = Kraken.label! mleEvalParLabel ∧ retOf st.data = Host.addrOf (k + 3690) ∧ rspOf st.data = rspOf m - 8#64 ∧
      reg st.data .rdi = frameAt m 1344 ∧ reg st.data .rsi = proveOodLoc.stack m ∧
      ∃ σ' cap, VecAt st.data.dmem (frameAt m 320) (reg st.data .rcx) point.length ∧ UsizeAt st.data.dmem (frameAt m 320) cap ∧
        Fresh S σ σ' m st.data (reg st.data .rcx) (24 * cap) ∧ MleEvalParPre rt Sr σ' T pool wp cell sc stack point st.data)
      ⟨m, Host.addrOf (k + 3677)⟩ := by
  have hS : 8 ≤ S := by omega
  have hA0 := start_at (k := k) (P := P0 m) (H := fun _ _ => False) h hS
    (fun _ hp => outO_not (S := S) (σ0 := σ) (pool := pool) (wp := wp) (T := T) (sc := sc) (buf := buf) (cap0 := cap0) hp) rfl
  refine c0_step hp hA0 fun st1 hm hpc hret =>
    (sv_call .rfl h hSr (hsv.toIn _) hA0 hm hpc hret).bind fun s hs => ?_
  rcases hs with hA | hs
  swap
  · exact .done _ (.inl hs)
  refine cS_step hp hA fun st hm hpc hret => .done _ (.inr ?_)
  obtain ⟨σ', _, cap, ptr, hrsp, hrdi, hrsi, hrcx, hlim, -, -, -, hrt, -, -, -, -, hvec, hcap, hptr, hle, hlive, hnew, hheap, hpre⟩ :=
    me_entry h hS hSr hA hm
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL1, -⟩ := id h
  have hstk := hRt.1
  have hzl : (zOf sponge m).1.length = proveOodLoc.logN m := sampledN_length _ _
  have hmem : (BitVec.ofNat 64 ptr, 24 * cap) ∈ σ'.live := by rw [hlive]; exact List.mem_cons_self
  have hblk := hrt.2.1.2.2 _ hmem
  -- the walk leaves the `Vec`'s three words in the frame
  have hkeep : ∀ i < 24, st.data.dmem.get? (frameAt m 320 + BitVec.ofNat 64 i) = s.data.dmem.get? (frameAt m 320 + BitVec.ofNat 64 i) :=
    fun i hi => (hm.sameOutside_within hA.wf wS_ok.2.2) _ fun hw => by
      have h8 := hF.1
      have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
      have e1 : (frameAt m 320 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + (320 + i) := by
        rw [show frameAt m 320 + BitVec.ofNat 64 i = frameAt m (320 + i) from addr_add _ _ _]
        exact toNat_add_ofNat _ _ (by omega)
      have e2 : (frameAt m 480).toNat = (rspOf m).toNat + 480 := toNat_add_ofNat _ _ (by omega)
      have e3 := Fragment.fragBase_toNat h8
      rcases hlim _ hw with hx | hx
      · rw [inRange_iff (by rw [e3]; omega), e1, e3] at hx
        omega
      · rw [inRange_iff (by rw [e2]; omega), e1, e2] at hx
        omega
  have hword : ∀ o v, o + 8 ≤ 24 → UsizeAt s.data.dmem (off (frameAt m 320) o) v → UsizeAt st.data.dmem (off (frameAt m 320) o) v :=
    fun o v ho hv => ProverAsm.Bus.X64.usizeAt_of_wordAt ((ProverAsm.Bus.X64.wordAt_of_usizeAt hv).of_agree fun i hi => by
      rw [show off (frameAt m 320) o + BitVec.ofNat 64 i = frameAt m 320 + BitVec.ofNat 64 (o + i) from addr_add _ _ _]
      exact hkeep _ (by omega)) hv.1
  obtain ⟨cap', ptr', hc, hq, hl, hle', h63, hq0, hq8, -, -⟩ := vecEAt_bytes hvec
  obtain rfl : cap' = cap := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2.symm.trans hcap.2
  obtain rfl : ptr' = ptr := (ProverAsm.Bus.X64.wordAt_of_usizeAt hq).2.symm.trans hptr.2
  have hpt : (BitVec.ofNat 64 ptr').toNat = ptr' := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq.1]
  have hc' : UsizeAt st.data.dmem (frameAt m 320) cap' := by
    have := hword 0 cap' (by decide) (by unfold off; rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    unfold off at this
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨hpc, hret, hrsp, hrdi, hrsi, σ', cap', ?_, hc', ?_, hpre⟩
  · rw [hrcx]
    refine ⟨cap', hc', by rw [hpt]; exact hword 8 _ (by decide) hq, hword 16 _ (by decide) hl, hle', h63, fun h0 => hq0 ?_, by rw [hpt]; exact hq8⟩
    rw [← hpt, h0]
    rfl
  · rw [hrcx]
    refine ⟨⟨hblk.1, hblk.2.1, fun i hi => ⟨(hnew i hi).imp_right .inl, hrt.2.1.1 _ hmem i hi, fun hs => ?_⟩⟩, hmem, fun h0 => ?_⟩
    · have hnwS : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
        unfold NoWrap; rw [Fragment.sub_toNat hstk.1]; have := hstk.1; have := hstk.2.1; omega
      refine hheap _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi) ?_ (hRt.2.2.2.1 _ hs)
      obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange hnwS hs
      rw [he]
      exact hstk.2.2 j hj
    · have h1 : 0 < 24 * cap' := by omega
      exact hheap _ (ProverAsm.Transcript.X64Tier.inRange_add _ h1) ((hRt.2.2.1.2.2 _ h0).1 0 h1) (hRt.2.2.1.1 _ h0 0 h1)

end

theorem PostRootToMle_holds [Host] : PostRootToMle := by
  intro rt S Sx Sr σ T pool wp cell sc msg sponge proof pv p m0 m1 k _ hp _ hAR hSx hsv hSr h hsz e hq hdf
  refine (ood_entry_msgIn hp .rfl (hAR.toIn _ _) hSx h e hq hdf).mono fun pre hs => ?_
  rcases hs with ⟨hpc, ⟨hat, hmsg, -⟩, -⟩ | hs
  swap
  · exact .inl hs
  refine .inr ⟨hpc, hat, ?_⟩
  obtain ⟨σ', lines, buf, cap, hpre, ha, -, hw, -⟩ := hat
  obtain ⟨d, pc⟩ := pre
  obtain rfl : pc = _ := hpc
  have hfa : ∀ o, frameAt d o = frameAt m0 o := fun o => by unfold frameAt; rw [ha.rsp]
  have hlog : proveOodLoc.logN d = proveCommitLoc.logN m0 := hw.1
  obtain ⟨h1, -, h2⟩ := parFits_of h hsz.logGe
  refine (sample_to_mle hp hsv hSr hpre).mono fun st hs => hs.imp_right ?_
  dsimp only
  rw [hlog, hfa, hfa, show proveOodLoc.stack d = proveCommitLoc.msg m0 from hmsg, sampledN_length]
  rintro ⟨a1, a2, a3, a4, a5, σe, capz, a6, a7, a8, a9⟩
  exact ⟨a1, a2, a3, a4, a5, msg_pos h, h1, h2, σ', σe, lines, capz, ⟨hpre.2.2.2.1.2.1, hpre.2.2.2.1.2.2.1, hpre.2.2.2.1.2.2.2.2.1⟩, a6, a7, a8, a9⟩

#guard_axioms sample_to_mle
#guard_axioms PostRootToMle_holds

end Deployment.C5.Target
