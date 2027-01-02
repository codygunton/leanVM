import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Returned
import ProverAsm.Heavy

/-!
# The commitment has returned (x86-64)

`AtPacket.returned`: all that `CommitReturned` says at 3748, from the run up to there and the plan of the commitment (`DataBacking`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Transcript (observed seeded)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Contract.Bus.Callees
open ProverAsm.Contract.Transcript (announced announcedBytes sizesOf)
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped OffLines dataBlocks)
open ProverAsm.Commit.X64.Ood (proofBlockOf claimBlockOf zOf valOf)
open ProverAsm.Commit.X64.Ood.Entry (openBlocks WordsKept commitRoot)
open ProverAsm.Statement.Whir (DataBufs)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open Deployment.C5.Target

variable [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {S : Nat} {σ σ1 σ' σe σ3 : RtState} {T T' : Nat} {pool wp pool' wp' cell tb q : BitVec 64} {off' : Nat} {sc sc' : Scratches} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {mx d m1 m2 m3 : MachineData} {a : BuildArgs}
  {Y : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64} {lines : Nat → BitVec 64 × Nat} {st : MachineState} {t : LeanVM.Semantics.Execution x.prog} {iv : Digest256}

local notation "piX" => publicInputDigest x.input
local notation "wit" => witnessBlocks m2.dmem (frameAt m2 1824)
local notation "lay" => layoutBlocks a.layout m2.dmem (frameAt m2 1896)

/-- **The commitment at 2192 has the plan of its sizes** (`DataBacking`), for the number of threads and for a message of the stack's length, with the sizes that the frame has at 3748. -/
def PlanAtEnd (mx : MachineData) (d : DataMem) : Prop :=
  ∀ (T : Nat) (msg : List K), TopologyAt T d → msg.length = wordOf d (xf mx 1840) 8 → Deployment.C4.Target.DataBacking d (xf mx 2192) T (wordOf d (xf mx 2416) 8) (wordOf d (xf mx 2424) 8) msg

omit [Host] in
/-- **Named blocks**: of blocks that are each named once and share no byte, those at the addresses of the stack and of the point are these two. -/
theorem taken_ok {own C Ly D P : List (BitVec 64 × Nat)} {s z : BitVec 64 × Nat} (ho : own.Perm (s :: (C ++ (Ly ++ (D ++ (z :: P)))))) (hn : own.Nodup) (hi : ∀ b ∈ own, ∀ c ∈ own, b.1 = c.1 → b = c) :
    (∀ c ∈ C ++ Ly, c ∈ own) ∧ (C ++ Ly).Nodup ∧ (P ++ D ++ own.filter fun c ↦ c.1 = s.1 ∨ c.1 = z.1).Nodup ∧ ∀ c ∈ P ++ D ++ own.filter fun c ↦ c.1 = s.1 ∨ c.1 = z.1, c ∉ C ++ Ly := by
  have hm : ∀ b, b ∈ own ↔ b = s ∨ b ∈ C ∨ b ∈ Ly ∨ b ∈ D ∨ b = z ∨ b ∈ P := fun b ↦ by rw [ho.mem_iff]; simp only [List.mem_cons, List.mem_append]
  have hn' := ho.nodup_iff.1 hn
  simp only [List.nodup_cons, List.nodup_append', List.mem_append, List.mem_cons, not_or, List.disjoint_append_right, List.disjoint_cons_right] at hn'
  obtain ⟨⟨s1, s2, s3, s4, s5⟩, nC, ⟨nL, ⟨nD, ⟨z1, nP⟩, z2, dDP⟩, dLD, z3, dLP⟩, dCL, dCD, z4, dCP⟩ := hn'
  have hf : ∀ c ∈ own.filter fun c ↦ c.1 = s.1 ∨ c.1 = z.1, c = s ∨ c = z := fun c hc ↦ by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
    exact (of_decide_eq_true h2).imp (hi c h1 s ((hm s).2 (.inl rfl))) (hi c h1 z ((hm z).2 (by simp)))
  refine ⟨fun c hc ↦ (hm c).2 ((List.mem_append.1 hc).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))), List.nodup_append'.2 ⟨nC, nL, dCL⟩, List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨nP, nD, dDP.symm⟩, hn.filter _, fun c h1 h2 ↦ ?_⟩, fun c h1 h2 ↦ ?_⟩
  · rcases hf c h2 with rfl | rfl <;> rcases List.mem_append.1 h1 with h | h
    · exact s5 h
    · exact s3 h
    · exact z1 h
    · exact z2 h
  · rcases List.mem_append.1 h1 with h | h
    · rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h2 with h' | h'
      · exact dCP h' h
      · exact dLP h' h
      · exact dCD h' h
      · exact dLD h' h
    · rcases hf c h with rfl | rfl <;> rcases List.mem_append.1 h2 with h' | h'
      · exact s1 h'
      · exact s2 h'
      · exact z4 h'
      · exact z3 h'

/-- **`CommitReturned` at 3748.** -/
theorem AtPacket.returned {cd : Nat} (Z : AtPacket cold rt S σ T pool wp cell tb off' sc x program bl ebl kbl e ks x.rho mx d σ1 m1 σ' T' pool' wp' sc' a Y Q iv piX m2 σe lines st.data) (hpc : st.pc = Host.addrOf (cd + commitEnd))
    (hex : x.execution = .ok t) (R : ReplayFacts x.prog x.input t) (hv : x.prog.logSize < 30) (hiv : iv = fiatShamirIv (bytecodeWords x.prog)) (hs : program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray)
    (F : WarmStartAt cold rt (S + 8) σ1 tb off' x.prog t.memory R.steps a T pool wp sc m1)
    (hstop : StopAt rt (S + 8) σ3 T' pool' wp' cell sc' Y.q.toList (announced (seeded iv piX) (sizesOf m2)) (announcedBytes (sizesOf m2)) m3 σe lines (Given σ' T' sc' (traceBlocks m2.dmem (frameAt m2 536)) m2) st.data)
    (h3 : rspOf m3 = rspOf m2 ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg m2 ∧ proveCommitLoc.logN m3 = proveCommitLoc.logN m2 ∧ proveCommitLoc.rate m3 = proveCommitLoc.rate m2)
    (hw : WordsKept m2 st.data) (hin : ∀ w ∈ inputSlots piX, ProverAsm.Runtime.WordAt st.data.dmem (frameAt m2 w.1) 8 w.2.toNat) (hsz : CommitSizes Y.q.toList m2)
    (hg : GotApart (reg mx .rsi) 216) (hso : ∀ q, InRange (reg mx .rsi) 216 q → ¬ StatByte tb q ∧ ¬ InRange (addrOf dlogTableLabel) 664 q) (hsl : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg mx .rsi) 216 q) (hnew : ∀ b ∈ bl, b ∉ ebl ++ kbl)
    (hbk : PlanAtEnd mx st.data.dmem) :
    ∃ W z ps σ' T' pool' wp' sc' own t q stack bufs zb columns layout L program bytes,
      CommitReturned cd x rt (S + hF.P + 8) σ cold T pool wp tb cell off' sc ebl kbl mx W z ps σ' T' pool' wp' sc' own t q stack bufs zb columns layout L program bytes st := by
  have hpre := Z.entry.pre.1.1
  obtain ⟨hrt, hcr, hprog, -, -, hlive, -, -, hrho, hr1, hr4, hobj⟩ := id hpre
  -- the specification's witness
  obtain ⟨W, hW⟩ := witness_of_start R F hv
  obtain ⟨chunk, hc, hb⟩ := Z.built.build
  have hlen : Y.q.size = a.layout.shape.nLanes * 2 ^ (a.layout.shape.mu - 6) := by
    have := hsz.words
    rwa [Z.built.lanes, Z.built.mu, Array.length_toList] at this
  have hlanes : a.layout.shape.nLanes ≤ 64 := by have := hsz.lanesLe; rwa [Z.built.lanes] at this
  obtain ⟨hcut, hmu, hlm, hrows⟩ := stack_of_start R F hW hc hb hlen hlanes
  obtain ⟨hshape, hL, hsides, hkk⟩ := layout_model R F hW hrows
  have hcode := (ProverAsm.Model.Bus.Balance.witness_layout hW).1
  obtain ⟨wrsi, w920, wres, wrate⟩ := Z.early hw
  -- the sizes of the commitment
  have hfr : ∀ o, frameAt m3 o = xf mx o := fun o ↦ by rw [← Z.frame]; unfold frameAt; rw [h3.1]
  have hmu16 : 16 ≤ W.layout.stackLog := by have := hsz.logGe; rwa [Z.built.mu, hmu] at this
  have hmu30 : W.layout.stackLog ≤ 30 := by have := hsz.logLe; rwa [Z.built.mu, hmu] at this
  have hlog : proveCommitLoc.logN m3 = W.layout.stackLog := h3.2.2.1.trans (Z.built.mu.trans hmu)
  have hrate : proveCommitLoc.rate m3 = x.rho := h3.2.2.2.trans (wrate.trans hrho)
  obtain ⟨σ2, lines2, buf, cap, m, hmr, ⟨hm1, hm2⟩, hpost, hmore, -, b, hdata, hapart, hkeep, hoffl, hgiven⟩ := hstop
  have hmf : ∀ o, frameAt m o = xf mx o := fun o ↦ by rw [← hfr]; unfold frameAt; rw [hmr]
  have hlogm : proveOodLoc.logN m = W.layout.stackLog := hm1.trans hlog
  have hratem : frameWord m 136 = x.rho := hm2.trans hrate
  -- the transcript
  have hroot : commitRoot m3 Y.q.toList = treeRoot (W.layout.stackLog - 6 + x.rho) (committedWord W.layout.stackLog x.rho Y.q.toList) := by unfold commitRoot; rw [hlog, hrate]
  have hann : (sizesOf m2).map ProverAsm.Contract.Transcript.sizeE = W.announce x.rho := by
    rw [ProverAsm.Contract.Transcript.sizesOf_eq Z.built.sizes]
    unfold ProverAsm.Contract.Transcript.sizeScalars Witness.announce
    have h13 : (reg m1 .r13).toNat = x.rho := by
      have := Z.built.sizes.rate
      rw [← this]
      exact wrate.trans hrho
    rw [← hlm, ← hrows, h13]
  obtain ⟨ps, hopen, hholds, hproof, hground⟩ := opened_of (iv := iv) (pi := piX) (ρ := x.rho) hcut (ProverAsm.Model.OrchA.witness_stack_size hW) (by omega) hann
  obtain ⟨pv, p, hps, hpb, hppos, hplive⟩ := proof_block hmore hmr
  rw [hroot] at hps hpost hmore
  unfold valOf zOf at hps
  rw [hlogm] at hps
  rw [hfr] at hps
  have hnl : Y.q.toList.length / 2 ^ (W.layout.stackLog - 6) = a.layout.shape.nLanes := by
    rw [Array.length_toList, hlen, hmu]
    exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  have hlanes1 : 1 ≤ a.layout.shape.nLanes := by have := hsz.lanesGe; rwa [Z.built.lanes] at this
  -- the claim
  obtain ⟨ptr, pcap, zp, zcap, -, -, -, -, -, -, -, -, -, hzv, hzb, hzc, hzf, hz0, hzval⟩ := hpost
  unfold ProverAsm.Commit.X64.Ood.Entry.openBlocks at *
  have hzcw := (ProverAsm.Bus.X64.wordAt_of_usizeAt hzc).2
  have hclaim : proveOodLoc.claim m = xf mx 2360 := hmf 2360
  rw [hclaim] at hzv hzc hz0 hzval hzcw
  rw [hlogm] at hzv hzb hzval
  have hzl := hzv
  obtain ⟨zcap', hz1, hz2, hz3, hzle, hzlt, hzn, hz8⟩ := hzv
  have hzcap : zcap' = zcap := (ProverAsm.Bus.X64.wordAt_of_usizeAt hz1).2.symm.trans hzcw
  have hcb : claimBlockOf m3 st.data.dmem = (zp, 24 * zcap) := by
    unfold claimBlockOf
    rw [hfr, hzcw, (ProverAsm.Bus.X64.wordAt_of_usizeAt hz2).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hlog, hrate, hfr] at hdata
  have hdpos := dataBlocks_pos hdata (by omega) (by rw [hnl]; exact hlanes1)
  -- the blocks
  generalize hsp : sampledN (rootObserved (announced (seeded iv piX) (sizesOf m2)) (treeRoot (W.layout.stackLog - 6 + x.rho) (committedWord W.layout.stackLog x.rho Y.q.toList))) W.layout.stackLog = sp at *
  have hspl : sp.1.length = W.layout.stackLog := by rw [← hsp]; exact ProverAsm.Commit.X64.Ood.sampledN_length _ _
  have hnpos : ∀ r ∈ dataBlocks b st.data.dmem (frameAt m3 2192) ++ [claimBlockOf m3 st.data.dmem] ++ [proofBlockOf m3 st.data.dmem], 0 < r.2 := fun r hr ↦ by
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (hr | rfl) | rfl
    · rw [hfr] at hr
      exact hdpos r hr
    · rw [hcb]
      dsimp only
      omega
    · exact hppos
  obtain ⟨hnh, hnn⟩ := Z.new_held hnpos hapart hkeep hplive hoffl hgiven
  obtain ⟨own, hown⟩ : ∃ own, own = wit ++ lay ++ (dataBlocks b st.data.dmem (frameAt m3 2192) ++ [claimBlockOf m3 st.data.dmem] ++ [proofBlockOf m3 st.data.dmem]) := ⟨_, rfl⟩
  have ho : ∀ c ∈ own, HeldMine σ (sc.blocks T) (buildFreed a m1) mx σe T' pool' wp' (withLines sc' lines) st.data c := fun c hc ↦ by
    rw [hown] at hc
    exact (List.mem_append.1 hc).elim (Z.old_held (kept_wit hw) c) (hnh c)
  have hnd : own.Nodup := by
    rw [hown]
    refine List.nodup_append'.2 ⟨Z.old_nodup F, hnn, fun c h1 h2 ↦ ?_⟩
    have h0 := inRange_self (a := c.1) (hnpos c h2)
    exact Z.old_given h1 h0 (hgiven c h2 (hnpos c h2) _ h0)
  have hinj : ∀ c ∈ own, ∀ c' ∈ own, c.1 = c'.1 → c = c' := fun c hc c' hc' he ↦
    live_eq Z.liveE (ho c hc).1 (ho c' hc').1 (Z.first (ho c hc).1) (he ▸ Z.first (ho c' hc').1)
  have hperm : own.Perm (vecBlock st.data.dmem (xf mx 1824) 8 :: (colBlocks st.data.dmem (xf mx 1848) (xf mx 1872) 36 27 ++ (lay ++ (dataBlocks b st.data.dmem (xf mx 2192) ++ (claimBlockOf m3 st.data.dmem :: [proofBlockOf m3 st.data.dmem]))))) := by
    rw [hown, hfr]
    have := (Z.wit_perm hw).append_right (lay ++ (dataBlocks b st.data.dmem (xf mx 2192) ++ (claimBlockOf m3 st.data.dmem :: [proofBlockOf m3 st.data.dmem])))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
  have hmem : ∀ c, c ∈ vecBlock st.data.dmem (xf mx 1824) 8 :: (colBlocks st.data.dmem (xf mx 1848) (xf mx 1872) 36 27 ++ (lay ++ (dataBlocks b st.data.dmem (xf mx 2192) ++ (claimBlockOf m3 st.data.dmem :: [proofBlockOf m3 st.data.dmem])))) → c ∈ own := fun c hc ↦ hperm.mem_iff.2 hc
  have eo : ∀ o k, ProverAsm.Statement.Commit.off (xf mx o) k = xf mx (o + k) := fun o k ↦ by unfold ProverAsm.Statement.Commit.off xf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ea : ∀ o k, ProverAsm.Statement.at' (xf mx o) k = xf mx (o + k) := eo
  have hplan : Deployment.C4.Target.DataBacking st.data.dmem (xf mx 2192) T' W.layout.stackLog x.rho Y.q.toList := by
    have hl := hmore.logN.2
    have hr := hmore.rate.2
    rw [hmf] at hl hr
    have h := hbk T' Y.q.toList Z.carried.ready.1.1 (by
      have h := hw.2 1840 (by decide)
      rw [Z.frame] at h
      rw [ProverAsm.Model.End.Repr.wordOf_agree h, ← Z.frame]
      exact hsz.len.symm)
    rwa [hl, hr, hratem, hm1, hlog] at h
  -- the witness in memory
  obtain ⟨-, -, -, ⟨⟨v0, -, -, -, -, n1, n2, n3⟩, -⟩, hf', -, -⟩ := Z.carriedW hw
  rw [hf'] at v0 n1 n2 n3
  rw [ea] at n1 n2 n3
  obtain ⟨k1, k2⟩ := vecK_of v0
  obtain ⟨cA, cV⟩ := Z.virtuals hw (W := W) (words_of_build F.rows F.layout R.replay hW hc hb) fun c c1 c2 ↦ by
    have h5 := ((BusTables.honest_cols hW) 5 (by omega)).2 (c - 73) (Nat.lt_of_lt_of_eq (by omega : c - 73 < 137) (by decide +kernel : (LeanVM.Protocol.Verifier.tables.getD 5 default).width = 137).symm)
    rw [(by decide +kernel : LeanVM.Protocol.Verifier.globalColumnBases.getD 5 0 = 73), Nat.add_sub_cancel' (by omega)] at h5
    exact h5 ▸ Nat.two_pow_pos _
  -- the program
  obtain ⟨bp, bcap, p1, p2, p3, p4, p5, p6, p7⟩ := bytecode_at hprog hs (by rw [ProverAsm.Model.End.bytecodeWords_length]; exact Nat.two_pow_pos _) fun c hc ↦ (hrt.2.2.1.2.2 c (hlive c (List.mem_append_left _ (List.mem_append_left _ hc)))).2.1
  have hstr : ∀ q, InRange (reg mx .rsi) 216 q → StillByte σ (sc.blocks T) (buildFreed a m1) (startPool cold T pool wp sc) tb (S + hF.P + 8) mx q := fun q hq ↦ Z.struct_still hg hso hsl hq
  have hcod : ∀ q, InRange bp (8 * (bytecodeWords x.prog).length) q → StillByte σ (sc.blocks T) (buildFreed a m1) (startPool cold T pool wp sc) tb (S + hF.P + 8) mx q := fun q hq ↦ Z.block_still p6 (hnew _ p6) (inRange_le hq (Nat.mul_le_mul_left 8 p7))
  have hword : ∀ {o v}, o + 8 ≤ 216 → ProverAsm.Runtime.WordAt mx.dmem (ProverAsm.Statement.Commit.off (reg mx .rsi) o) 8 v → ProverAsm.Runtime.WordAt st.data.dmem (ProverAsm.Statement.Commit.off (reg mx .rsi) o) 8 v := fun {o v} h8 h ↦ h.of_agree fun i hi ↦ by
    have e : ProverAsm.Statement.Commit.off (reg mx .rsi) o + BitVec.ofNat 64 i = reg mx .rsi + BitVec.ofNat 64 (o + i) := by unfold ProverAsm.Statement.Commit.off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact (Z.still ho (hstr _ (ProverAsm.Runtime.inRange_add (by omega)))).1
  have hpst : ProverAsm.Statement.Bus.X64.PsPre σe (xf mx 960) ⟨observed sp.2 (mleK (Array.ofFn (n := 2 ^ W.layout.stackLog) fun i ↦ Y.q.toList.getD i.val 0) sp.1),
      (announcedBytes (sizesOf m2) ++ KeccakHash.digestBytes (treeRoot (W.layout.stackLog - 6 + x.rho) (committedWord W.layout.stackLog x.rho Y.q.toList))) ++ (mleK (Array.ofFn (n := 2 ^ W.layout.stackLog) fun i ↦ Y.q.toList.getD i.val 0) sp.1).toBytes, [], ⟨pv, ⟨0, p⟩, []⟩⟩ st.data.dmem := ⟨hps, hground, Z.rc⟩
  refine ⟨W, (sp.1, mleK (Array.ofFn (n := 2 ^ W.layout.stackLog) fun i ↦ Y.q.toList.getD i.val 0) sp.1), ps, σe, T', pool', wp', withLines sc' lines, own,
    ⟨observed sp.2 (mleK (Array.ofFn (n := 2 ^ W.layout.stackLog) fun i ↦ Y.q.toList.getD i.val 0) sp.1),
      (announcedBytes (sizesOf m2) ++ KeccakHash.digestBytes (treeRoot (W.layout.stackLog - 6 + x.rho) (committedWord W.layout.stackLog x.rho Y.q.toList))) ++ (mleK (Array.ofFn (n := 2 ^ W.layout.stackLog) fun i ↦ Y.q.toList.getD i.val 0) sp.1).toBytes, [], ⟨pv, ⟨0, p⟩, []⟩⟩,
    (vecBlock st.data.dmem (xf mx 1824) 8).1, Y.q.toList, b, (claimBlockOf m3 st.data.dmem).1, colBlocks st.data.dmem (xf mx 1848) (xf mx 1872) 36 27, lay, a.layout, reg mx .rsi, bp, ?_⟩
  exact {
    pc := hpc
    start := ⟨⟨t, hex, hW⟩, by rw [← hiv]; exact hopen⟩
    kept := Z.kept hmore.df ho hnd
    transcript := ⟨hholds, hproof.symm, rfl, hpst, fun c hc ↦ hmem c (by
      replace hc : c ∈ (⟨pv, ⟨0, p⟩, []⟩ : PsHeap).blocks := hc
      rw [hpb] at hc
      rw [List.mem_singleton.1 hc]
      simp only [List.mem_cons, List.mem_append, true_or, or_true])⟩
    commitment := by
      refine ⟨hcut, k1, .inr ⟨_, hmem _ List.mem_cons_self, rfl, k2⟩, ⟨fun i hi ↦ ?_, hdata, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, .inr ⟨claimBlockOf m3 st.data.dmem, hmem _ (by simp), rfl, ?_⟩, fun c hc ↦ hmem c (by simp [hc]), hplan, ?_⟩
      · rw [← hfr]
        exact (hkeep.slots _ (ProverAsm.Runtime.inRange_add hi)).2.1.1
      · rw [eo, hcb]
        exact hzl
      · rw [hcb]
        refine ⟨?_, hzb⟩
        have := hzf.1.2.1
        unfold NoWrap at this ⊢
        dsimp only
        omega
      · rw [eo] at hz0 ⊢
        rw [eo]
        exact hz0
      · rw [eo] at hzval ⊢
        rw [eo]
        exact hzval
      · rw [eo]
        have := hmore.logN
        rw [hmf] at this
        exact ProverAsm.Bus.X64.usizeAt_of_wordAt (hm1.trans hlog ▸ this) (by omega)
      · rw [eo]
        have := hmore.rate
        rw [hmf] at this
        exact ProverAsm.Bus.X64.usizeAt_of_wordAt (hratem ▸ this) (by omega)
      · rw [hcb]
        dsimp only
        omega
      · rw [Array.length_toList, hlen, hshape]
    layoutAt := ⟨Z.layout_in hw, hL⟩
    sides := Z.sides hw hsides
    columnsAt := cA
    virtual := cV
    program := by
      rw [hcode]
      refine ⟨?_, wrsi, hword (by decide) p1, hword (by decide) p2, ⟨p3.1, fun i hi ↦ ((Z.still ho (hcod _ (ProverAsm.Runtime.inRange_add ?_))).1).trans (p3.2 i hi)⟩, p4, p5, fun q hq ↦ (Z.still ho (hq.elim (fun hq ↦ hstr q (inRange_le hq (by decide))) (hcod q))).2⟩
      · have := (hobj (reg mx .rsi, 216) (by simp)).2.1
        unfold NoWrap at this ⊢
        dsimp only at this
        omega
      · rwa [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes] at hi
    bound := w920
    shape := by
      obtain ⟨s1, s2⟩ := shape_model a.trace.keccak.size
      rw [hkk, s1, s2]
      exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Commit.X64.Ood.usizeAt_of_natAt n1), ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Commit.X64.Ood.usizeAt_of_natAt n2), ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Commit.X64.Ood.usizeAt_of_natAt n3)⟩
    input := fun s hs ↦ by
      obtain ⟨w, hw, e1, e2⟩ := input_words x.input s hs
      rw [← e1, ← e2, ← Z.frame]
      exact hin w hw
    result := wres
    threads := Z.few
    held := by
      unfold takenLater
      rw [show (⟨pv, ⟨0, p⟩, []⟩ : PsHeap).blocks = _ from hpb]
      exact taken_ok hperm hnd hinj }

/-- **The run from the entry to 3748 with the plan of the commitment**: `entry_to_packet`, whose end also has `PlanAtEnd`. -/
def EntryToPlan : Prop :=
  ∀ {Block : Type} (C : ProverAsm.Model.Orch.Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (tb cell : BitVec 64) (off : Nat)
    (Hm : DataMem → BitVec 64 → Prop) szs secs sp sq sv (Sw So cd : Nat), ProverAsm.Contract.Prove.PlacedCode.RunCode cd → PlacedCode.ListPlaced → PlacedCode.MorePlaced → ProveLink → LayoutSecs szs secs sp sq sv →
    ProveLibraryDf b.rt b.S Sw So tb cell off → b.rt.budget + 68736 ≤ Sw → InputModel C Rel x → ∀ σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc,
    AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc →
    ∀ (r : Nat → MachineState) (i : Nat), ProverX64V3Clmul.DispKit.Trace r → r i = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩ → ∃ j, i ≤ j ∧
      ((∃ t, x.execution = .ok t ∧ ∃ R : ReplayFacts x.prog x.input t, RunKnownAt x.prog t.memory R.steps e program ks ∧
        PacketReached cd b.rt (execStack b + 8) σ cold T pool wp tb cell off sc e program ks (fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList) (publicInputDigest x.input) x.prog t.memory R.steps ebl kbl mx (r j) ∧
        PlanAtEnd mx (r j).data.dmem) ∨
      FrontErr (warmHold σ tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ x program e ks ebl kbl x.rho mx (r j) ∨ ExecRefused execJobAllocs cd execCode.length cold r b.rt tb off (r i) (r j) ∨ ManyThreads r j)

/-- **C8.01's first part** from the run to 3748 with the plan of the commitment. -/
theorem fromCommit_of (H : EntryToPlan) : FromCommit := by
  intro Block C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd K hl hM L E B hSw X σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc A r i ht hi
  obtain ⟨j, hj, h⟩ := H C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd K hl hM L E B hSw X σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc A r i ht hi
  refine ⟨j, hj, h.imp_left fun ⟨t, hex, R, _, hp, hbk⟩ ↦ ?_⟩
  obtain ⟨hH, -, hCa, hcell, hS⟩ := entry_held L B A
  obtain ⟨hpc, σ1, d, m1, a, σ', T', pool', wp', sc', Y, Q, m2, σe, lines, σ3, m3, Z, F, -, -, hstop, h3, -, hw, hin, hsz⟩ := atPacket_of hH hcell hp
  have hx := X.valid
  have hs := A.prove.made.stacked hx
  obtain ⟨Hh, he⟩ := A.entry
  rw [hS]
  exact Z.returned hpc hex R hx.1 (by rw [hs]) hs F hstop h3 hw hin hsz hCa.got (fun q hq ↦ struct_off he hq) (struct_live B A) hCa.new hbk

#guard_axioms fromCommit_of
#guard_axioms AtPacket.returned

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
