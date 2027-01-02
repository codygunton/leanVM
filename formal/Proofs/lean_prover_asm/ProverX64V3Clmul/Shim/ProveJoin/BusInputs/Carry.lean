import ProverAsm.Contract.Prove.KeptCommit
import ProverAsm.Heavy

/-!
# What the run from the end of the build to the packet leaves (2656 to 3748, x86-64)

The run drops the trace, starts the transcript, commits to the stack and sends the out-of-domain value. `Carried` is all that it says of memory, of the runtime and of the pool, whoever asks:

- a byte that no stage writes (`Untouched`) keeps its value, and no later stage writes it either (`Carried.get`);
- a live block that is none of the trace's and no scratch's line stays live, and is no scratch's line (`Carried.keep`);
- what the runtime, the scratches' lines and the new blocks have at 3748 they had at 2656, or it was unmapped or the trace's (`Carried.back`, `Carried.fresh`, `Carried.lines`).

`carried_of_stop` gives it from `OodStop` (3267 to 3748) and `Still` (2656 to 3267).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Commit.X64.Ood.Entry (Lent Quieted OodStop OodEntry Still LendOff OpenKeeps proofHdr_eq)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ1 σ' σ3 : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {lines : Nat → BitVec 64 × Nat} {freed bs : List (BitVec 64 × Nat)} {m m1 m' m3 : MachineData} {q : BitVec 64}

/-- The byte `q` was the runtime's, unmapped, in a scratch's line, or in a block of `bs`. -/
abbrev Given (σ : RtState) (T : Nat) (sc : Scratches) (bs : List (BitVec 64 × Nat)) (m : MachineData) (q : BitVec 64) : Prop := RtMem σ T sc.lines m.dmem q ∨ InRegions bs q

/-- **The run from `m` at 2656 to `m'` at 3748**, where it hands back the blocks `bs`; the runtime goes from `σ` to `σ'` and the scratches' lines go to `lines`. -/
structure Carried (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (bs : List (BitVec 64 × Nat)) (m : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m' : MachineData) : Prop where
  rsp : rspOf m' = rspOf m
  rt : RtAt rt σ' m'.dmem
  ready : PoolReady σ' T pool wp cell { sc with lines := lines } m'.dmem
  get : ∀ q, Untouched S σ T pool wp sc bs m q → m'.dmem.get? q = m.dmem.get? q ∧ Untouched S σ' T pool wp { sc with lines := lines } [] m' q
  keep : ∀ b ∈ σ.live, 0 < b.2 → b ∉ bs → b ∉ sc.blocks T → b ∈ σ'.live ∧ b ∉ ({ sc with lines := lines } : Scratches).blocks T
  back : ∀ q, σ'.own q ∨ (m'.dmem.get? q).isNone → Given σ T sc bs m q
  lines : ∀ i < T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → Given σ T sc bs m q
  fresh : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → Given σ T sc bs m q
  pool : ∀ q, PoolMem pool wp T m'.dmem q ∨ 2 ≤ T ∧ LateMem σ' T sc.tbs q → PoolMem pool wp T m.dmem q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q
  threads : SameThreads σ σ'
  hole : HoleKept m m'

/-- **A byte that the run does not leave as it is** is one that the runtime or a block of the trace had, one of the code's stack or frame, or one of the pool's, its threads' or the scratches'. -/
theorem Carried.same (h : Carried rt S σ T pool wp cell sc bs m σ' lines m') :
    SameOutside m.dmem m'.dmem fun q ↦ Given σ T sc bs m q ∨ CodeByte S m q ∨ ¬ PoolOff σ T pool wp sc m.dmem q := fun q hq ↦ by
  simp only [not_or, not_not] at hq
  obtain ⟨⟨hr, hb⟩, hc, hp⟩ := hq
  exact (h.get q ⟨by_contra fun hn ↦ hr (.inr (.inl (by simpa using hn))), fun ho ↦ hr (.inl ho), hp, hc, hb⟩).1

/-- **A live block that the run leaves alone** stays live, is no scratch's line, and has its bytes; and no later stage writes them. -/
theorem Carried.block (h : Carried rt S σ T pool wp cell sc bs m σ' lines m') (hla : LiveApart σ m.dmem) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (h0 : 0 < b.2) (hn : b ∉ bs) (hl : b ∉ sc.blocks T)
    (hbs : ∀ b ∈ bs, b ∈ σ.live) (hp : ∀ q, InRange b.1 b.2 q → PoolOff σ T pool wp sc m.dmem q) (hc : ∀ q, InRange b.1 b.2 q → ¬ CodeByte S m q) :
    (b ∈ σ'.live ∧ b ∉ ({ sc with lines := lines } : Scratches).blocks T) ∧ ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q ∧ Untouched S σ' T pool wp { sc with lines := lines } [] m' q :=
  ⟨h.keep b hb h0 hn hl, fun q hq ↦ h.get q ⟨ProverAsm.Commit.X64.Keep.live_mapped hla hb hq, ProverAsm.Commit.X64.Keep.live_not_own hla hb hq, hp q hq, hc q hq, fun ⟨c, hc, hx⟩ ↦ live_not_both hla hb (hbs c hc) (fun e ↦ hn (e ▸ hc)) hq hx⟩⟩

/-- The line of a scratch with a byte is a live block. -/
private theorem line_live (hP : PoolReady σ T pool wp cell sc m.dmem) {i : Nat} (hi : i < T) (hq : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) : lineBlock (sc.lines i) ∈ σ.live :=
  (hP.1.2.2.2.1 i hi).2.1 (ProverAsm.Runtime.line_pos hq)

/-- A live block that is neither a line nor one of `bs` has no byte of these. -/
theorem not_given (hla : LiveApart σ m.dmem) (hP : PoolReady σ T pool wp cell sc m.dmem) (hbs : ∀ b ∈ bs, b ∈ σ.live) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hn : b ∉ bs) (hl : b ∉ sc.blocks T)
    (hq : InRange b.1 b.2 q) : ¬ Given σ T sc bs m q := by
  rintro ((h | h | ⟨i, hi, h⟩) | ⟨c, hc, h⟩)
  · exact ProverAsm.Commit.X64.Keep.live_not_own hla hb hq h
  · exact isNone_not_some h (ProverAsm.Commit.X64.Keep.live_mapped hla hb hq)
  · exact live_not_both hla hb (line_live hP hi h) (fun e ↦ hl (e ▸ List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) hq h
  · exact live_not_both hla hb (hbs c hc) (fun e ↦ hn (e ▸ hc)) hq h

omit [Kraken.Labels] in
private theorem self_mem {b : BitVec 64 × Nat} (h0 : 0 < b.2) : InRange b.1 b.2 b.1 := ProverAsm.Runtime.inRange_self h0

variable {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p0 : BitVec 64}

/-- `OodStop` at the state `d` with the runtime there at `σe` and the scratches with the lines `lines'`; each byte of the blocks that the commitment and the transcript own there is one of `G`. -/
def StopAt (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K) (sponge : Sponge) (proof : List UInt8) (m0 : MachineData) (σe : RtState) (lines' : Nat → BitVec 64 × Nat) (G : BitVec 64 → Prop) (d : MachineData) : Prop :=
  ∃ σ' lines buf cap m, rspOf m = rspOf m0 ∧ (frameWord m 120 = proveCommitLoc.logN m0 ∧ frameWord m 136 = proveCommitLoc.rate m0) ∧
    ProverAsm.Commit.X64.Ood.OodPostAt rt S σ' σe T pool wp cell { sc with lines := lines } proveOodLoc (ProverAsm.Statement.TranscriptTier.rootObserved sponge (ProverAsm.Commit.X64.Ood.Entry.commitRoot m0 msg)) (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (ProverAsm.Commit.X64.Ood.Entry.commitRoot m0 msg)) buf cap msg m d ∧
    ProverAsm.Commit.X64.Ood.OodMore σe (ProverAsm.Statement.TranscriptTier.rootObserved sponge (ProverAsm.Commit.X64.Ood.Entry.commitRoot m0 msg)) (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (ProverAsm.Commit.X64.Ood.Entry.commitRoot m0 msg)) msg m d ∧
    ProverAsm.Commit.X64.Keep.DataAt σ0 σe T sc lines' m0 msg (ProverAsm.Commit.X64.Ood.Entry.endBlocks m0 d.dmem) (frameAt m0 2192) d.dmem ∧
    ∃ b, ProverAsm.Statement.Whir.ProverDataAt d.dmem (frameAt m0 2192) b (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg ∧
      ProverAsm.Commit.X64.Keep.BlocksApart (ProverAsm.Commit.X64.Ood.Entry.openBlocks b m0 d.dmem) ∧
      OpenKeeps rt S σ0 T pool wp cell sc m0 d.dmem (ProverAsm.Commit.X64.Ood.Entry.openBlocks b m0 d.dmem) [ProverAsm.Commit.X64.Ood.proofBlockOf m0 d.dmem] σe lines' d ∧
      ProverAsm.Commit.X64.Keep.OffLines T lines' (ProverAsm.Commit.X64.Ood.proofBlockOf m0 d.dmem) ∧
      ∀ r ∈ ProverAsm.Commit.X64.Ood.Entry.openBlocks b m0 d.dmem ++ [ProverAsm.Commit.X64.Ood.proofBlockOf m0 d.dmem], 0 < r.2 → ∀ q, InRange r.1 r.2 q → G q

omit [Kraken.Labels] in
/-- **The memory fixes the buffers of a `ProverData`.** -/
theorem dataBlocks_unique {d : DataMem} {p : BitVec 64} {b b' : ProverAsm.Statement.Whir.DataBufs} {N ρ : Nat} (h : ProverAsm.Statement.Whir.ProverDataAt d p b N ρ msg) (h' : ProverAsm.Statement.Whir.ProverDataAt d p b' N ρ msg) :
    b = b' := by
  obtain ⟨-, ⟨⟨⟨_, -, a1, -⟩, -⟩, ⟨_, -, a2, -⟩, -⟩, ⟨⟨_, -, a3, -⟩, -⟩, -⟩ := h
  obtain ⟨-, ⟨⟨⟨_, -, b1, -⟩, -⟩, ⟨_, -, b2, -⟩, -⟩, ⟨⟨_, -, b3, -⟩, -⟩, -⟩ := h'
  have key : ∀ {a x y : BitVec 64}, UsizeAt d a x.toNat → UsizeAt d a y.toNat → x = y := fun h h' ↦
    BitVec.eq_of_toNat_eq ((ProverAsm.Bus.X64.wordAt_of_usizeAt h).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h').2)
  obtain ⟨_, _, _⟩ := b
  obtain ⟨_, _, _⟩ := b'
  obtain rfl := key a1 b1
  obtain rfl := key a2 b2
  obtain rfl := key a3 b3
  rfl

/-- **The run from 2656 to 3748**: `m` is the state at 2656, `m3` at 3267 and `m'` at 3748; `bs` are the trace's blocks. The premises are what `drop_commit_to` says of the first part, and what is known at 2656. -/
theorem carried_of_stop (hst : Still S σ m bs σ3 m3) (hpv : ∀ q, InRegions (pv.block 1) q → Lent σ m bs q) (hr : rspOf m3 = rspOf m)
    {rs ro : List (BitVec 64 × Nat)} (hla : LiveApart σ m.dmem) (hP : PoolReady σ T pool wp cell sc m.dmem) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) (hb : LendOff σ S T pool wp cell sc msg bs m)
    (ho : OodEntry S σ3 T pool wp cell sc msg sponge proof pv p0 m3) (hq : OodStop rt S σ3 T pool wp cell sc msg sponge proof m3 m') :
    ∃ σ' lines, Carried rt S σ T pool wp cell sc bs m σ' lines m' ∧ StopAt rt S σ3 T pool wp cell sc msg sponge proof m3 σ' lines (Given σ T sc bs m) m' := by
  have hQ : ∀ q, Untouched S σ T pool wp sc bs m q → m'.dmem.get? q = m.dmem.get? q := fun q h ↦ untouched_commit h hst hpv hr hP hF hb ho hq
  have harr : 2 ≤ T → ∀ p, InRange wp (workerBytes * T) p → m3.dmem.get? p = m.dmem.get? p := fun h2 p hp ↦ by
    have hm : PoolMem pool wp T m.dmem p := ⟨h2, .inr (.inl hp)⟩
    obtain ⟨h1, h3, -, h4⟩ := hF.2.2.2.2.1.2.2.2.1 p (.inl (.inl hm))
    exact hst.get p ⟨⟨(hP.1.2.1 h2).pool.2.2.2.2.2.2.2.2.2.2.2.1 p hm, h3⟩, fun hx ↦ hb.shared p hx (.inl (.inl hm)), h1,
      fun hx ↦ h4 ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩⟩
  have hlent : ∀ {q}, Lent σ m bs q → Given σ T sc bs m q := fun {q} h ↦ by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
  obtain ⟨σ1, l1, buf, cap, m1, -, ⟨hr1, hway⟩, hwd, σe, lines, hpost, hmore, hD, hdat, hhole, hbuf⟩ := hq
  rw [proofHdr_eq ho] at hway
  obtain ⟨haRt, haKept, -, haLive, haFresh⟩ := hway
  have hpost0 := hpost
  obtain ⟨_, _, _, _, hrs, -, -, hk2, -⟩ := hpost
  -- what the second part may change of the runtime's kind, in the words of 2656
  have g3 : ∀ q, RtMem σ3 T sc.lines m3.dmem q ∨ InRegions (pv.block 1) q → Given σ T sc bs m q := fun q h ↦ by
    rcases h with (h | h | h) | h
    · exact hlent (hst.own q h)
    · exact hlent (hst.gone q h)
    · exact .inl (.inr (.inr h))
    · exact hlent (hpv q h)
  have g1 : ∀ q, RtMem σ1 T l1 m1.dmem q ∨ InRegions [(buf, cap)] q → Given σ T sc bs m q := fun q h ↦ by
    rcases h with h | ⟨c, hc, h⟩
    · exact g3 q (ProverAsm.Runtime.rtMem_trans haRt haKept h)
    · obtain rfl := List.mem_singleton.1 hc
      exact g3 q (haFresh q h)
  have hat : StopAt rt S σ3 T pool wp cell sc msg sponge proof m3 σe lines (Given σ T sc bs m) m' := by
    obtain ⟨b, h1, h2, h3, h4⟩ := hbuf
    refine ⟨σ1, l1, buf, cap, m1, hr1, hwd, hpost0, hmore, hdat, b, h1, h2, h3, h4, fun r hr h0 q hq ↦ ?_⟩
    obtain ⟨ptr, cap', zp, zcap, -, -, -, -, -, -, ⟨_, -, u248, -⟩, u240, hreg, ⟨_, -, u8, -⟩, -, u0, hfz, -⟩ := hpost0
    have fa : ∀ o, frameAt m1 o = frameAt m3 o := fun o ↦ by unfold frameAt; rw [hr1]
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨b', h1', hm, -⟩ := hdat
        rw [dataBlocks_unique h1 h1'] at hr
        exact g3 q (.inl ((hm r hr h0).1.2.2 q hq))
      · obtain rfl := List.mem_singleton.1 hr
        have e : ProverAsm.Commit.X64.Ood.claimBlockOf m3 m'.dmem = (zp, 24 * zcap) := by
          replace u8 : UsizeAt m'.dmem (off (frameAt m3 2360) 8) zp.toNat := by rw [← fa]; exact u8
          replace u0 : UsizeAt m'.dmem (frameAt m3 2360) zcap := by rw [← fa]; exact u0
          unfold ProverAsm.Commit.X64.Ood.claimBlockOf
          rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt u8).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt u0).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [e] at hq
        obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfz.1.2.1 hq
        rcases (hfz.1.2.2 i hi).1 with h | h | h
        · exact g1 _ (.inl (.inl h))
        · exact g1 _ (.inl (.inr (.inl h)))
        · exact h.elim
    · obtain rfl := List.mem_singleton.1 hr
      have e : ProverAsm.Commit.X64.Ood.proofBlockOf m3 m'.dmem = (ptr, cap') := by
        replace u248 : UsizeAt m'.dmem (off (frameAt m3 960) 248) ptr.toNat := by rw [← fa]; exact u248
        replace u240 : UsizeAt m'.dmem (off (frameAt m3 960) 240) cap' := by rw [← fa]; exact u240
        unfold ProverAsm.Commit.X64.Ood.proofBlockOf
        rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt u248).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt u240).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [e] at hq
      rcases hreg.1 with h | h
      · exact g1 q (.inr ⟨(buf, cap), List.mem_singleton_self _, (List.cons.inj h).1 ▸ hq⟩)
      · obtain ⟨-, hw, hb⟩ := h _ (List.mem_singleton_self _)
        obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hw hq
        rcases (hb i hi).1 with h | h | ⟨b, hb, h⟩ | h
        · exact g1 _ (.inl (.inl h))
        · exact g1 _ (.inl (.inr (.inl h)))
        · obtain rfl := List.mem_singleton.1 hb
          exact g1 _ (.inr ⟨_, List.mem_singleton_self _, h⟩)
        · exact g1 _ (.inl h)
  have ge : ∀ q, RtMem σe T lines m'.dmem q → Given σ T sc bs m q := fun q h ↦
    g1 q ((ProverAsm.Runtime.rtMem_trans hD (hk2.mono fun q h ↦ h.imp_right fun h ↦ ⟨_, List.mem_singleton_self _, h⟩) h))
  have hfresh3 : ∀ b ∈ σ3.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → Given σ T sc bs m q := fun b hb ↦ (hst.newLive b hb).imp_right fun h q hq ↦ hlent (h q hq)
  have hfresh1 : ∀ b ∈ σ1.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → Given σ T sc bs m q := fun b hb ↦ by
    by_cases h : b ∈ σ3.live
    · exact hfresh3 b h
    · exact .inr fun q hq ↦ g3 q (haRt.2.2.2.2.2.1 b hb h q hq)
  have hpool : ∀ q, PoolMem pool wp T m'.dmem q ∨ 2 ≤ T ∧ LateMem σe T sc.tbs q → PoolMem pool wp T m.dmem q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q := fun q h ↦ by
    have h1 := ProverAsm.Commit.X64.Ood.pool_back hD h
    rcases ProverAsm.Commit.X64.Ood.pool_back haRt h1 with h | ⟨h2, h⟩
    · exact .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of harr q).mp h)
    · exact .inr ⟨h2, lateMem_threads hst.threads h⟩
  have hln : ∀ i < T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → Given σ T sc bs m q := fun i hi q h ↦ ge q (.inr (.inr ⟨i, hi, h⟩))
  refine ⟨σe, lines, ⟨hrs.trans (hr1.trans hr), hD.1, hD.2.2.1, fun q h ↦ ?_, fun b hb' h0 hn hl ↦ ?_, fun q h ↦ ge q (h.imp_right .inl), hln, fun b hb ↦ ?_, hpool,
    hst.threads.trans (haRt.2.2.2.2.2.2.2.trans hD.2.2.2.2.2.2.2), hst.hole.trans hhole⟩, hat⟩
  · have e := hQ q h
    have hg : ¬ Given σ T sc bs m q := by
      rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
      · exact h.own hx
      · exact isNone_not_some hx h.some
      · exact h.pool.2.2 (line_regions hi hx)
      · exact h.freed hx
    refine ⟨e, e ▸ h.some, fun hx ↦ hg (ge q (.inl hx)), ⟨fun hx ↦ (hpool q (.inl hx)).elim h.pool.1 h.pool.2.1, fun hx ↦ (hpool q (.inr hx)).elim h.pool.1 h.pool.2.1, ?_⟩, ?_, fun ⟨_, hc, _⟩ ↦ nomatch hc⟩
    · rintro ⟨r, hr, hx⟩
      obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h.pool.2.2 (cell_regions hi hx)
      · obtain rfl := List.mem_singleton.mp hr
        exact hg (hln i hi q hx)
    · rw [codeByte_rsp (hrs.trans (hr1.trans hr))]
      exact h.code
  · have hg : ¬ Given σ T sc bs m b.1 := not_given hla hP hb.live hb' hn hl (self_mem h0)
    have hg : ∀ {q}, q = b.1 → ¬ Given σ T sc bs m q := fun e ↦ e ▸ hg
    have h3 := hst.keep b hb' hn
    have h1 := haRt.2.1 b h3 hl fun hx ↦ hg rfl (hlent (hpv _ ⟨b, hx, self_mem h0⟩))
    have h2 := hD.2.1 b h1 (fun hx ↦ by
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hx
      exact hg rfl (g1 _ (.inl (.inr (.inr ⟨i, List.mem_range.1 hi, by rw [show lineBlock (l1 i) = b from e]; exact self_mem h0⟩))))) fun hx ↦ hg rfl (g1 _ (.inr ⟨b, hx, self_mem h0⟩))
    refine ⟨h2, fun hx ↦ ?_⟩
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hx
    exact hg rfl (hln i (List.mem_range.1 hi) _ (by rw [show lineBlock (lines i) = b from e]; exact self_mem h0))
  · by_cases h : b ∈ σ1.live
    · exact hfresh1 b h
    · exact .inr fun q hq ↦ g1 q (hD.2.2.2.2.2.1 b hb h q hq)

end

#guard_axioms carried_of_stop
#guard_axioms Carried.block
#guard_axioms Carried.same

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
