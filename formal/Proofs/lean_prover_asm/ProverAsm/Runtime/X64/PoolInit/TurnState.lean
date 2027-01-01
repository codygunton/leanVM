module

public import ProverAsm.Runtime.X64.PoolInit.Many
public import ProverAsm.Runtime.X64.Topology.Effect

/-!
# Between two calls of a turn of the spawn loop (x86-64)

`TurnAt`: what holds along one turn (`SpawnTurn`), from the closure's entry `m`, `σ` to `d`, `σ1`, while the turn holds the
heap blocks `Bs` (the thread's name, its `Thread`, the packet, the closure, the start block): the run's frame, the words
of the closure's frame that the loop reads, and the pool with the threads started so far. The pool's live blocks are
among the others, `R`, so a call that takes one of `Bs` leaves the pool alone.

- `TurnAt.step`: the turn's own instructions;
- `TurnAt.call`: a call with an effect `Eff`, which takes some of `Bs` and gives new blocks.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_postRel Frame.get_eq not_isNone_of_isSome
  scratch_iff)

@[expose] public section

/-- The offsets of the frame's words that the loop reads and a turn does not write. -/
def keepOffs : List Nat := [40, 136, 152, 160, 688, 696, 704, 712, 720, 728]

/-- A byte of none of those words. -/
def OffKeep (m : MachineData) (q : BitVec 64) : Prop := ∀ o ∈ keepOffs, ¬ InRange (fb m + BitVec.ofNat 64 o) 8 q

/-- A byte the turn may write besides its blocks: on the closure's stack off `keepOffs`, or in std's private statics. -/
def TurnW [Kraken.Labels] (Sc : Nat) (tb : BitVec 64) (m : MachineData) (q : BitVec 64) : Prop :=
  (scratch m (Sc + 736) q ∧ OffKeep m q) ∨ InStatics (spawnStatics tb) q

/-- **Between two calls of a turn** that holds the blocks `Bs`, the other live blocks `R`. -/
structure TurnAt [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64) (Bs R : List Topo.Blk)
    (d : MachineData) : Prop where
  df : d.df = false
  fr : Fr rt σ σ1 (VT Sc σ c P tb m) m d
  hole : HoleKept m d
  w40 : WordAt d.dmem (fb m + BitVec.ofNat 64 40) 8 T
  w136 : WordAt d.dmem (fb m + BitVec.ofNat 64 136) 8 p.toNat
  w152 : WordAt d.dmem (fb m + BitVec.ofNat 64 152) 8 P.toNat
  w160 : WordAt d.dmem (fb m + BitVec.ofNat 64 160) 8 (spawnHooksCell tb).toNat
  sv : ∀ x ∈ saves, WordAt d.dmem (fb m + BitVec.ofNat 64 x.2) 8 (m.regs.get64 x.1).toNat
  live : σ1.live.Perm (Bs ++ R)
  made : PoolMade σ m { σ1 with live := R } d.dmem p wp T i tbs off
  tls : σ1.tls = tbs
  threads : ThreadsAt σ m σ1 d.dmem off i
  blk : ∀ q, InBlks Bs q → NewAt σ m σ1 d.dmem q ∧ ¬ PoolUses p wp T i tbs off d.dmem q

end

public section

theorem keepOffs_le : ∀ o ∈ keepOffs, o + 8 ≤ 736 := by decide
theorem saves_keep : ∀ x ∈ saves, x.2 ∈ keepOffs := by decide

section

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ σ1 σ2 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d d' : MachineData} {Bs B B' R take give : List Topo.Blk} {G W : BitVec 64 → Prop}

/-- **A loop's head is a turn that holds nothing.** -/
theorem SpawnInv.turn (h : SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs d) :
    TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs [] σ1.live d :=
  ⟨h.df, h.fr, h.hole, h.w40, h.w136, h.w152, h.w160, h.sv, .refl _, h.made, h.tls, h.threads, fun _ h ↦ absurd h not_inBlks_nil⟩

/-- **A call's effect after a run**, the call releasing at most bytes that the run got. -/
theorem frame_callRel {Rel V W : BitVec 64 → Prop} {S : Nat} {σa : RtState} (hf : Fr rt σ σa V m d) (h : RtPostRel rt S σa σ2 W Rel d d')
    (hRel : ∀ q, Rel q → σ.own q ∨ (m.dmem.get? q).isNone) (hng : ∀ q, σ2.own q → σ.own q ∨ (m.dmem.get? q).isNone)
    (hW : ∀ q, scratch d S q ∨ W q → V q) : Fr rt σ σ2 V m d' := by
  refine ⟨fun q hq hm ↦ h.1.2 q (fun h' ↦ h'.elim (frame_own hf hm fun h ↦ hq (.inl h)) fun h' ↦
    (hRel q h').elim (fun h ↦ hq (.inl h)) (not_isNone_of_isSome hm)) (hf.1 q hq hm), h.inv, h.apart, fun q hq ↦ ?_,
    fun q hq ↦ (hng q hq).imp_right .inl, h.got, rfl, rfl⟩
  refine (h.frame q fun h' ↦ hq ?_).trans (hf.2.2.2.1 q hq)
  rcases h' with h' | h' | h' | h'
  · exact (frame_new hf h').imp_right fun h ↦ .inr (.inr h)
  · exact .inr (.inl (hW q (.inl h')))
  · exact .inr (.inl (hW q (.inr h')))
  · exact (Fr.none hf h').imp_right fun h ↦ .inr (.inr h)

/-- What a turn writes, in terms of the closure's entry: allowed, data memory there and none of the runtime's, off the
memory the run got. -/
theorem turnW_mine (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) {q : BitVec 64}
    (hq : TurnW Sc tb m q) : VT Sc σ c P tb m q ∧ (m.dmem.get? q).isSome ∧ ¬ σ.own q := by
  rcases hq with ⟨hq, -⟩ | hq
  · have hsr : scratchRet m (Sc + 736) q := (sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 hq; omega)
    exact ⟨.inl (.inl hq), stack_mine h.rtp hsr⟩
  · have ho := (hs.stdOff q hq).1
    refine ⟨.inr hq, ?_, fun h' ↦ ho (.inr (.inr (.inl h')))⟩
    obtain ⟨r, hr, hin⟩ := hq
    exact mapped_inRange (hs.std r hr).1 hin

omit [Kraken.Labels] in
/-- A kept word of the frame, where the bytes that change are none of its. -/
theorem keep_word {o v : Nat} (ho : o ∈ keepOffs)
    (he : ∀ q, InRange (fb m + BitVec.ofNat 64 o) 8 q → d'.dmem.get? q = d.dmem.get? q)
    (hw : WordAt d.dmem (fb m + BitVec.ofNat 64 o) 8 v) : WordAt d'.dmem (fb m + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun _ ht ↦ he _ (inRange_ofNat ht (by have := keepOffs_le o ho; omega))

/-- **The turn across a change** that keeps the frame's words, the pool's bytes and the started workers' `WORKER_ID`s: the
common part. -/
theorem TurnAt.change {R' : List Topo.Blk}
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hdf : d'.df = false)
    (hf : Fr rt σ σ2 (VT Sc σ c P tb m) m d') (hh : HoleKept d d')
    (hkw : ∀ q, (∃ o ∈ keepOffs, InRange (fb m + BitVec.ofNat 64 o) 8 q) → d'.dmem.get? q = d.dmem.get? q)
    (hu : ∀ q, PoolUses p wp T i tbs off d.dmem q → d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ2.own q)
    (hst : SameThreads σ1 σ2) (hth : ThreadsAt σ m σ2 d'.dmem off i)
    (hl : σ2.live.Perm (B' ++ R')) (hR : ∀ b ∈ R, b ∈ R')
    (hb : ∀ q, InBlks B' q → NewAt σ m σ2 d'.dmem q ∧ ¬ PoolUses p wp T i tbs off d.dmem q)
    (hid : ∀ j, 0 < j → j < i → ∀ q, InRange (tbs j + addrOf workerIdDtpoffLabel) 8 q →
      d'.dmem.get? q = d.dmem.get? q) :
    TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs B' R' d' := by
  have hwp : ∀ q, InRange wp (workerBytes * T) q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦
    (hu q (.inl (.inr (.inl hq)))).1
  have hk : ∀ {o v : Nat}, o ∈ keepOffs → WordAt d.dmem (fb m + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (fb m + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ keep_word ho (fun q hq ↦ hkw q ⟨_, ho, hq⟩) hw
  exact ⟨hdf, hf, hi.hole.trans hh, hk (by decide) hi.w40, hk (by decide) hi.w136, hk (by decide) hi.w152,
    hk (by decide) hi.w160, fun x hx ↦ hk (saves_keep x hx) (hi.sv x hx), hl,
    hi.made.step (σb := { σ2 with live := R' }) hu hR hst.2 hid, hst.1.trans hi.tls, hth, fun q hq ↦ ⟨(hb q hq).1, fun hq' ↦ (hb q hq).2
      (hq'.imp_left (poolBytes_congr hi.made.wNw hwp))⟩⟩

/-- A byte of the frame's kept words is the stack's, data memory and none of the runtime's. -/
theorem keep_mine (h : ClosurePre rt Sc σ c P T m) {q : BitVec 64}
    (hq : ∃ o ∈ keepOffs, InRange (fb m + BitVec.ofNat 64 o) 8 q) :
    ((rspOf m).toNat - 736 ≤ q.toNat) ∧ (m.dmem.get? q).isSome ∧ ¬ σ.own q := by
  obtain ⟨o, ho, hq⟩ := hq
  have hb := keepOffs_le o ho
  have e := (fb_in h.rtp (by omega) (by omega)).1 hq
  exact ⟨by omega, stack_mine h.rtp (fb_sr h.rtp (by omega) (by omega) hq)⟩

/-- **The turn across its own instructions**: they write the frame off the kept words, std's statics and its blocks. -/
theorem TurnAt.step (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem W) (hW : ∀ q, W q → TurnW Sc tb m q ∨ InBlks Bs q) (hh : HoleKept d d')
    (hdf : d'.df = false) : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d' := by
  have hold : ∀ q, InBlks Bs q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ1.own q := fun q hq ↦
    ⟨(hi.blk q hq).1.1, (hi.blk q hq).1.2.1⟩
  have hf : Fr rt σ σ1 (VT Sc σ c P tb m) m d' := by
    refine frame_step hi.fr hk hw (fun q hq ↦ ?_) fun l hl j hj hq ↦ ?_
    · rcases hW q hq with h3 | h3
      · obtain ⟨h4, h5, h6⟩ := turnW_mine h hs h3
        exact ⟨h4, frame_own hi.fr h5 h6⟩
      · exact ⟨.inl (.inr (.inr (hold q h3).1)), (hold q h3).2⟩
    · have hg := got_mine h.rtp hl (inRange_ofNat hj (by omega))
      rcases hW _ hq with (⟨h3, -⟩ | h3) | h3
      · exact hg.2.2 ((sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 h3; omega))
      · obtain ⟨r, hr, hin⟩ := h3
        exact (hs.std r hr).2.2 l hl j hj hin
      · exact (hold _ h3).1.elim hg.2.1 (not_isNone_of_isSome hg.1)
  have hkm : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → (d.dmem.get? q).isSome → ¬ σ1.own q → ¬ InLive σ1 q →
      d'.dmem.get? q = d.dmem.get? q := fun q hq _ _ hnl ↦
    hw q fun hq' ↦ (hW q hq').elim (fun h3 ↦ hq.elim (turnW_mine h hs h3).2.2 (not_isNone_of_isSome (turnW_mine h hs h3).2.1))
      fun ⟨b, hb, hin⟩ ↦ hnl ⟨b, hi.live.mem_iff.mpr (List.mem_append_left _ hb), hin⟩
  refine hi.change hdf hf hh (fun q hq ↦ hw q fun hq' ↦ ?_) (fun q hq ↦ ?_) ⟨rfl, rfl⟩ (hi.threads.write hkm) hi.live
    (fun _ h ↦ h) (fun q hq ↦ ?_) fun j h0 hj q hq ↦ hi.threads.keep_ids hkm j h0 hj q (by rw [hi.tls]; exact hq)
  · obtain ⟨-, h1, h2⟩ := keep_mine h hq
    rcases hW q hq' with (⟨-, h3⟩ | h3) | h3
    · obtain ⟨o, ho, hq⟩ := hq
      exact h3 o ho hq
    · obtain ⟨o, ho, hq⟩ := hq
      have hb := keepOffs_le o ho
      exact (hs.stdOff q h3).2 (fb_sr h.rtp (by omega) (by omega) hq)
    · exact (hold q h3).1.elim h2 (not_isNone_of_isSome h1)
  · have hn := hi.made.uses hq
    refine ⟨hw q fun hq' ↦ ?_, hn.2.1⟩
    rcases hW q hq' with h3 | h3
    · obtain ⟨-, h4, h5⟩ := turnW_mine h hs h3
      exact hn.1.elim h5 (not_isNone_of_isSome h4)
    · exact (hi.blk q h3).2 hq
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hi.blk q hq
    exact ⟨⟨h1, h2, hk q h3⟩, h4⟩

/-- **The turn across a call** entered at the frame's base, which takes the blocks `take` of the turn's and gives it
`give`, writing for the turn only what the turn may write. -/
theorem TurnAt.call (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (take ++ B) R d) (hr : rspOf d = fb m)
    (he : Eff rt Sc σ1 σ2 G take give d d') (hG : ∀ q, G q → TurnW Sc tb m q)
    (hB : ∀ q, InBlks B q → ¬ InBlks take q) :
    ∃ R', TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs (give ++ B) R' d' := by
  have h1 := h.rtp.1.1
  obtain ⟨lk, hlk⟩ := he.live (B ++ R) (by rw [← List.append_assoc]; exact hi.live)
  have htk : ∀ q, InBlks take q → NewAt σ m σ1 d.dmem q ∧ ¬ PoolUses p wp T i tbs off d.dmem q := fun q ⟨b, hb, hq⟩ ↦
    hi.blk q ⟨b, List.mem_append_left _ hb, hq⟩
  have hold : ∀ q, σ1.own q → σ.own q ∨ (m.dmem.get? q).isNone := fun q hq ↦
    frame_new hi.fr hq
  have hzone : ∀ q, Zone σ1 take d q → σ.own q ∨ (m.dmem.get? q).isNone := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact hold q hq
    · exact Fr.none hi.fr hq
    · exact (htk q hq).1.1
  -- the callee's stack is below the frame
  have hsc : ∀ q, scratch d Sc q → scratch m (Sc + 736) q ∧ q.toNat < (rspOf m).toNat - 736 := fun q hq ↦ by
    rw [scratch_iff (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp] at hq
    exact ⟨(s_iff h.rtp).2 (by omega), hq.2⟩
  have hf : Fr rt σ σ2 (VT Sc σ c P tb m) m d' := by
    refine frame_callRel hi.fr he.post (fun q hq ↦ (htk q hq).1.1) (fun q hq ↦ hzone q (he.own q hq)) fun q hq ↦ ?_
    · rcases hq with hq | hq | hq
      · exact .inl (.inl (hsc q hq).1)
      · exact (turnW_mine h hs (hG q hq)).1
      · exact .inl (.inr (.inr (htk q hq).1.1))
  -- a byte that is data memory, not the runtime's, off the callee's stack, its writes and the blocks it takes
  have hkeep : ∀ q, (d.dmem.get? q).isSome → ¬ σ1.own q → ¬ scratch d Sc q → ¬ G q → ¬ InBlks take q →
      d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ2.own q := fun q g1 g2 g3 g4 g5 ↦
    ⟨(Frame.of_postRel he.post fun _ h ↦ .inr h).get_eq g2 g3 (fun hq ↦ hq.elim g4 g5) g1, fun hq ↦ by
      rcases he.own q hq with hq | hq | hq
      · exact g2 hq
      · exact not_isNone_of_isSome g1 hq
      · exact g5 hq⟩
  -- a byte the run got is neither on the stack nor one of the turn's writes
  have hnew : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → ¬ scratch d Sc q ∧ ¬ G q := fun q hn ↦
    ⟨fun hq ↦ (new_off h hs hn).1 ((sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 (hsc q hq).1; omega)), fun hq ↦ by
      obtain ⟨-, h4, h5⟩ := turnW_mine h hs (hG q hq)
      exact hn.elim h5 (not_isNone_of_isSome h4)⟩
  have hin : ∀ q, InBlks take q → InLive σ1 q := fun q ⟨b, hb, hq⟩ ↦
    ⟨b, hi.live.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb)), hq⟩
  have hkm : ∀ q, (σ.own q ∨ (m.dmem.get? q).isNone) → (d.dmem.get? q).isSome → ¬ σ1.own q → ¬ InLive σ1 q →
      d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ2.own q := fun q g1 g2 g3 g4 ↦
    hkeep q g2 g3 (hnew q g1).1 (hnew q g1).2 fun h' ↦ g4 (hin q h')
  have hth : ThreadsAt σ m σ2 d'.dmem off i := hi.threads.step (Z := Zone σ1 take d) he.post.threads.1 hkm he.new
    fun q hz ↦ ⟨hzone q hz, hz.imp_right fun h' ↦ h'.imp_right (hin q)⟩
  refine ⟨lk ++ R, hi.change he.df hf he.hole (fun q hq ↦ ?_) (fun q hq ↦ ?_) he.post.threads hth ?_
    (fun _ hb ↦ List.mem_append_right _ hb) (fun q hq ↦ ?_) fun j h0 hj q hq ↦
      hi.threads.keep_ids (fun q g1 g2 g3 g4 ↦ (hkm q g1 g2 g3 g4).1) j h0 hj q (by rw [hi.tls]; exact hq)⟩
  · obtain ⟨h2, h3, h4⟩ := keep_mine h hq
    refine (hkeep q (hi.fr.off q h4 h3) (frame_own hi.fr h3 h4) (fun hq' ↦ ?_) (fun hq' ↦ ?_) fun hq' ↦
      (htk q hq').1.1.elim h4 (not_isNone_of_isSome h3)).1
    · have := (hsc q hq').2
      omega
    · obtain ⟨o, ho, hq⟩ := hq
      have hb := keepOffs_le o ho
      rcases hG q hq' with ⟨-, h5⟩ | h5
      · exact h5 o ho hq
      · exact (hs.stdOff q h5).2 (fb_sr h.rtp (by omega) (by omega) hq)
  · have hn := hi.made.uses hq
    exact hkeep q hn.2.2 hn.2.1 (hnew q hn.1).1 (hnew q hn.1).2 fun hq' ↦ (htk q hq').2 hq
  · -- the live blocks: `give`, the turn's others, the rest
    refine hlk.trans ?_
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  · obtain ⟨b, hb, hq⟩ := hq
    rcases List.mem_append.mp hb with hb | hb
    · -- a block the call gave: from the runtime, unmapped memory or a block it took
      have hz := he.fresh b hb q hq
      have hbl : b ∈ σ2.live := hlk.mem_iff.mpr (List.mem_append_left _ hb)
      obtain ⟨t, ht, rfl⟩ := exists_of_inRange hq
      have hla := hf.2.2.1
      refine ⟨⟨hzone _ hz, hla.1 b hbl t ht, (hla.2.2 b hbl).1 t ht⟩, fun hu ↦ ?_⟩
      have hn := hi.made.uses hu
      rcases hz with hz | hz | hz
      · exact hn.2.1 hz
      · exact not_isNone_of_isSome hn.2.2 hz
      · exact (htk _ hz).2 hu
    · obtain ⟨⟨h2, h3, h4⟩, h5⟩ := hi.blk q ⟨b, List.mem_append_right _ hb, hq⟩
      have hkq := hkeep q h4 h3 (hnew q h2).1 (hnew q h2).2 (hB q ⟨b, hb, hq⟩)
      exact ⟨⟨h2, hkq.2, by rw [hkq.1]; exact h4⟩, h5⟩

/-- **A turn that holds nothing** and left the loop's other words in place is a loop's head again. -/
theorem TurnAt.spawnInv (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs [] R d) (h1 : rspOf d = fb m + 8#64)
    (h2 : reg d .r13 = BitVec.ofNat 64 i) (h3 : reg d .r14 = fb m + BitVec.ofNat 64 248)
    (h4 : WordAt d.dmem (addrOf envLockLabel) 4 0)
    (h5 : WordAt d.dmem (spawnHooksCell tb) 8 0 ∧ ∃ b ≤ 1, WordAt d.dmem (spawnHooksCell tb + 8#64) 1 b)
    (h6 : ∃ f, WordAt d.dmem (addrOf minStackDlsymLabel) 8 f.toNat ∧ (f = 0 ∨ f = 1 ∨ f = addrOf minStackFnLabel))
    (h7 : MinDefault d.dmem) (h8 : 2 ≤ i → Settled tb d.dmem) :
    SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs d :=
  ⟨hi.df, h1, h2, h3, hi.fr, hi.hole, hi.w40, hi.w136, hi.w152, hi.w160, hi.sv, h4, h5, h6, h7, h8,
    hi.made.step (fun _ hq ↦ ⟨rfl, (hi.made.uses hq).2.1⟩) (fun _ hb ↦ hi.live.mem_iff.mpr hb) rfl fun _ _ _ _ _ ↦ rfl,
    hi.tls, hi.threads⟩

end

end

end ProverAsm.Runtime.X64.PoolInit
