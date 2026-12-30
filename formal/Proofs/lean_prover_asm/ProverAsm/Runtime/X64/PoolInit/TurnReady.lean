module

public import ProverAsm.Runtime.X64.PoolInit.TurnTail

/-!
# What the creator owes a new worker (x86-64)

`ready_at`: at `pthread_create`'s call the turn has prepared all that the worker's start needs (`Worker.Ready`), in every
memory `d1` that the library may leave when it makes the thread: it changed only its own memory, its stack and the out
word, and the thread's memory was its own or unmapped. `WorkerFacts`: the image's tables that the start reads.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome scratch_iff)

@[expose] public section

/-- **The image's tables that a worker's start reads** (`startTables` but for the first, the second word of std's own `DTORS`,
which is among std's statics), at the closure's entry: read-only, off the slot of
`__tls_get_addr`, with the words the start needs; `DTORS` at a multiple of `8`. -/
structure WorkerFacts [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) : Prop where
  ro : ∀ r ∈ startTables.tail, ReadOnly Sc σ c P tb m r
  off : ∀ q, InWords startTables.tail q → ¬ TlsSlot q
  shim : WordAt m.dmem (addrOf startVtableLabel + 24#64) 8 (Kraken.label! startCallLabel).toBitVec.toNat
  handle : WordAt m.dmem (addrOf handleVtableLabel + 32#64) 8 (Kraken.label! handleClosureLabel).toBitVec.toNat
  slot : ∀ l ∈ Worker.Start.slots ++ ["pthread_key_create", "pthread_key_delete"],
    WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  tls : ∀ l ∈ [currentTlsIndexLabel, spawnHooksTlsIndexLabel, workerIdTlsIndexLabel],
    WordAt m.dmem (addrOf l + 8#64) 8 0
  align : (addrOf dtorsKeyLabel).toNat % 8 = 0

end

public section

/-- Two blocks of a list whose blocks are pairwise apart. -/
theorem pair_apart {L : List Topo.Blk} (hL : L.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {b b' : Topo.Blk}
    (hb : b ∈ L) (hb' : b' ∈ L) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  induction L with
  | nil => cases hb
  | cons x L ih =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.1 hb with rfl | hb1
    · rcases List.mem_cons.1 hb' with rfl | hb2
      · exact absurd rfl hne
      · exact hL.1 _ hb2
    · rcases List.mem_cons.1 hb' with rfl | hb2
      · exact Or.symm (hL.1 _ hb1)
      · exact ih hL.2 hb1 hb2

/-- A range of one byte. -/
theorem inRange_one {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  obtain ⟨j, hj, rfl⟩ := exists_of_inRange h
  obtain rfl : j = 0 := by omega
  exact BitVec.add_zero a

/-- The first `w` bytes of a range, and `n` bytes at an offset `o ≥ w`. -/
theorem later_off {a q : BitVec 64} {w o n : Nat} (h : w ≤ o) (hn : o + n ≤ 2 ^ 64) (h1 : InRange a w q)
    (h2 : InRange (a + BitVec.ofNat 64 o) n q) : False := by
  obtain ⟨j, hj, rfl⟩ := exists_of_inRange h2
  rw [addr_add] at h1
  unfold InRange at h1
  rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)] at h1
  omega

theorem noWrap8 {b : BitVec 64} (h : NoWrap b 48) : NoWrap b 8 := by
  unfold NoWrap at h ⊢
  omega

theorem wordAddr_of {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) : wordAddr d a = v := by
  unfold wordAddr
  rw [h.2, ofNat_toNat64]

variable [Host] {rt : Runtime} {Sc N : Nat} {σ σa σ1 : RtState}
  {c P tb p wp t s f pk nm e x sp tb' : BitVec 64} {off T i l v : Nat} {tbs : Nat → BitVec 64} {m d : MachineData}
  {d1 : DataMem} {R : List Topo.Blk}

/-- **A byte the creation leaves alone**: data memory at the call, none of the runtime's, off the closure's stack. -/
theorem old_byte (h : ClosurePre rt Sc σ c P T m) (hr : rspOf d = fb m)
    (hso : SameOutside d.dmem d1 fun q ↦ σa.own q ∨ (d.dmem.get? q).isNone ∨ scratch d Sc q ∨
      InRange (fb m + BitVec.ofNat 64 32) 8 q)
    (hng : NoGift σa σ1 d) (hthr : ∀ q, ThreadMem tb' off sp N q → σa.own q ∨ (d.dmem.get? q).isNone) {q : BitVec 64}
    (h1 : (d.dmem.get? q).isSome) (h2 : ¬ σa.own q) (h3 : ¬ scratchRet m (Sc + 736) q) :
    d1.get? q = d.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ ThreadMem tb' off sp N q := by
  have hlo := h.rtp.1.1
  have e : d1.get? q = d.dmem.get? q := hso q fun hc ↦ by
    rcases hc with hc | hc | hc | hc
    · exact h2 hc
    · exact not_isNone_of_isSome h1 hc
    · rw [scratch_iff (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp] at hc
      exact h3 ((sr_iff h.rtp).2 (by omega))
    · exact h3 (fb_sr h.rtp (o := 32) (n := 8) (by decide) (by decide) hc)
  exact ⟨e, by rw [e]; exact h1, fun ho ↦ (hng q ho).elim h2 (not_isNone_of_isSome h1),
    fun ht ↦ (hthr q ht).elim h2 (not_isNone_of_isSome h1)⟩

/-- The entry of worker `i` in the array. -/
abbrev rowAt (wp : BitVec 64) (i : Nat) : BitVec 64 := wp + BitVec.ofNat 64 (workerBytes * i)

omit [Host] in
theorem row_noWrap (hN : NoWrap wp (workerBytes * T)) (hiT : i < T) : NoWrap (rowAt wp i) 12 := by
  have h2 : wp.toNat + 24 * T ≤ 2 ^ 64 := hN
  have e : (rowAt wp i).toNat = wp.toNat + 24 * i := by
    show (wp + BitVec.ofNat 64 (24 * i)).toNat = _
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold NoWrap
  omega

/-- **The places of the new worker**, read in the memory `d1` where it is created. -/
structure PlacesAt (d1 : DataMem) (s t f p wp nm : BitVec 64) (i l T : Nat) : Prop where
  thr : tOf s d1 = t
  clo : cloOf s d1 = f
  pool : poolOf s d1 = p
  num : numOf s d1 = BitVec.ofNat 64 i
  arr : arrOf s d1 = wp
  entry : entryOf s d1 = rowAt wp i
  name : nameOf s d1 = nm
  size : wordOf d1 (t + 32#64) 8 = l
  len : wordOf d1 (p + 584#64) 8 = T

theorem PlacesAt.of {d1 : DataMem} (g : Given d1 p t s f pk nm i l) (hi : i < 2 ^ 64)
    (hw : WordAt d1 (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat) (hl : WordAt d1 (p + 584#64) 8 T) :
    PlacesAt d1 s t f p wp nm i l T := by
  have h1 : tOf s d1 = t := wordAddr_of g.start.1
  have h2 : cloOf s d1 = f := wordAddr_of g.start.2.1
  have h3 : poolOf s d1 = p := by
    unfold poolOf
    rw [h2]
    exact wordAddr_of g.clos.2.2.2.2.1
  have h4 : numOf s d1 = BitVec.ofNat 64 i := by
    unfold numOf
    rw [h2]
    exact wordAddr_of (by rw [toNat_ofNat_lt hi]; exact g.clos.2.2.2.2.2.1)
  have h5 : arrOf s d1 = wp := by
    unfold arrOf
    rw [h3]
    exact wordAddr_of hw
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, g.len.2, hl.2⟩
  · unfold entryOf rowAt
    rw [h5, h4, ← BitVec.ofNat_mul, Nat.mul_comm]
  · unfold nameOf
    rw [h1]
    exact wordAddr_of g.name

/-- **What the creator owes the worker** at its creation. -/
theorem ready_at (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) (F : WorkerFacts Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σa R d) (hiT : i < T) (hT : T < 2 ^ 64)
    (hr : rspOf d = fb m) (hlive : σ1.live = σa.live)
    (hso : SameOutside d.dmem d1 fun q ↦ σa.own q ∨ (d.dmem.get? q).isNone ∨ scratch d Sc q ∨
      InRange (fb m + BitVec.ofNat 64 32) 8 q)
    (hng : NoGift σa σ1 d) (hthr : ∀ q, ThreadMem tb' off sp N q → σa.own q ∨ (d.dmem.get? q).isNone) :
    Worker.Ready 1 N off tb' sp s σ1 d1 := by
  have old := fun {q : BitVec 64} ↦ old_byte (q := q) h hr hso hng hthr
  have hnew : ∀ q, NewAt σ m σa d.dmem q → d1.get? q = d.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q ∧
      ¬ ThreadMem tb' off sp N q := fun q hn ↦ old hn.2.2 hn.2.1 (new_off h hs hn.1).1
  have hblk : ∀ q, InBlks (heldBlks t s f pk nm l) q → d1.get? q = d.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q ∧
      ¬ ThreadMem tb' off sp N q := fun q hq ↦ hnew q (a.turn.blk q hq).1
  have hstd : ∀ q, InStatics (spawnStatics tb) q → d1.get? q = d.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q ∧
      ¬ ThreadMem tb' off sp N q := fun q hq ↦ by
    obtain ⟨-, h2, h3⟩ := turnW_mine h hs (.inr hq)
    exact old (a.turn.fr.off q h3 h2) (frame_own a.turn.fr h2 h3) (hs.stdOff q hq).2
  have hkey : ∀ {q}, InRange (addrOf dtorsKeyLabel + 8#64) 8 q → InStatics (spawnStatics tb) q := fun hq ↦
    ⟨_, std_dtors, in_sub (o := 8) (n := 8) (hs.std _ std_dtors).2.1 (show 8 + 8 ≤ 16 by decide) hq⟩
  have hsplit : ∀ {q}, InWords startTables q → InRange (addrOf dtorsKeyLabel + 8#64) 8 q ∨ InWords startTables.tail q :=
    fun ⟨r, hr', hq⟩ ↦ (List.mem_cons.1 (show r ∈ (addrOf dtorsKeyLabel + 8#64, 8) :: startTables.tail from hr')).imp
      (fun e ↦ by rw [e] at hq; exact hq) fun hr' ↦ ⟨r, hr', hq⟩
  have htab : ∀ q, InWords startTables q → d1.get? q = d.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q ∧
      ¬ ThreadMem tb' off sp N q := fun q hq0 ↦ by
    rcases hsplit hq0 with hq | ⟨r, hr', hq⟩
    · exact hstd q (hkey hq)
    have hro := F.ro r hr'
    have h2 := mapped_inRange hro.2.2.1 hq
    have ho : ¬ σ.own q := fun ho ↦ (hro.2.2.2 q hq).1 (.inl (.inr (.inr (.inl ho))))
    exact old (a.turn.fr.off q ho h2) (frame_own a.turn.fr h2 ho)
      (hro.2.2.2 q hq).2
  have tabNew : ∀ q, InWords startTables q → ¬ (σ.own q ∨ (m.dmem.get? q).isNone) ∧
      ¬ InRange (addrOf dtorsKeyLabel) 8 q := fun q hq0 ↦ by
    rcases hsplit hq0 with hq | ⟨r, hr', hq⟩
    · obtain ⟨-, h2, h3⟩ := turnW_mine h hs (.inr (hkey hq))
      exact ⟨fun hc ↦ hc.elim h3 (not_isNone_of_isSome h2), fun hc ↦ later_off (o := 8) (n := 8) (by decide) (by decide) hc hq⟩
    · exact ⟨fun hc ↦ ((F.ro r hr').2.2.2 q hq).1 (.inl (.inr (.inr hc))),
        fun hc ↦ ((F.ro r hr').2.2.2 q hq).1 (.inr ⟨_, std_dtors, Nat.lt_of_lt_of_le hc (show 8 ≤ 16 by decide)⟩)⟩
  have hmade := a.turn.made
  have pNew : ∀ q, InRange p 640 q → NewAt σ m σa d.dmem q := hmade.pNew
  have wNew : ∀ q, InRange wp (workerBytes * T) q → NewAt σ m σa d.dmem q := hmade.wNew
  -- the places
  have g : Given d1 p t s f pk nm i l := a.given.keep fun q hq ↦ (hblk q hq).1
  have hwA : WordAt d1 (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat :=
    word_blk (o := 576) (n := 640) (by decide) (by decide) (fun q hq ↦ (hnew q (pNew q hq)).1) hmade.workers
  have hwL : WordAt d1 (p + 584#64) 8 T :=
    word_blk (o := 584) (n := 640) (by decide) (by decide) (fun q hq ↦ (hnew q (pNew q hq)).1) hmade.len
  have hi64 : i < 2 ^ 64 := Nat.lt_trans hiT hT
  have hP : PlacesAt d1 s t f p wp nm i l T := .of g hi64 hwA hwL
  -- the blocks
  have bs : (s, 24) ∈ heldBlks t s f pk nm l := by simp [turnBlks]
  have bf : (f, 64) ∈ heldBlks t s f pk nm l := by simp [turnBlks]
  have bt : (t, 48) ∈ heldBlks t s f pk nm l := by simp [turnBlks]
  have bn : (nm, l) ∈ heldBlks t s f pk nm l := by simp [turnBlks]
  have ws : NoWrap s 24 := (a.turn.sized bs).2
  have wf : NoWrap f 64 := (a.turn.sized bf).2
  have wt : NoWrap t 48 := (a.turn.sized bt).2
  have wn : NoWrap nm l := (a.turn.sized bn).2
  have p1 := List.pairwise_cons.1 a.turn.apart
  have p2 := List.pairwise_cons.1 p1.2
  have p4 := List.pairwise_cons.1 (List.pairwise_cons.1 p2.2).2
  have asf : Apart s 24 f 64 := p1.1 (f, 64) (by simp)
  have ast : Apart s 24 t 48 := p1.1 (t, 48) (by simp)
  have asn : Apart s 24 nm l := p1.1 (nm, l) (by simp)
  have aft : Apart f 64 t 48 := p2.1 (t, 48) (by simp)
  have atn : Apart t 48 nm l := p4.1 (nm, l) (by simp)
  have apw : Apart p 640 wp (workerBytes * T) := by
    have hd : σa.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := a.turn.fr.2.2.1.2.1
    refine pair_apart (b := (p, 640)) (b' := (wp, workerBytes * T)) hd
      (a.turn.live.mem_iff.2 (List.mem_append_right _ hmade.pLive))
      (a.turn.live.mem_iff.2 (List.mem_append_right _ hmade.wLive)) fun hc ↦ ?_
    have hc' : 640 = workerBytes * T := congrArg Prod.snd hc
    unfold workerBytes at hc'
    omega
  have wN : NoWrap wp (workerBytes * T) := hmade.wNw
  have inRow : ∀ {q}, InRange (rowAt wp i) 12 q → InRange wp (workerBytes * T) q := fun hq ↦
    worker_in wN hiT (o := 0) (n := 12) (by decide) hq
  have t16 : ∀ {q}, InRange (t + 16#64) 24 q → InRange t 48 q := fun hq ↦ in_sub (o := 16) (n := 24) wt (by decide) hq
  have t8 : ∀ {q}, InRange t 8 q → InRange t 48 q := fun hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have p576 : ∀ {q}, InRange (p + BitVec.ofNat 64 poolWorkers) 16 q → InRange p 640 q := fun hq ↦
    in_sub (o := 576) (n := 16) (N := 640) hmade.pNw (by decide) hq
  have hdt : ∀ {q}, InRange (addrOf dtorsKeyLabel) 8 q → InStatics (spawnStatics tb) q := fun hq ↦
    ⟨_, std_dtors, Nat.lt_of_lt_of_le hq (show 8 ≤ 16 by decide)⟩
  -- the hand
  have hown : ∀ q, (workerHand 1 s d1).own q → InRange s 24 q ∨ InRange (rowAt wp i) 12 q := fun q ⟨b, hb, hq⟩ ↦ by
    change b ∈ [(s, 24), (entryOf s d1, 12)] at hb
    rw [hP.entry] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  have hro : ∀ q, (workerHand 1 s d1).ro q → InRange f 64 q ∨ InRange (t + 16#64) 24 q ∨ InRange nm l q ∨
      InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∨ InWords startTables q := fun q ⟨b, hb, hq⟩ ↦ by
    change b ∈ [(cloOf s d1, 64), (tOf s d1 + 16#64, 24), (nameOf s d1, wordOf d1 (tOf s d1 + 32#64) 8),
      (poolOf s d1 + BitVec.ofNat 64 poolWorkers, 16)] ++ startTables at hb
    rw [hP.clo, hP.thr, hP.name, hP.size, hP.pool] at hb
    rcases List.mem_append.1 hb with hb | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr ⟨b, hb, hq⟩)))
  have hat : ∀ q, (workerHand 1 s d1).atom q → InRange t 8 q ∨ InRange (addrOf dtorsKeyLabel) 8 q := fun q ⟨b, hb, hq⟩ ↦ by
    change b ∈ [(tOf s d1, 8), (addrOf dtorsKeyLabel, 8)] at hb
    rw [hP.thr] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl hq
    · exact .inr hq
  -- which bytes of the hand the run got
  have nb : ∀ {b : Topo.Blk} {q}, b ∈ heldBlks t s f pk nm l → InRange b.1 b.2 q →
      NewAt σ m σa d.dmem q ∧ ¬ InRange p 640 q ∧ ¬ InRange wp (workerBytes * T) q := fun {b q} hb hq ↦ by
    have := a.turn.blk q ⟨b, hb, hq⟩
    exact ⟨this.1, fun hc ↦ this.2 (.inl (.inl hc)), fun hc ↦ this.2 (.inl (.inr (.inl hc)))⟩
  have ownNew : ∀ q, (workerHand 1 s d1).own q → NewAt σ m σa d.dmem q := fun q hq ↦
    (hown q hq).elim (fun hq ↦ (nb bs hq).1) fun hq ↦ wNew q (inRow hq)
  have roNew : ∀ q, (workerHand 1 s d1).ro q → NewAt σ m σa d.dmem q ∨ InWords startTables q := fun q hq ↦ by
    rcases hro q hq with hq | hq | hq | hq | hq
    · exact .inl (nb bf hq).1
    · exact .inl (nb bt (t16 hq)).1
    · exact .inl (nb bn hq).1
    · exact .inl (pNew q (p576 hq))
    · exact .inr hq
  have atNew : ∀ q, (workerHand 1 s d1).atom q → NewAt σ m σa d.dmem q ∨ InStatics (spawnStatics tb) q := fun q hq ↦
    (hat q hq).imp (fun hq ↦ (nb bt (t8 hq)).1) hdt
  -- no slot of the runtime's is among the bytes the run got
  have gotNew : ∀ {q}, σ.own q ∨ (m.dmem.get? q).isNone → GotApart q 1 := fun hn lb hl j hj hq ↦ by
    have hg := got_mine h.rtp hl (inRange_ofNat hj (by omega))
    rw [inRange_one hq] at hg
    exact hn.elim hg.2.1 (not_isNone_of_isSome hg.1)
  have tw : ∀ r ∈ startTables.tail, ∀ {o w y : Nat}, o + w ≤ r.2 → WordAt m.dmem (r.1 + BitVec.ofNat 64 o) w y →
      WordAt d1 (r.1 + BitVec.ofNat 64 o) w y := fun r hr' {o w y} ho hw ↦ hw.of_agree fun j hj ↦ by
    have hnw : r.1.toNat + r.2 ≤ 2 ^ 64 := (F.ro r hr').2.1
    have hq : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
      rw [addr_add]
      exact inRange_ofNat (by omega) (by omega)
    exact (htab _ ⟨r, List.mem_of_mem_tail hr', hq⟩).1.trans (a.turn.ro_keep (F.ro r hr') hq)
  have tw0 : ∀ r ∈ startTables.tail, ∀ {w y : Nat}, w ≤ r.2 → WordAt m.dmem r.1 w y → WordAt d1 r.1 w y :=
    fun r hr' {w y} ho hw ↦ by
      have := tw r hr' (o := 0) (by omega) (wz hw)
      rwa [BitVec.add_zero] at this
  have hslots : ∀ lb ∈ Worker.Start.slots ++ ["pthread_key_create", "pthread_key_delete"],
      (gotAddr lb, 8) ∈ startTables.tail := by
    intro lb hl
    simp only [Worker.Start.slots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [startTables]
  have hrow : WordAt d1 (rowAt wp i + 8#64) 4 3 := by
    rw [show rowAt wp i + 8#64 = onceAddr wp i from addr_add _ _ _]
    rcases hmade.row i hiT with hw | ⟨-, hc, -⟩
    · exact hw.of_agree fun j hj ↦ (hnew _ (wNew _ (worker_in wN hiT (o := workerOnce) (n := 4) (by decide)
        (inRange_ofNat hj (by omega))))).1
    · exact absurd hc (Nat.lt_irrefl i)
  show Worker.ReadyAt (workerHand 1 s d1) (tOf s d1) (cloOf s d1) (poolOf s d1) (numOf s d1) (arrOf s d1) (entryOf s d1)
    (nameOf s d1) (wordOf d1 (tOf s d1 + 32#64) 8) (wordOf d1 (poolOf s d1 + 584#64) 8) N off tb' sp s σ1 d1
  rw [hP.thr, hP.clo, hP.pool, hP.num, hP.arr, hP.entry, hP.name, hP.size, hP.len]
  exact {
    live := by rw [hlive]; exact a.turn.live.mem_iff.2 (List.mem_append_left _ bs)
    vt := g.start.2.2
    clo := ⟨g.clos.1, g.clos.2.2.1, g.clos.2.2.2.1⟩
    count := g.strong
    once := hrow
    num := by rw [toNat_ofNat_lt hi64]; exact hiT
    name := fun _ ↦ g.len1
    shim := tw (addrOf startVtableLabel, 32) (by simp [startTables]) (o := 24) (show 24 + 8 ≤ 32 by decide) F.shim
    handle := tw (addrOf handleVtableLabel, 40) (by simp [startTables]) (o := 32) (show 32 + 8 ≤ 40 by decide) F.handle
    slot := fun lb hl ↦ tw0 _ (hslots lb hl) (Nat.le_refl 8) (F.slot lb hl)
    tls := fun lb hl ↦ by
      have hm : (addrOf lb, 16) ∈ startTables.tail := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [startTables]
      exact tw _ hm (o := 8) (show 8 + 8 ≤ 16 by decide) (F.tls lb hl)
    mem := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact (hnew q (ownNew q hq)).2
      · exact (roNew q hq).elim (fun hq ↦ (hnew q hq).2) fun hq ↦ (htab q hq).2
      · exact (atNew q hq).elim (fun hq ↦ (hnew q hq).2) fun hq ↦ (hstd q hq).2
    thr := fun q hq lb hl j hj hq' ↦ by
      have hg := got_mine h.rtp hl (inRange_ofNat hj (by omega))
      rw [inRange_one hq'] at hg
      exact (hthr q hq).elim (frame_own a.turn.fr hg.1 hg.2.1) (not_isNone_of_isSome (a.turn.fr.off q hg.2.1 hg.1))
    ro := fun q hq ↦ by
      have hn := ownNew q hq
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · rcases hown q hq with h1 | h1
        · rcases hro q hc with h2 | h2 | h2 | h2 | h2
          · exact off_of_apart asf ws wf h2 h1
          · exact off_of_apart ast ws wt (t16 h2) h1
          · exact off_of_apart asn ws wn h2 h1
          · exact (nb bs h1).2.1 (p576 h2)
          · exact (tabNew q h2).1 hn.1
        · rcases hro q hc with h2 | h2 | h2 | h2 | h2
          · exact (nb bf h2).2.2 (inRow h1)
          · exact (nb bt (t16 h2)).2.2 (inRow h1)
          · exact (nb bn h2).2.2 (inRow h1)
          · exact off_of_apart apw hmade.pNw wN (inRow h1) (p576 h2)
          · exact (tabNew q h2).1 hn.1
      · rcases hat q hc with h2 | h2
        · rcases hown q hq with h1 | h1
          · exact off_of_apart ast ws wt (t8 h2) h1
          · exact (nb bt (t8 h2)).2.2 (inRow h1)
        · exact (new_off h hs hn.1).2.2 (hdt h2)
    atom := fun q hq hc ↦ by
      rcases hat q hc with h2 | h2
      · rcases hro q hq with h1 | h1 | h1 | h1 | h1
        · exact off_of_apart aft wf wt (t8 h2) h1
        · exact later_off (o := 16) (n := 24) (by decide) (by decide) h2 h1
        · exact off_of_apart atn wt wn h1 (t8 h2)
        · exact (nb bt (t8 h2)).2.1 (p576 h1)
        · exact (tabNew q h1).1 (nb bt (t8 h2)).1.1
      · rcases roNew q hq with h1 | h1
        · exact (new_off h hs h1.1).2.2 (hdt h2)
        · exact (tabNew q h1).2 h2
    got := fun q hq ↦ by
      rcases hq with hq | hq
      · exact gotNew (ownNew q hq).1
      · rcases hat q hq with h2 | h2
        · exact gotNew (nb bt (t8 h2)).1.1
        · intro lb hl j hj hq'
          rw [← inRange_one hq'] at h2
          exact (hs.std _ std_dtors).2.2 lb hl j hj (Nat.lt_of_lt_of_le h2 (show 8 ≤ 16 by decide))
    slotOff := fun q hq hc ↦ by
      rcases roNew q hq with h1 | h1
      · have hg := got_mine h.rtp (l := "__tls_get_addr") (by simp [runtimeSyms]) hc
        exact h1.1.elim hg.2.1 (not_isNone_of_isSome hg.1)
      · rcases hsplit h1 with h1 | h1
        · obtain ⟨j, hj, rfl⟩ := exists_of_inRange hc
          exact (hs.std _ std_dtors).2.2 _ (by simp [runtimeSyms]) j hj
            (in_sub (o := 8) (n := 8) (hs.std _ std_dtors).2.1 (show 8 + 8 ≤ 16 by decide) h1)
        · exact F.off q h1 hc
    own_apart := apart_of_inRange (by decide) (by decide) ws (row_noWrap wN hiT) fun q h1 h2 ↦ (nb bs h1).2.2 (inRow h2)
    atom_apart := apart_of_inRange (by decide) (by decide) (noWrap8 wt)
      (show NoWrap (addrOf dtorsKeyLabel) 8 by
        have hw : (addrOf dtorsKeyLabel).toNat + 16 ≤ 2 ^ 64 := (hs.std _ std_dtors).2.1
        unfold NoWrap; omega) fun q h1 h2 ↦
        (new_off h hs (nb bt (t8 h1)).1.1).2.2 (hdt h2)
    align := ⟨g.align, F.align⟩
    t_pos := ⟨(a.turn.fr.2.2.1.2.2 (t, 48) (a.turn.live.mem_iff.2 (List.mem_append_left _ bt))).2.2.1, wt⟩
    wrap := ⟨row_noWrap wN hiT, wf, by
        have h2 : NoWrap p 640 := hmade.pNw
        unfold NoWrap at h2 ⊢
        have : (p + 576#64).toNat = p.toNat + 576 := by bv_omega
        omega, wn, fun r hr' ↦ by
          rcases List.mem_cons.1 (show r ∈ (addrOf dtorsKeyLabel + 8#64, 8) :: startTables.tail from hr') with rfl | hr'
          · have hw : (addrOf dtorsKeyLabel).toNat + 16 ≤ 2 ^ 64 := (hs.std _ std_dtors).2.1
            have e : (addrOf dtorsKeyLabel + 8#64).toNat = (addrOf dtorsKeyLabel).toNat + 8 :=
              toNat_add_ofNat _ 8 (by omega)
            unfold NoWrap
            simp only
            omega
          · exact (F.ro r hr').2.1⟩ }

end

#guard_axioms ready_at

end ProverAsm.Runtime.X64.PoolInit
