module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushCall
public import ProverX64V3Clmul.Execute.SegWalk.RowIn

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the push's end

`Push.finish`: the push with table `t` in place as `x` (count `n + 1`), its blocks `x`'s: the rows'
tables in place for `sR` (`RowsAt`, table `t` replaced by `x`), and the handler's `OpStep` from
its entry (`opStep_of_push`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)

public section

/-- **A table where memory agrees** on its 32 bytes at `a` and its blocks. -/
theorem rowTableAt_agree {d d' : DataMem} {a : BitVec 64} {x : RowTable} {t : Nat}
    (h : RowTableAt d a x)
    (hag : ∀ p, (InRange a 32 p ∨ InRegions (x.blocks t) p) → d'.get? p = d.get? p) :
    RowTableAt d' a x := by
  have hhdr : ∀ o < 32, d'.get? (a + BitVec.ofNat 64 o) = d.get? (a + BitVec.ofNat 64 o) :=
    fun o ho ↦ hag _ (.inl (inRange_off0 ho))
  refine { h with
    outer := VecHdrAt.of_agree h.outer fun p hp ↦ ?_
    chunks := fun i hi ↦ VecHdrAt.of_agree (h.chunks i hi) fun p hp ↦ ?_
    count := h.count.of_agree fun i hi ↦ ?_ }
  · unfold InRange at hp
    rw [← base_off a p]
    exact hhdr _ (by omega)
  · have hlen := h.outer.2.2.2
    have hcap : x.outer.cap ≠ 0 := fun h0 ↦ by
      have : x.outer.cap.toNat = 0 := by rw [h0]; rfl
      omega
    have hmem : (x.outer.ptr, 24 * x.outer.cap.toNat) ∈ x.blocks t := by
      simp only [RowTable.blocks, VecHdr.block, hcap, ↓reduceIte, List.mem_append,
        List.mem_singleton, true_or]
    exact hag p (.inr ⟨_, hmem, inRange_sub (o := 24 * i) (N := 24) (by omega) hp⟩)
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact hhdr _ (by omega)

variable [Host] {r : DC} {b : PB} {σc : RtState} {d : MachineData}

namespace DC

omit [Host] in
theorem mem_rb {y : Region} : y ∈ rowBlocks r.c.rs ↔ y ∈ r.oth ∨ y ∈ r.ob :=
  (rowBlocks_perm r.c.rs r.Tok.ht).mem_iff.trans List.mem_append

omit [Host] in
theorem mem_rb' {x : RowTable} {y : Region} :
    y ∈ rowBlocks (Function.update r.c.rs r.t x) ↔ y ∈ r.oth ∨ y ∈ x.blocks r.t := by
  have := rowBlocks_perm (Function.update r.c.rs r.t x) r.Tok.ht
  rw [othersOf_update, Function.update_self] at this
  exact this.mem_iff.trans List.mem_append

/-- **A byte of table `u ≠ t`'s 32 frame bytes**: a frame byte, none of the push's writes. -/
theorem frame_u (P : r.Loc) {u : Nat} (hu : u < 6) (hne : u ≠ r.t) {p : BitVec 64}
    (hp : InRange (r.c.R + BitVec.ofNat 64 (rowsOff u)) 32 p) :
    InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ r.PW p := by
  have hle := rowsOff_le u hu
  have hlt := rowsOff_le r.t r.Tok.ht
  have hc8 : rowsOff u + 8 ≥ 8 := by omega
  have hu' := FrameAddress.frame_sub P.hf (j := rowsOff u + 8) (n := 32) hc8
    (by unfold frameRegBytes; omega) (by decide)
  have ht' := FrameAddress.frame_sub P.hf (j := rowsOff r.t + 8) (n := 32) (by omega)
    (by unfold frameRegBytes; omega) (by decide)
  rw [Nat.add_sub_cancel] at hu' ht'
  simp only [show r.ctx.R = r.c.R from rfl] at hu' ht'
  obtain ⟨h8, -, htop⟩ := RC.frame_nums P
  have hpn := (ProverX64V3Clmul.Runtime.inRange_iff hu'.1).1 hp
  rw [hu'.2.1] at hpn
  refine ⟨hu'.2.2 p hp, ?_⟩
  rintro (hs | hs)
  · have hT := P.on.rt.1.1
    rw [P.mid.rsp] at hT
    unfold scratchRet at hs
    rw [P.mid.rsp] at hs
    have := ((FrameAddress.window_iff (p := p) (S := r.c.S) (by omega) (by omega)).1).1 hs
    omega
  · exact hs.2 u hu hne hp

namespace Push

/-- **The live blocks at the push's end**: table `t`'s blocks `x`'s. -/
theorem liveSwap (P : r.Loc) (hb : r.BaseOk b) {x : RowTable} (H : r.Push b σc (x.blocks r.t) d) :
    LiveSwap b.σ1 σc (rowBlocks r.c.rs) (rowBlocks (Function.update r.c.rs r.t x)) := fun y ↦ by
  obtain ⟨RA, -⟩ := hb.rows P
  rw [H.live y, mem_rb, mem_rb']
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · by_cases ho : y ∈ r.oth
      · exact .inr (.inl ho)
      · exact .inl ⟨h1, fun h ↦ h.elim ho h2⟩
    · exact .inr (.inr h)
  · rintro (⟨h1, h2⟩ | h | h)
    · exact .inl ⟨h1, fun h ↦ h2 (.inr h)⟩
    · exact .inl ⟨(RA.live y (oth_rows h)).1, oth_not_ob P h⟩
    · exact .inr h

/-- **The rows' tables at the push's end**: table `t` in place as `x`, the count `n + 1`, its
blocks the push's; the rows' tables in place for `sR` (`RowsAt`, table `t` replaced by `x`). -/
theorem rows (P : r.Loc) (hb : r.BaseOk b) {x : RowTable} (H : r.Push b σc (x.blocks r.t) d)
    (hT : RowTableAt d.dmem r.tA x) (hcnt : x.count = r.s.seg.rows r.t + 1) :
    RowsAt σc d.dmem r.c.R r.sR.seg (Function.update r.c.rs r.t x) := by
  obtain ⟨RA, -⟩ := hb.rows P
  have F := hb.frameOk P
  have hla := H.liveApart
  have hdj := oth_disj P
  have hls := H.liveSwap P hb
  have hlive' : ∀ y ∈ rowBlocks (Function.update r.c.rs r.t x), y ∈ σc.live :=
    fun y hy ↦ (hls y).2 (.inr hy)
  -- A block of `x` apart from the frame.
  have hfr : ∀ y ∈ x.blocks r.t, Apart y.1 y.2 (frameReg r.c.R).1 (frameReg r.c.R).2 := by
    intro y hy
    rcases H.handed y hy with h | h
    · exact P.rows.frame y (mem_ob h)
    · refine apart_of_bytes (H.blk hy).2.1 P.fr.noWrap (H.pos y hy) (by unfold frameReg frameRegBytes; omega)
        fun p hp hq ↦ ?_
      rcases (handed_byte h hp).1 with h1 | h1 | ⟨z, hz, hin⟩
      · exact F.notOwned p ⟨_, List.mem_singleton_self _, hq⟩ h1
      · exact not_isNone_of_isSome (mapped_byte F.mapped hq) h1
      · exact BaseOk.rb_not_frame P (mem_ob hz) hin hq
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun y hy ↦ ⟨hlive' y hy, (hla.2.2 y (hlive' y hy)).1,
    (hla.2.2 y (hlive' y hy)).2.1⟩, ?_, fun y hy ↦ ?_⟩
  · -- the tables
    by_cases hut : u = r.t
    · subst hut; rw [Function.update_self]; exact hT
    · rw [Function.update_of_ne hut]
      refine rowTableAt_agree (t := u) (RA.tables u hu) fun p hp ↦ H.frame.2.2.2.1 p fun hc ↦ ?_
      rcases hp with hp | ⟨y, hy, hin⟩
      · obtain ⟨hf, hpw⟩ := frame_u P hu hut hp
        rcases hc with h | (h | ⟨z, hz, hin⟩) | ⟨z, hz, hin⟩ | h
        · exact F.notOwned p ⟨_, List.mem_singleton_self _, hf⟩ h
        · exact hpw h
        · exact BaseOk.rb_not_frame P (mem_ob hz) hin hf
        · exact BaseOk.rb_not_frame P (mem_ob hz) hin hf
        · exact not_isNone_of_isSome (mapped_byte F.mapped hf) h
      · have hyo : y ∈ r.oth := mem_othersOf.2 ⟨u, hu, hut, hy⟩
        have hyr := oth_rows hyo
        have hnot : ¬ InRegions r.ob p := fun ⟨z, hz, hin'⟩ ↦
          not_inRange_of_apart' (RA.live y hyr).2.2 (RA.live z (mem_ob hz)).2.2
            ((List.pairwise_append.1 hdj.2).2.2 y hyo z hz) hin hin'
        rcases hc with h | (h | h) | h | h
        · exact not_own_of_live (hb.on P).rt.2.2.1 (RA.live y hyr).1 hin h
        · rcases h with h | h
          · exact BaseOk.rb_not_scratch P hyr hin h
          · exact BaseOk.rb_not_frame P hyr hin h.1
        · exact hnot h
        · exact hnot h
        · exact not_isNone_of_isSome (mapped_byte (RA.live y hyr).2.1 hin) h
  · -- the counts
    by_cases hut : u = r.t
    · subst hut
      rw [Function.update_self, hcnt, r.sR_sZ]
      simp [ProverAsm.Model.Segments.setAt, r.sZ_rows]
    · rw [Function.update_of_ne hut, RA.counts u hu, r.sR_sZ]
      simp [ProverAsm.Model.Segments.setAt, hut]
  · -- apart
    have hp' : (rowBlocks (Function.update r.c.rs r.t x)).Perm (r.oth ++ x.blocks r.t) := by
      have := rowBlocks_perm (Function.update r.c.rs r.t x) r.Tok.ht
      rwa [othersOf_update, Function.update_self] at this
    exact ⟨fun y hy ↦ H.disj.1 y (hp'.mem_iff.1 hy),
      hp'.symm.pairwise H.disj.2 fun h ↦ Hints.apart_symm h⟩
  · -- apart from the frame
    rcases mem_rb'.1 hy with h | h
    · exact P.rows.frame y (oth_rows h)
    · exact hfr y h

/-- **The push's end**: the rows' tables (`rows`), and the handler's `OpStep` from its entry. -/
theorem finish (P : r.Pre) (hb : r.BaseOk b) {x : RowTable} (H : r.Push b σc (x.blocks r.t) d)
    (hT : RowTableAt d.dmem r.tA x) (hcnt : x.count = r.s.seg.rows r.t + 1) :
    RowsAt σc d.dmem r.c.R r.sR.seg (Function.update r.c.rs r.t x) ∧
      OpStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
        r.c.tb r.c.W (rowBlocks r.c.rs) σc b.h1 r.sR b.tb1
        (rowBlocks (Function.update r.c.rs r.t x)) r.c.m0 d := by
  obtain ⟨RA, RO⟩ := hb.rows P
  have hls := H.liveSwap P hb
  refine ⟨H.rows P hb hT hcnt, ?_⟩
  · -- the handler's step
    have hs0 : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n
        r.c.gh r.c.tb r.c.W b.σ1 b.h1 r.sZ b.tb1 r.c.m0 b.m1 :=
      (SegStep.trans P.entry.2.1 P.entry.2.2 P.step hb.seg.step P.own
        fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [P.mid.rsp, ← P.entry.1]; exact h1) h2).mono
        fun p hp ↦ hp.elim id fun h ↦ h.elim
          (fun h ↦ .inl (by unfold scratchRet at h ⊢; rw [P.mid.rsp] at h; rw [P.entry.1]; exact h))
          fun h ↦ .inr h.1
    refine opStep_of_push P.entry.2.1 P.entry.2.2 hs0 (by rw [hb.rsp, P.entry.1])
      (H.frame.mono (fun p hp ↦ ?_) fun p ⟨z, hz, hin⟩ ↦ ⟨z, mem_ob hz, hin⟩) H.kept
      (by rw [r.sR_sZ]; exact held_rows (H.held P hb) _) (by rw [r.sR_sZ]) hls
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy hyt ↦ ?_) (fun y hy z hz ↦ ?_) H.hole
    · rcases hp with (h | h) | ⟨z, hz, hin⟩
      · refine .inl (.inl ?_)
        unfold scratchRet at h ⊢; rw [P.mid.rsp] at h; rw [P.entry.1]; exact h
      · exact .inl (.inr h.1)
      · exact .inr ⟨z, mem_ob hz, hin⟩
    · rcases mem_rb'.1 hy with h | h
      · exact .inl (mem_rb.2 (.inl h))
      · rcases H.handed y h with h | hd
        · exact .inl (mem_rb.2 (.inr h))
        · exact .inr ⟨hd.1, hd.2.1, fun i hi ↦ ⟨(hd.2.2 i hi).1.imp_right
            (·.imp_right fun ⟨z, hz, hin⟩ ↦ ⟨z, mem_ob hz, hin⟩), (hd.2.2 i hi).2⟩⟩
    · have hpos := rb_pos hy
      refine ⟨(P.op.rows.live y hy).1, fun hyh ↦ ?_, hpos⟩
      have := apart_self_pos (P.op.rowsSeg y hy y (mem_segRegions hyh))
      omega
    · -- a row block is no new block of `TABLE`
      have hpos := rb_pos hy
      have hin : InRange y.1 y.2 y.1 := by
        have := inRange_off0 (b := y.1) (n := y.2) hpos
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      obtain ⟨-, hm, hnw⟩ := P.op.rows.live y hy
      rcases (handed_byte (hs0.tableHanded y hyt) hin).1 with h | h | ⟨z, hz, hz'⟩
      · exact not_own_of_live P.entry.2.1 (P.op.rows.live y hy).1 hin h
      · exact not_isNone_of_isSome (mapped_byte hm hin) h
      · exact not_inRange_of_apart' hnw (P.op.on.held.disj.1 z (mem_segRegions hz))
          (P.op.rowsSeg y hy z (mem_segRegions hz)) hin hz'
    · -- the new rows' blocks apart from the machine's and `TABLE`'s: old ones (`RowsOff`), or
      -- handed out of the runtime's memory, unmapped memory or table `t`'s old blocks
      have old : ∀ y ∈ rowBlocks r.c.rs, Apart y.1 y.2 z.1 z.2 := fun y hy ↦ by
        rcases List.mem_append.1 hz with hz | hz
        · exact RO.seg y hy z (mem_segRegions hz)
        · obtain ⟨-, x', hx', hzx⟩ := mem_tableNew hz
          exact (RO.table y hy).2 x' hx' z hzx
      rcases mem_rb'.1 hy with h | h
      · exact old y (oth_rows h)
      · rcases H.handed y h with h' | hd
        · exact old y (mem_ob h')
        · exact (hb.on P).held.apart_fresh (hb.on P).rt.2.2.1
            (fun q hq ↦ (RA.live q (mem_ob hq)).2.2) hz (fun q hq ↦ apart_symm (old q (mem_ob hq)))
            (H.blk h).2.1 (H.pos y h) fun p hp ↦ (handed_byte hd hp).1

/-- **The new rows' blocks apart from `TABLE`'s blocks at the piece's entry**, built from `tb0`:
old ones by `RowsOff`, handed ones as they were the runtime's, unmapped, or table `t`'s. -/
theorem tableApart (P : r.Loc) (hb : r.BaseOk b) {x : RowTable} (H : r.Push b σc (x.blocks r.t) d)
    (tb0 : Option GPowHdr) :
    ∀ y ∈ rowBlocks (Function.update r.c.rs r.t x), ∀ z ∈ tableNew tb0 r.tb,
      Apart y.1 y.2 z.1 z.2 := by
  intro y hy z hz
  obtain ⟨RA, RO⟩ := hb.rows P
  obtain ⟨-, x', hx', hzx⟩ := mem_tableNew hz
  have hx1 : b.tb1 = some x' := hb.seg.step.table (by rw [hx']; rfl) ▸ hx'
  have hz1 : z ∈ b.h1.blocks ++ tableNew none b.tb1 :=
    List.mem_append_right _ (by rw [hx1]; exact hzx)
  have old : ∀ y ∈ rowBlocks r.c.rs, Apart y.1 y.2 z.1 z.2 := fun y hy ↦
    (RO.table y hy).2 x' hx1 z hzx
  rcases mem_rb'.1 hy with h | h
  · exact old y (oth_rows h)
  · rcases H.handed y h with h' | hd
    · exact old y (mem_ob h')
    · exact (hb.on P).held.apart_fresh (hb.on P).rt.2.2.1
        (fun q hq ↦ (RA.live q (mem_ob hq)).2.2) hz1 (fun q hq ↦ apart_symm (old q (mem_ob hq)))
        (H.blk h).2.1 (H.pos y h) fun p hp ↦ (handed_byte hd hp).1

/-- **The push's end from the piece's entry**: the rows' tables (`rows`), and the `OpStep` from the
piece's entry `r.m` (its runtime, tables and machine), writing the callees' stack and the frame. A
handler that reached the piece by its own steps (`KECCAK`'s `keccak_steps` push) composes it with
them. -/
theorem finishL (P : r.Loc) (hb : r.BaseOk b) {x : RowTable} (H : r.Push b σc (x.blocks r.t) d)
    (hT : RowTableAt d.dmem r.tA x) (hcnt : x.count = r.s.seg.rows r.t + 1) :
    RowsAt σc d.dmem r.c.R r.sR.seg (Function.update r.c.rs r.t x) ∧
      OpStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
        (fun p ↦ scratchRet r.m (r.c.S + 8) p ∨ InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
        (rowBlocks r.c.rs) σc b.h1 r.sR b.tb1 (rowBlocks (Function.update r.c.rs r.t x)) r.m d := by
  obtain ⟨RA, RO⟩ := hb.rows P
  have hls := H.liveSwap P hb
  refine ⟨H.rows P hb hT hcnt, ?_⟩
  have hs0 := hb.seg.step.mono fun p hp ↦ hp.imp id (·.1)
  refine opStep_of_push P.on.rt.2.2.1 P.on.held.live hs0 (by rw [hb.rsp, P.mid.rsp])
    (H.frame.mono (fun p hp ↦ ?_) fun p ⟨z, hz, hin⟩ ↦ ⟨z, mem_ob hz, hin⟩) H.kept
    (by rw [r.sR_sZ]; exact held_rows (H.held P hb) _) (by rw [r.sR_sZ]) hls
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy hyt ↦ ?_) (fun y hy z hz ↦ ?_) H.hole
  · rcases hp with (h | h) | ⟨z, hz, hin⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h.1)
    · exact .inr ⟨z, mem_ob hz, hin⟩
  · rcases mem_rb'.1 hy with h | h
    · exact .inl (mem_rb.2 (.inl h))
    · rcases H.handed y h with h | hd
      · exact .inl (mem_rb.2 (.inr h))
      · exact .inr ⟨hd.1, hd.2.1, fun i hi ↦ ⟨(hd.2.2 i hi).1.imp_right
          (·.imp_right fun ⟨z, hz, hin⟩ ↦ ⟨z, mem_ob hz, hin⟩), (hd.2.2 i hi).2⟩⟩
  · have hpos := rb_pos hy
    refine ⟨(P.rows.live y hy).1, fun hyh ↦ ?_, hpos⟩
    have := apart_self_pos (P.off.seg y hy y (mem_segRegions hyh))
    omega
  · -- a row block is no new block of `TABLE`
    have hpos := rb_pos hy
    have hin : InRange y.1 y.2 y.1 := by
      have := inRange_off0 (b := y.1) (n := y.2) hpos
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    obtain ⟨-, hm, hnw⟩ := P.rows.live y hy
    rcases (handed_byte (hs0.tableHanded y hyt) hin).1 with h | h | ⟨z, hz, hz'⟩
    · exact not_own_of_live P.on.rt.2.2.1 (P.rows.live y hy).1 hin h
    · exact not_isNone_of_isSome (mapped_byte hm hin) h
    · exact not_inRange_of_apart' hnw (P.on.held.disj.1 z (mem_segRegions hz))
        (P.off.seg y hy z (mem_segRegions hz)) hin hz'
  · -- the new rows' blocks apart from the machine's and `TABLE`'s
    have old : ∀ y ∈ rowBlocks r.c.rs, Apart y.1 y.2 z.1 z.2 := fun y hy ↦ by
      rcases List.mem_append.1 hz with hz | hz
      · exact RO.seg y hy z (mem_segRegions hz)
      · obtain ⟨-, x', hx', hzx⟩ := mem_tableNew hz
        exact (RO.table y hy).2 x' hx' z hzx
    rcases mem_rb'.1 hy with h | h
    · exact old y (oth_rows h)
    · rcases H.handed y h with h' | hd
      · exact old y (mem_ob h')
      · exact (hb.on P).held.apart_fresh (hb.on P).rt.2.2.1
          (fun q hq ↦ (RA.live q (mem_ob hq)).2.2) hz (fun q hq ↦ apart_symm (old q (mem_ob hq)))
          (H.blk h).2.1 (H.pos y h) fun p hp ↦ (handed_byte hd hp).1

end Push

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
