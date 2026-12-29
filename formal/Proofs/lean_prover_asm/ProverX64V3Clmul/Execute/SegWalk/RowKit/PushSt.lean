module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Push0
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frames
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the push's state

After the drain the leaf clears `nbump`; from that machine `m1` (`PB`, `BaseOk`: on its segment as
`sZ`, RSP `R`) the code pushes the row onto table `t` (`xT` at the entry, its 32 frame bytes at
`tA`, its blocks `ob`). The push writes only the callees' stack, the table's frame bytes and the
table's blocks; `malloc` and `grow_one<Vec<Drow>>` hand out blocks and take back the old chunks'
`Vec`. `Push b σc nb d`: from `m1` to `d` a `Frame` with those writes, giving back only `ob`; the
table's blocks swapped for `nb` (`LiveSwap`), each new one handed out; `nb` apart from the other
tables' blocks (`oth`).

- `Push.own`, `Push.byte`: a byte the runtime owns, or of a block of `nb`, is the callees' outer
  memory or was unmapped at the piece's entry;
- `Push.held`: the machine still on its segment as `sZ`;
- `Push.rtPre`: a call's runtime precondition;
- `Push.init`, `Push.write`, `Push.call`: the push at `m1`, after own writes, after a call into
  the runtime.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- The blocks of the tables but `t`. -/
def othersOf (rs : Nat → RowTable) (t : Nat) : List Region :=
  (List.range 6).flatMap fun u ↦ if u = t then [] else (rs u).blocks u

/-- The drain's end, `nbump` cleared. -/
structure PB where
  σ1 : RtState
  h1 : SegHdrs
  tb1 : Option GPowHdr
  m1 : MachineData

namespace DC

variable (r : DC)

/-- The drain's end with `nbump` cleared, the rows' counts as at the entry. -/
def sZ : SegMem GPow := { r.D r.P0.size with seg.nbump := 0 }

/-- Table `t` at the entry. -/
abbrev xT : RowTable := r.c.rs r.t

/-- Table `t`'s 32 bytes in the frame. -/
abbrev tA : BitVec 64 := r.c.R + BitVec.ofNat 64 (rowsOff r.t)

/-- Table `t`'s blocks at the entry. -/
abbrev ob : List Region := r.xT.blocks r.t

/-- The other tables' blocks. -/
abbrev oth : List Region := othersOf r.c.rs r.t

/-- The chunks' blocks. -/
def cB (cs : List (VecHdr × Nat)) : List Region :=
  (cs.map Prod.fst).flatMap fun ch ↦ ch.block (rowBytes r.t)

/-- The table's rows at the drain's end. -/
abbrev nR : Nat := r.s.seg.rows r.t

/-- The table's chunks' blocks at the drain's end. -/
abbrev cBk : List Region := r.xT.chunks.flatMap fun ch ↦ ch.1.block (rowBytes r.t)

/-- **The new row's slot in an old chunk**: row `nR` of the table's last chunk, if it has room. -/
def Slot (p : BitVec 64) : Prop :=
  r.nR % chunkRows ≠ 0 ∧ InRange (rowAt r.xT r.t r.nR) (rowBytes r.t) p

/-- **The frame's bytes the push writes**: the return slot below `R`, table `t`'s 32 bytes, a new
chunk's header staged at `1536(%rsp)` (`KECCAK`'s). -/
def PushFr (p : BitVec 64) : Prop :=
  InRange (r.c.R - 8#64) 8 p ∨ InRange r.tA 32 p ∨ InRange (r.c.R + BitVec.ofNat 64 1536) 24 p

variable [Kraken.Labels]

/-- **The push's own writes**: the callees' stack, the frame's bytes but the other tables' (table
`t`'s, a new chunk's header `push_mut` reads, the row's bytes staged for its copy). -/
def PW (p : BitVec 64) : Prop :=
  scratchRet r.m (r.c.S + 8) p ∨ (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧
    ∀ u < 6, u ≠ r.t → ¬ InRange (r.c.R + BitVec.ofNat 64 (rowsOff u)) 32 p)

/-- **The drain's end**: the machine on its segment as `sZ`, RSP `R`, the direction flag clear; the
row's bytes the table stages in the frame there (`DT.stg`) the entry's. -/
structure BaseOk (b : PB) : Prop where
  seg : r.Seg b.σ1 b.h1 r.sZ b.tb1 b.m1
  rsp : rspOf b.m1 = r.c.R
  df : b.m1.df = false
  stage : ∀ s ∈ r.T.stg, ∀ i < s.2.2, b.m1.dmem.get? (r.c.R + BitVec.ofNat 64 (s.1 + i)) =
    r.m.dmem.get? (r.c.R + BitVec.ofNat 64 (s.2.1 + i))

/-- **The push from `b.m1` to `d`**, the runtime at `σc`, table `t`'s blocks now `nb`. -/
structure Push (b : PB) (σc : RtState) (nb : List Region) (d : MachineData) : Prop where
  frame : Frame r.c.rt b.σ1 σc (fun p ↦ r.PW p ∨ InRegions r.ob p) (InRegions r.ob) b.m1 d
  /-- No byte is lost since the drain's end: true of a claim's run (`RunCfg.Full`). -/
  kept : Kept b.m1.dmem d.dmem
  live : LiveSwap b.σ1 σc r.ob nb
  handed : ∀ y ∈ nb, y ∈ r.ob ∨ Handed (r.c.S + 8) b.σ1 σc (InRegions r.ob) b.m1 d y.1 y.2
  disj : Disjoint (r.oth ++ nb)
  pos : ∀ y ∈ nb, 0 < y.2
  /-- The hole left alone: own writes to mapped bytes, each runtime call's post. -/
  hole : HoleKept b.m1 d
  /-- The old chunks stay the table's, their bytes kept but the new row's slot (`Slot`). -/
  chunks : ∀ y ∈ r.cBk, y ∈ nb
  old : ∀ p, InRegions r.cBk p → ¬ r.Slot p → d.dmem.get? p = b.m1.dmem.get? p
  /-- The frame's bytes the push does not write (`PushFr`) kept. -/
  fr : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p → ¬ r.PushFr p →
    d.dmem.get? p = b.m1.dmem.get? p

end DC

end

/-! ## Lists of blocks -/

public section

/-- The six tables' frame bytes are 32 apart. -/
theorem rowsOff_sep : ∀ u < 6, ∀ v < 6, u ≠ v →
    rowsOff u + 32 ≤ rowsOff v ∨ rowsOff v + 32 ≤ rowsOff u := by decide

theorem rowsOff_le : ∀ u < 6, 1152 ≤ rowsOff u ∧ rowsOff u ≤ 1424 := by decide


theorem mem_othersOf {rs : Nat → RowTable} {t : Nat} {y : Region} :
    y ∈ othersOf rs t ↔ ∃ u < 6, u ≠ t ∧ y ∈ (rs u).blocks u := by
  simp only [othersOf, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u, hu, hy⟩
    by_cases h : u = t
    · simp [h] at hy
    · exact ⟨u, hu, h, by simpa [h] using hy⟩
  · rintro ⟨u, hu, hne, hy⟩
    exact ⟨u, hu, by simpa [hne] using hy⟩

/-- A list's `flatMap`, one member's part moved to the end. -/
theorem perm_flatMap_last {f : Nat → List Region} {t : Nat} :
    ∀ {l : List Nat}, l.Nodup → t ∈ l →
      (l.flatMap f).Perm ((l.flatMap fun u ↦ if u = t then [] else f u) ++ f t)
  | [], _, h => absurd h List.not_mem_nil
  | u :: l, hnd, ht => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    by_cases hu : u = t
    · subst hu
      have e : l.flatMap f = l.flatMap fun v ↦ if v = u then [] else f v :=
        List.flatMap_congr fun v hv ↦ by
          have : v ≠ u := fun h ↦ hnd.1 (h ▸ hv)
          simp [this]
      simp only [↓reduceIte, List.nil_append]
      rw [e]
      exact List.perm_append_comm
    · simp only [hu, ↓reduceIte, List.append_assoc]
      exact (perm_flatMap_last hnd.2 ((List.mem_cons.1 ht).resolve_left (Ne.symm hu))).append_left _

/-- **The rows' blocks**: the other tables', then table `t`'s. -/
theorem rowBlocks_perm (rs : Nat → RowTable) {t : Nat} (ht : t < 6) :
    (rowBlocks rs).Perm (othersOf rs t ++ (rs t).blocks t) :=
  perm_flatMap_last (List.nodup_range) (List.mem_range.2 ht)

/-- The other tables' blocks do not change with table `t`. -/
theorem othersOf_update (rs : Nat → RowTable) (t : Nat) (x : RowTable) :
    othersOf (Function.update rs t x) t = othersOf rs t := by
  unfold othersOf
  refine List.flatMap_congr fun u _ ↦ ?_
  by_cases h : u = t
  · simp [h]
  · simp [h]

/-- A pairwise apart list of non-empty regions has no duplicate. -/
theorem nodup_of_disj {l : List Region} (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hpos : ∀ y ∈ l, 0 < y.2) : l.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab he ↦ ?_) hl
  subst he
  have := apart_self_pos hab
  have := hpos a ha
  omega

end

/-! ## The drain's end -/

public section

variable [Host] {k : Nat} {r : DC}

namespace DC

omit [Host] in
theorem sZ_rows : r.sZ.seg.rows = r.s.seg.rows := r.rowsD

omit [Host] in
/-- The machine after `row(t)`, `sZ` with the table's count raised. -/
theorem sR_sZ : r.sR = { r.sZ with
    seg.rows := ProverAsm.Model.Segments.setAt r.sZ.seg.rows r.t (r.sZ.seg.rows r.t + 1) } :=
  r.sR_drained

omit [Host] in
/-- A block of table `t` at the entry is a row block. -/
theorem mem_ob {y : Region} (hy : y ∈ r.ob) : y ∈ rowBlocks r.c.rs := mem_rowBlocks r.Tok.ht hy

omit [Host] in
/-- The rows' blocks at the entry are pairwise apart and non-empty. -/
theorem rb_pos {y : Region} (hy : y ∈ rowBlocks r.c.rs) : 0 < y.2 := by
  obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 hy
  unfold RowTable.blocks at hu
  rcases List.mem_append.1 hu with hu | hu
  · unfold VecHdr.block at hu
    split at hu
    · cases hu
    · next hc =>
      rw [List.mem_singleton.1 hu]
      have : (r.c.rs u).outer.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq h0)
      dsimp only; omega
  · obtain ⟨ch, -, hc⟩ := List.mem_flatMap.1 hu
    unfold VecHdr.block at hc
    split at hc
    · cases hc
    · next hc0 =>
      rw [List.mem_singleton.1 hc]
      have : ch.1.cap.toNat ≠ 0 := fun h0 ↦ hc0 (BitVec.eq_of_toNat_eq h0)
      have : 0 < rowBytes u := by unfold rowBytes; split <;> omega
      dsimp only
      exact Nat.mul_pos this (by omega)

/-- **The other tables' and table `t`'s blocks, apart.** -/
theorem oth_disj (P : r.Loc) : Disjoint (r.oth ++ r.ob) :=
  ⟨fun y hy ↦ P.rows.disj.1 y ((rowBlocks_perm r.c.rs r.Tok.ht).mem_iff.2 hy),
    ((rowBlocks_perm r.c.rs r.Tok.ht).pairwise P.rows.disj.2 fun h ↦ Hints.apart_symm h)⟩

omit [Host] in
theorem oth_rows {y : Region} (hy : y ∈ r.oth) : y ∈ rowBlocks r.c.rs :=
  (rowBlocks_perm r.c.rs r.Tok.ht).mem_iff.2 (List.mem_append_left _ hy)

/-- A block of another table is none of table `t`'s. -/
theorem oth_not_ob (P : r.Loc) {y : Region} (hy : y ∈ r.oth) : y ∉ r.ob := fun hy' ↦ by
  have := apart_self_pos (List.pairwise_append.1 (oth_disj P).2 |>.2.2 y hy y hy')
  have := rb_pos (oth_rows hy)
  omega

variable {b : PB}

namespace BaseOk

theorem on (P : r.Loc) (hb : r.BaseOk b) :
    SegOn r.c.rt (r.c.S + 8) b.σ1 r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 b.m1 :=
  RC.Seg.on P hb.seg hb.rsp hb.df

theorem frameOk (P : r.Loc) (hb : r.BaseOk b) :
    FrameOk b.σ1 b.m1.dmem r.c.R r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 :=
  (RC.Seg.frameOk P hb.seg).1

theorem rows (P : r.Loc) (hb : r.BaseOk b) :
    RowsAt b.σ1 b.m1.dmem r.c.R r.sZ.seg r.c.rs ∧ RowsOff r.c b.h1 r.sZ b.tb1 :=
  RC.Seg.rows P hb.seg r.sZ_rows

theorem kept (hb : r.BaseOk b) : Kept r.m.dmem b.m1.dmem := hb.seg.kept

/-- What the runtime owns at the drain's end is the callees' outer memory or was unmapped. -/
theorem own (hb : r.BaseOk b) {p : BitVec 64} (hp : b.σ1.own p) : r.O p ∨ Unm r.m p :=
  hb.seg.own_out hp

theorem scratch_eq (P : r.Loc) (hb : r.BaseOk b) {p : BitVec 64} :
    scratchRet r.m (r.c.S + 8) p ↔ scratchRet b.m1 (r.c.S + 8) p := by
  unfold scratchRet; rw [hb.rsp, P.mid.rsp]

/-- A row block is no byte of the callees' stack. -/
theorem rb_not_scratch (P : r.Loc) {y : Region} (hy : y ∈ rowBlocks r.c.rs) {p : BitVec 64}
    (hp : InRange y.1 y.2 p) : ¬ scratchRet r.m (r.c.S + 8) p := fun h ↦ by
  have hstkNW : NoWrap (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) :=
    stack_noWrap P.on.rt.1
  have hap : Apart y.1 y.2 (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) := by
    have e : rspOf r.m - BitVec.ofNat 64 (r.c.S + 8) = r.c.R - 8#64 - BitVec.ofNat 64 r.c.S := by
      rw [P.mid.rsp, BitVec.ofNat_add]; ring
    rw [e]
    exact P.off.stack y hy
  exact not_inRange_of_apart' (P.rows.live y hy).2.2 hstkNW hap hp h

/-- A row block is no byte of the frame. -/
theorem rb_not_frame (P : r.Loc) {y : Region} (hy : y ∈ rowBlocks r.c.rs) {p : BitVec 64}
    (hp : InRange y.1 y.2 p) : ¬ InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p :=
  not_inRange_of_apart' (P.rows.live y hy).2.2 P.fr.noWrap (P.rows.frame y hy) hp

/-- Table `t`'s frame bytes are frame bytes. -/
theorem tA_frame (P : r.Loc) {p : BitVec 64} (hp : InRange r.tA 32 p) :
    InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p := by
  have hk : rowsOff r.t ≤ 1424 := (show ∀ u < 6, rowsOff u ≤ 1424 by decide) _ r.Tok.ht
  have h := FrameAddress.frame_sub P.hf (j := rowsOff r.t + 8) (n := 32) (by omega)
    (by unfold frameRegBytes; omega) (by decide)
  rw [Nat.add_sub_cancel] at h
  exact h.2.2 p hp

/-- **A byte of the push's own writes** is not the runtime's at the drain's end, data memory
there, no row block's and no GOT slot's. -/
theorem pw (P : r.Loc) (hb : r.BaseOk b) {p : BitVec 64} (hp : r.PW p) :
    ¬ b.σ1.own p ∧ (b.m1.dmem.get? p).isSome ∧ ¬ InRegions (rowBlocks r.c.rs) p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  have O := hb.on P
  rcases hp with hp | hp
  · rw [hb.scratch_eq P] at hp
    exact ⟨O.rt.2.2.2.1 p hp, mapped_byte O.rt.1.2.2 hp, fun ⟨y, hy, hin⟩ ↦ rb_not_scratch P hy hin
      ((hb.scratch_eq P).2 hp), fun l hl i hi he ↦ O.rt.2.2.2.2.2 l hl i hi (he ▸ hp)⟩
  · have hf := hp.1
    have F := hb.frameOk P
    refine ⟨F.notOwned p ⟨_, List.mem_singleton_self _, hf⟩, mapped_byte F.mapped hf,
      fun ⟨y, hy, hin⟩ ↦ rb_not_frame P hy hin hf, fun l hl i hi he ↦ F.got l hl i hi (he ▸ hf)⟩

/-- **A byte of the machine's footprint is no row block's.** -/
theorem foot_not_rb (P : r.Loc) (hb : r.BaseOk b) {p : BitVec 64}
    (hp : Foot r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 p)
    (hy : InRegions (rowBlocks r.c.rs) p) : False := by
  obtain ⟨y, hy, hin⟩ := hy
  have H := hb.seg.step.held
  obtain ⟨-, RO⟩ := hb.rows P
  have hnw := (P.rows.live y hy).2.2
  rcases hp with ⟨x, hx, hpx⟩ | (hpx | ⟨x, hx, z, hz, hpx⟩) | ⟨e, he, hpx⟩
  · exact not_inRange_of_apart' hnw (H.disj.1 x hx) (RO.seg y hy x hx) hin hpx
  · exact not_inRange_of_apart' hnw H.table.2.1 (RO.table y hy).1 hin hpx
  · have ht := H.table
    rw [hx] at ht
    exact not_inRange_of_apart' hnw (ht.2.2.2.2.2.2.2.2.1.1 z (List.mem_cons_of_mem _ hz))
      ((RO.table y hy).2 x hx z hz) hin hpx
  · exact not_inRange_of_apart' hnw (H.empty e he).1 (RO.empty y hy e he) hin hpx

end BaseOk

/-- **Table `t`'s frame bytes are the push's own writes.** -/
theorem pw_tA (P : r.Loc) {p : BitVec 64} (hp : InRange r.tA 32 p) : r.PW p := by
  refine .inr ⟨BaseOk.tA_frame P hp, fun u hu hne hu' ↦ ?_⟩
  have hle := rowsOff_le u hu
  have hlt := rowsOff_le r.t r.Tok.ht
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P
  have eu : (r.c.R + BitVec.ofNat 64 (rowsOff u)).toNat = r.c.R.toNat + rowsOff u := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have et : r.tA.toNat = r.c.R.toNat + rowsOff r.t := by
    show (r.c.R + BitVec.ofNat 64 (rowsOff r.t)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [eu]; omega)).1 hu'
  have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [et]; omega)).1 hp
  rw [eu] at h1; rw [et] at h2
  have := rowsOff_sep u hu r.t r.Tok.ht hne
  omega


/-! ## The push -/

variable {σc : RtState} {nb : List Region} {d : MachineData}

namespace Push

/-- A byte the runtime owns is one it owned at the drain's end, unmapped there or of `ob`. -/
theorem own0 (H : r.Push b σc nb d) {p : BitVec 64} (hp : σc.own p) :
    b.σ1.own p ∨ (b.m1.dmem.get? p).isNone ∨ InRegions r.ob p :=
  H.frame.2.2.2.2.1 p hp

/-- **A byte the runtime owns** is the callees' outer memory or was unmapped at the entry. -/
theorem own (hb : r.BaseOk b) (H : r.Push b σc nb d) {p : BitVec 64} (hp : σc.own p) :
    r.O p ∨ Unm r.m p := by
  rcases H.own0 hp with h | h | ⟨y, hy, hin⟩
  · exact hb.own h
  · exact .inr (isNone_of_kept hb.kept h)
  · exact .inl (.inr ⟨y, mem_ob hy, hin⟩)

/-- The push's own writes are not the runtime's. -/
theorem pw_not_own (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d) {p : BitVec 64}
    (hp : r.PW p) : ¬ σc.own p := fun ho ↦ by
  obtain ⟨h1, h2, h3, -⟩ := hb.pw P hp
  rcases H.own0 ho with h | h | ⟨y, hy, hin⟩
  · exact h1 h
  · exact not_isNone_of_isSome h2 h
  · exact h3 ⟨y, mem_ob hy, hin⟩

theorem mem_live (H : r.Push b σc nb d) {y : Region} (hy : y ∈ nb) : y ∈ σc.live :=
  (H.live y).2 (.inr hy)

theorem liveApart (H : r.Push b σc nb d) : LiveApart σc d.dmem := H.frame.2.2.1

/-- A block of `nb`: data memory, not wrapping, not the runtime's. -/
theorem blk (H : r.Push b σc nb d) {y : Region} (hy : y ∈ nb) :
    Mapped d.dmem y.1 y.2 ∧ NoWrap y.1 y.2 ∧ ∀ p, InRange y.1 y.2 p → ¬ σc.own p := by
  have hl := H.liveApart
  obtain ⟨hm, hnw, -⟩ := hl.2.2 y (H.mem_live hy)
  exact ⟨hm, hnw, fun p hp ↦ not_own_of_live hl (H.mem_live hy) hp⟩

/-- **A byte of a block of `nb`** is the callees' outer memory or was unmapped at the entry. -/
theorem byte (hb : r.BaseOk b) (H : r.Push b σc nb d) {y : Region} (hy : y ∈ nb) {p : BitVec 64}
    (hp : InRange y.1 y.2 p) : r.O p ∨ Unm r.m p := by
  rcases H.handed y hy with h | h
  · exact .inl (.inr ⟨y, mem_ob h, hp⟩)
  · rcases (handed_byte h hp).1 with h | h | ⟨z, hz, hin⟩
    · exact hb.own h
    · exact .inr (isNone_of_kept hb.kept h)
    · exact .inl (.inr ⟨z, mem_ob hz, hin⟩)

/-- A block of `nb` is no GOT slot's. -/
theorem not_got (H : r.Push b σc nb d) {y : Region} (hy : y ∈ nb) {p : BitVec 64}
    (hp : InRange y.1 y.2 p) : ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i :=
  fun l hl i hi he ↦ H.frame.2.2.2.2.2.1.2.1 y (H.mem_live hy) l hl i hi (he ▸ hp)

/-- **The machine on its segment** under the push's runtime. -/
theorem held (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d) :
    SegHeld σc d.dmem r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 := by
  have O := hb.on P
  have H0 := hb.seg.step.held
  have hfoot : ∀ p, Foot r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 p →
      ¬ InRegions r.ob p := fun p hp ⟨y, hy, hin⟩ ↦ hb.foot_not_rb P hp ⟨y, mem_ob hy, hin⟩
  refine (H0.agree H.kept fun p hp ↦ H.frame.2.2.2.1 p fun hc ↦ ?_).of_rt' (fun y hy hy' ↦ ?_)
    fun p hp ho ↦ ?_
  · obtain ⟨ho, hs, hm⟩ := O.foot hp
    rcases hc with h | (h | h) | h | h
    · exact ho h
    · rcases h with h | h
      · exact hs ((hb.scratch_eq P).1 h)
      · exact foot_not_frame H0 (hb.frameOk P) hp h.1
    · exact hfoot p hp h
    · exact hfoot p hp h
    · exact not_isNone_of_isSome hm h
  · -- a live block of the machine is no block of `ob`
    refine (H.live y).2 (.inl ⟨hy, fun hyo ↦ ?_⟩)
    have hpos := rb_pos (mem_ob hyo)
    have hin : InRange y.1 y.2 y.1 := by
      have := inRange_off0 (b := y.1) (n := y.2) hpos
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hfp : Foot r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 y.1 := by
      rcases hy' with h | h | ⟨x, hx, h⟩
      · exact .inl ⟨y, mem_segRegions h, hin⟩
      · exact .inl ⟨y, by simp [segRegions, h], hin⟩
      · exact .inr (.inl (.inr ⟨x, hx, y, h, hin⟩))
    exact hfoot _ hfp ⟨y, hyo, hin⟩
  · rcases H.own0 ho with h | h | h
    · exact h
    · exact absurd h (not_isNone_of_isSome (O.foot hp).2.2)
    · exact absurd h (hfoot p hp)

/-- **The runtime's precondition at a call** (RSP `R - 8`). -/
theorem rtPre (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d)
    (hr : rspOf d = r.c.R - 8#64) : RtPre r.c.rt r.c.S σc d :=
  ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (hb.on P).rt H.frame
    (fun p ⟨y, hy, hin⟩ hs ↦ BaseOk.rb_not_scratch P (mem_ob hy) hin ((hb.scratch_eq P).2 hs))
    (by rw [hr, hb.rsp])

/-- The push at the drain's end. -/
theorem init (P : r.Loc) (hb : r.BaseOk b) : r.Push b b.σ1 r.ob b.m1 where
  frame := ProverX64V3Clmul.KeccakGkr.Frame.refl (hb.on P).rt
  kept _ h := h
  live y := ⟨fun h ↦ if hy : y ∈ r.ob then .inr hy else .inl ⟨h, hy⟩, fun h ↦ h.elim (·.1)
    fun hy ↦ ((hb.rows P).1.live y (mem_ob hy)).1⟩
  handed _ hy := .inl hy
  disj := oth_disj P
  pos _ hy := rb_pos (mem_ob hy)
  hole := HoleKept.refl _
  chunks _ hy := List.mem_append_right _ hy
  old _ _ _ := rfl
  fr _ _ _ := rfl

/-- The push at a machine of the same memory. -/
theorem congr (H : r.Push b σc nb d) {d' : MachineData} (he : d'.dmem = d.dmem) :
    r.Push b σc nb d' where
  frame := ProverX64V3Clmul.KeccakGkr.Frame.congr H.frame he
  kept := he ▸ H.kept
  live := H.live
  handed y hy := (H.handed y hy).imp_right fun h ↦ ⟨he ▸ h.1, h.2⟩
  disj := H.disj
  pos := H.pos
  hole p hp hn := by rw [he]; exact H.hole p hp hn
  chunks := H.chunks
  old p hp hn := by rw [he]; exact H.old p hp hn
  fr p hp hn := by rw [he]; exact H.fr p hp hn

/-- **The push after own writes** `X`: the push's writes or bytes of `nb`'s blocks, in the old chunks
only the new row's slot, in the frame only `PushFr`. -/
theorem write (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d) {d' : MachineData}
    (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop} (hw : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p, X p → r.PW p ∨ InRegions nb p) (hXo : ∀ p, X p → InRegions r.cBk p → r.Slot p)
    (hXf : ∀ p, X p → InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p → r.PushFr p) :
    r.Push b σc nb d' := by
  have hown : ∀ p, X p → ¬ σc.own p := fun p hp ↦ by
    rcases hX p hp with h | ⟨y, hy, hin⟩
    · exact H.pw_not_own P hb h
    · exact (H.blk hy).2.2 p hin
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hx ↦ by
      rcases hX _ hx with h | ⟨y, hy, hin⟩
      · exact (hb.pw P h).2.2.2 l hl i hi rfl
      · exact H.not_got hy hin l hl i hi rfl
  refine ⟨(KeccakGkr.Frame.ext H.frame hk hw hown hgot).absorb fun p hp ↦ ?_, H.kept.trans hk,
    H.live, fun y hy ↦ ?_, H.disj, H.pos, H.hole.trans (HoleKept.of_sameOutside hw fun p hp ↦ ?_),
    H.chunks, fun p hp hn ↦ (hw p fun hx ↦ hn (hXo p hx hp)).trans (H.old p hp hn),
    fun p hp hn ↦ (hw p fun hx ↦ hn (hXf p hx hp)).trans (H.fr p hp hn)⟩
  · rcases hX p hp with h | ⟨y, hy, hin⟩
    · exact .inl (.inl h)
    · rcases H.handed y hy with h | h
      · exact .inr (.inl ⟨y, h, hin⟩)
      · rcases (handed_byte h hin).1 with h | h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
        · exact .inr (.inl h)
  · exact (H.handed y hy).imp_right fun hd ↦
      handed_later hd (fun i hi ↦ hk _ (hd.1 i hi)) fun p hp ↦ (H.blk hy).2.2 p hp
  · rcases hX p hp with h | ⟨y, hy, hin⟩
    · exact H.kept _ (hb.pw P h).2.1
    · exact mapped_byte (H.blk hy).1 hin

end Push

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
