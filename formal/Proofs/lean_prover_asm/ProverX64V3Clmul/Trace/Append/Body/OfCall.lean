module

public import ProverX64V3Clmul.Trace.Append.Body.Pre
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Heavy
import all ProverX64V3Clmul.Trace.Append.Tasks

/-!
# The body's precondition, from `RowSet::append`'s own (x86-64)

`append_call_pre`: `AppendCallPre`, which a caller shows, gives `AppendPre`, which the proofs of the body take, for the
ghosts `CallG.ghost`. No premise is added.

`CallG.ghost`: a table keeps the fixed bytes, the bytes of its blocks and of the parts', and the pool's memory; its resize
keeps the fixed bytes but the `RowSet` words of the tables up to it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

section
variable [Kraken.Labels]

namespace CallG

variable (C : CallG)

/-- What table `tb`'s resize keeps: the fixed bytes but its own `RowSet` words and the later
tables' footprint's `RowSet` words. -/
def Kr (d : DataMem) (tb : Tbl) (q : BitVec 64) : Prop :=
  C.Fixed d q ∧ ∀ t, t.idx ≤ tb.idx → ¬ C.Hdr t q

/-- Table `tb`'s blocks kept live: its own and the parts'. -/
def B (tb : Tbl) : List (BitVec 64 × Nat) := C.sfBlk tb ++ C.Bp

/-- **The canonical ghosts** at the entry's memory `d`: table `tb` keeps the fixed bytes, its
blocks' and the pool's memory (`K`); those in no live block are the fixed ones (`Z`); its resize
keeps the fixed bytes but the `RowSet` words of the tables up to it (`Kr`). -/
def ghost (d : DataMem) : Body.AGhost where
  σ0 := C.σ
  F := C.F
  sf := C.sf
  tbk := C.tbk
  cell := C.cell
  T := C.T
  w0 := C.w0
  p := C.p
  wp := C.wp
  tbs := C.tbs
  off := C.off
  lines0 := C.lines
  g tb :=
    { Q := C.Q tb
      start := C.start tb
      c0 := C.c0 tb
      cp0 := C.cp0 tb
      hc0 := C.hc0 tb
      src := C.src tb
      bytes := C.bytes tb
      K := fun q ↦ C.Fixed d q ∨ (∃ b ∈ C.B tb, InRange b.1 b.2 q) ∨ (2 ≤ C.T ∧ PoolMem C.p C.wp C.T d q)
      Z := C.Fixed d
      Kr := C.Kr d tb
      B := C.B tb
      FP := C.FP tb }

end CallG

end

/-! ## Addresses as numbers -/

private theorem toNat_addN {a : BitVec 64} {o : Nat} (h : a.toNat + o < 2 ^ 64) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem inRange_self_add {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

private theorem inRange_mono {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hn : n ≤ n') :
    InRange a n' q := by
  unfold InRange at *; omega

/-- A byte at offset `o` of a run of `k` bytes, itself `o + k ≤ n` bytes into a block's `n`, is the
block's. -/
theorem InBlock.inRange_of {b : BitVec 64 × Nat} {a q : BitVec 64} {n o k : Nat} (hb : InBlock b a n)
    (hnw : NoWrap b.1 b.2) (hk : o + k ≤ n) (hq : InRange (a + BitVec.ofNat 64 o) k q) :
    InRange b.1 b.2 q := by
  unfold InBlock at hb
  unfold NoWrap at hnw
  have hk0 : 0 < k := by unfold InRange at hq; omega
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_addN (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- A table's `RowSet` words: 32 bytes per table, in their order. -/
theorem Tbl.H_eq (tb : Tbl) : tb.H = 32 * tb.idx := rfl

theorem Tbl.idx_inj : ∀ {tb t : Tbl}, tb.idx = t.idx → tb = t := by
  intro tb t h; cases tb <;> cases t <;> first | rfl | exact absurd h (by decide)

/-- A run of bytes in a block holds only bytes of the block. -/
theorem inBlock_inRange {b : BitVec 64 × Nat} {a q : BitVec 64} {n : Nat} (h : InBlock b a n)
    (hw : NoWrap b.1 b.2) (hq : InRange a n q) : InRange b.1 b.2 q := by
  unfold InBlock at h
  unfold NoWrap at hw
  rw [ProverX64V3Clmul.Runtime.inRange_iff (show a.toNat + n ≤ 2 ^ 64 by omega)] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hw]
  omega

/-- Two live blocks, distinct, share no byte. -/
theorem inRange_live_apart {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ InRange b'.1 b'.2 q := fun hq' ↦ by
  have hap := @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ h.2.1 _ hb' _ hb (Ne.symm hne)
  have ha := (h.2.2 b' hb').2.1
  have hb2 := (h.2.2 b hb).2.1
  unfold NoWrap at ha hb2
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb2] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hq'
  rcases hap with hap | hap <;> omega

namespace Body

/-- The entry's saved words, as numbers. -/
theorem upper_nums {F q : BitVec 64} (hF : F.toNat + 224 ≤ 2 ^ 64) (hq : upper F q) :
    F.toNat + 168 ≤ q.toNat ∧ q.toNat < F.toNat + 224 := by
  have e : (slot F 168).toNat = F.toNat + 168 := by rw [slot, toNat_addN (by omega)]
  unfold upper at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
  omega

/-- The frame and the stack below it, as numbers. -/
theorem low_nums {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hq : low F S q) :
    F.toNat - (S + 8) ≤ q.toNat ∧ q.toNat < F.toNat + 168 := by
  have e := hF.lowBase
  have := hF.hi
  have := hF.lo
  unfold low at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
  omega

theorem AGhost.mem_Bd {A : AGhost} {tb t : Tbl} (h : tb.idx ≤ t.idx) {b : BitVec 64 × Nat}
    (hb : b ∈ (A.g t).B) : b ∈ A.Bd tb := by
  unfold AGhost.Bd
  exact List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨by cases t <;> simp [Tbl.all], by simpa using h⟩, hb⟩

theorem AGhost.of_mem_Bd {A : AGhost} {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ A.Bd tb) :
    ∃ t, tb.idx ≤ t.idx ∧ b ∈ (A.g t).B := by
  unfold AGhost.Bd at hb
  obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hb
  exact ⟨t, by simpa using (List.mem_filter.mp ht).2, hbt⟩

end Body

namespace CallG

variable {C : CallG}

theorem mem_sfBlks {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlk tb) : b ∈ C.sfBlks :=
  List.mem_flatMap.mpr ⟨tb, by cases tb <;> simp [Tbl.all], hb⟩

theorem mem_B {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ C.B tb) : b ∈ C.sfBlks ++ C.Bp := by
  rcases List.mem_append.mp hb with h | h
  · exact List.mem_append_left _ (mem_sfBlks h)
  · exact List.mem_append_right _ h

theorem buf_sfBlk {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ (C.hc0 tb).block 24) : b ∈ C.sfBlk tb :=
  List.mem_append_left _ hb

theorem bp_B {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ C.Bp) : b ∈ C.B tb := List.mem_append_right _ hb

end CallG

section
variable [Kraken.Labels]

namespace CallG

variable {C : CallG}

/-- A fixed byte none table's `RowSet` word is kept by every table's resize. -/
theorem krd_of {d : DataMem} {tb : Tbl} {q : BitVec 64} (hf : C.Fixed d q) (hn : ∀ t, ¬ C.Hdr t q) :
    (C.ghost d).Krd tb q :=
  ⟨tb, Nat.le_refl _, hf, fun t _ ↦ hn t⟩

theorem fixed_of {d : DataMem} {q : BitVec 64}
    (hq : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
      InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q) :
    C.Fixed d q := by
  rcases hq with ⟨t, hq⟩ | hq
  · exact .inl ⟨t, .inr hq⟩
  · exact .inr hq

end CallG

namespace AppendCallPre

variable {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  (h : AppendCallPre rt S Sw Sd C m)
include h

theorem la : LiveApart C.σ m.dmem := h.pre.2.2.1

theorem blk_live {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlks ++ C.Bp) : b ∈ C.σ.live := (h.live b hb).1

theorem blk_nw {b : BitVec 64 × Nat} (hb : b ∈ C.σ.live) : NoWrap b.1 b.2 := (h.la.2.2 b hb).2.1

/-- A byte of the stack, from `S + 8` bytes below the frame through the return address, is the
call's. -/
theorem scr {q : BitVec 64} (h1 : C.F.toNat - (S + 8) ≤ q.toNat) (h2 : q.toNat < C.F.toNat + 224) :
    scratchRet m (S + 224) q := by
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hrsp : (rspOf m).toNat = C.F.toNat + 216 := by
    show (reg m .rsp).toNat = _
    rw [h.rsp, slot, toNat_addN (by omega)]
  rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
  omega

theorem frameFit : FrameFit S C.F := ⟨h.frameLo, by
    have h1 := h.df.align
    have h2 : (rspOf m).toNat = C.F.toNat + 216 := by
      have := h.frameHi
      show (reg m .rsp).toNat = _
      rw [h.rsp, slot, toNat_addN (by omega)]
    omega, by have := h.frameHi; omega⟩

theorem eF : (C.F - 8#64).toNat = C.F.toNat - 8 := by
  have hlo := h.frameLo
  exact KeccakGkr.toNat_sub_of_le (S := 8) (by omega)

theorem frame_scr {q : BitVec 64} (hq : InRange (C.F - 8#64) 232 q) : scratchRet m (S + 224) q := by
  have hlo := h.frameLo
  have hhi := h.frameHi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.eF]; omega), h.eF] at hq
  exact h.scr (by omega) (by omega)

theorem low_scr {q : BitVec 64} (hq : Body.low C.F S q) : scratchRet m (S + 224) q := by
  have := Body.low_nums h.frameFit hq
  exact h.scr this.1 (by omega)

theorem upper_scr {q : BitVec 64} (hq : Body.upper C.F q) : scratchRet m (S + 224) q := by
  have := Body.upper_nums h.frameHi hq
  exact h.scr (by omega) this.2

theorem fixed_noLive {q : BitVec 64} (hq : C.Fixed m.dmem q) : ¬ InLive C.σ q := (h.fixed q (.inl hq)).2.2.1

/-- A byte in a live block: not the call's stack, not the runtime's, data memory. -/
theorem live_ok {b : BitVec 64 × Nat} (hl : b ∈ C.σ.live) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ scratchRet m (S + 224) q ∧ ¬ C.σ.own q ∧ (m.dmem.get? q).isSome := by
  refine ⟨fun hs ↦ h.stackLive q hs ⟨b, hl, hq⟩, not_own_of_live h.la hl hq, ?_⟩
  rw [addr_of_sub b.1 q]
  exact (h.la.2.2 b hl).1 _ hq

/-- A byte of the pool's memory is in none of the blocks the caller names. -/
theorem pool_apart (h2 : 2 ≤ C.T) {q : BitVec 64} (hp : PoolMem C.p C.wp C.T m.dmem q)
    {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlks ++ C.Bp) : ¬ InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨b0, hb0, hin0, hn⟩ := h.poolBlk h2 q hp
  exact inRange_live_apart h.la hb0 (h.blk_live hb) (fun e ↦ hn (e ▸ hb)) hin0 hin

/-- The bytes a table keeps: not the call's stack, not the runtime's, data memory. -/
theorem k_ok {t : Tbl} {q : BitVec 64}
    (hk : C.Fixed m.dmem q ∨ (∃ b ∈ C.B t, InRange b.1 b.2 q) ∨ (2 ≤ C.T ∧ PoolMem C.p C.wp C.T m.dmem q)) :
    ¬ scratchRet m (S + 224) q ∧ ¬ C.σ.own q ∧ (m.dmem.get? q).isSome := by
  rcases hk with hf | ⟨b, hb, hq⟩ | ⟨h2, hp⟩
  · obtain ⟨h1, h2, -, h4, -⟩ := h.fixed q (.inl hf)
    exact ⟨h4, h2, h1⟩
  · exact h.live_ok (h.blk_live (CallG.mem_B hb)) hq
  · obtain ⟨b, hb, hin, -⟩ := h.poolBlk h2 q hp
    exact h.live_ok hb hin

theorem hdr_iff (tb : Tbl) {q : BitVec 64} :
    C.Hdr tb q ↔ C.sf.toNat + 32 * tb.idx ≤ q.toNat ∧ q.toNat < C.sf.toNat + 32 * tb.idx + 32 := by
  have hnw := h.sfNw
  unfold NoWrap at hnw
  have hi := tb.idx_le
  have e : (C.sf + BitVec.ofNat 64 tb.H).toNat = C.sf.toNat + 32 * tb.idx := by
    rw [toNat_addN (by rw [Tbl.H_eq]; omega), Tbl.H_eq]
  unfold CallG.Hdr
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]

theorem hdr_eq {tb t : Tbl} {q : BitVec 64} (h1 : C.Hdr tb q) (h2 : C.Hdr t q) : tb = t := by
  rw [h.hdr_iff] at h1 h2
  exact Tbl.idx_inj (by omega)

/-- Table `tb`'s `RowSet` word at offset `o ≤ 24`, as a number. -/
theorem sf_toNat (tb : Tbl) {o : Nat} (ho : o ≤ 24) :
    (C.sf + BitVec.ofNat 64 (tb.H + o)).toNat = C.sf.toNat + 32 * tb.idx + o ∧
      C.sf.toNat + 32 * tb.idx + 32 ≤ 2 ^ 64 := by
  have hnw := h.sfNw
  unfold NoWrap at hnw
  have hi := tb.idx_le
  rw [Tbl.H_eq, toNat_addN (by omega)]
  omega

/-- The statics, `IN_TASK`, `WORKER_ID`, the vtables' slots and the TLS descriptor are none table's
`RowSet` words. -/
theorem noHdr {q : BitVec 64}
    (hq : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
      InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q)
    (t : Tbl) : ¬ C.Hdr t q := fun ht ↦ by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.hdrApart t q ht
  rcases hq with hq | hq | hq | hq | hq
  · exact h1 hq
  · exact h2 hq
  · exact h3 hq
  · exact h4 hq
  · exact h5 hq

/-- A byte of the parts' words is in a block of `Bp`. -/
theorem parts_blk (tb : Tbl) {q : BitVec 64} (hq : PartsBytes tb.H (C.Q tb) q) :
    ∃ b ∈ C.Bp, InRange b.1 b.2 q := by
  rcases hq with ⟨p, hp, hq⟩ | ⟨p, hp, hq⟩ | ⟨p, hp, c, hc, hq⟩
  · have hp' : p < C.P := hp
    obtain ⟨b, hb, hin⟩ := h.entB (Nat.lt_of_le_of_lt (Nat.zero_le _) hp')
    change InRange (C.pp + BitVec.ofNat 64 (24 * p)) 24 q at hq
    exact ⟨b, hb, InBlock.inRange_of hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) (by omega) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.rsB tb p hp
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.vecB tb p hp c hc
    have e : (C.Q tb).vec p c + 16#64 = (C.Q tb).vec p c + 8#64 + BitVec.ofNat 64 8 := by
      rw [BitVec.add_assoc]; rfl
    rw [e] at hq
    exact ⟨b, hb, InBlock.inRange_of hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) (by omega) hq⟩

/-- A byte the job reads of the sources is in a block of `Bp`. -/
theorem src_blk (tb : Tbl) {q : BitVec 64} (hq : SrcBytes tb.kind (C.Q tb) (C.src tb) q) :
    ∃ b ∈ C.Bp, InRange b.1 b.2 q := by
  obtain ⟨p, hp, c, hc, hq | hq | hq⟩ := hq
  · obtain ⟨b, hb, hin⟩ := h.vecB tb p hp c hc
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.srcB tb p hp c hc
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.offsB tb p hp c hc
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩

/-- Chunk `c`'s pointer word is in the table's chunks' buffer. -/
theorem ptr_blk (tb : Tbl) {c i : Nat} (hc : c < C.c0 tb) (hi : i < 8) :
    ∃ b ∈ (C.hc0 tb).block 24, InRange b.1 b.2 (centry (C.hc0 tb).ptr c + 8#64 + BitVec.ofNat 64 i) := by
  have hcap := h.c0cap tb
  have hne : (C.hc0 tb).cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap; omega
  refine ⟨((C.hc0 tb).ptr, 24 * (C.hc0 tb).cap.toNat), by rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact List.mem_singleton_self _, ?_⟩
  rw [centry, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat,
    add_ofNat_add_ofNat]
  exact inRange_self_add (by omega)

/-- **A byte of a table's footprint**: in a block of `Bp`, in the table's chunks' buffer, one of its
`RowSet` words, or a static, `WORKER_ID`'s or its vtable's slot's. -/
theorem fp_cases {tb : Tbl} {q : BitVec 64} (hq : C.FP tb q) :
    (∃ b ∈ C.Bp, InRange b.1 b.2 q) ∨ (∃ b ∈ (C.hc0 tb).block 24, InRange b.1 b.2 q) ∨ C.Hdr tb q ∨
      (C.Fixed m.dmem q ∧ ∀ t, ¬ C.Hdr t q) := by
  rcases hq with hq | hq | ⟨c, hc, i, hi, rfl⟩ | hq | hq | hq | hq
  · exact .inl (h.parts_blk tb hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inl (h.ptr_blk tb hc hi))
  · exact .inl (h.src_blk tb hq)
  all_goals
    first
    | have hx : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
          InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q := .inr (.inl hq)
      exact .inr (.inr (.inr ⟨CallG.fixed_of hx, h.noHdr hx⟩))
    | have hx : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
          InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
        .inr (.inr (.inr (.inl hq)))
      exact .inr (.inr (.inr ⟨CallG.fixed_of hx, h.noHdr hx⟩))
    | have hx : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
          InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q := .inl ⟨tb, hq⟩
      exact .inr (.inr (.inr ⟨CallG.fixed_of hx, h.noHdr hx⟩))

/-- A byte of a table's footprint in a live block: a block of `Bp` or of the table's. -/
theorem fp_live {tb : Tbl} {q : BitVec 64} (hq : C.FP tb q) :
    (∃ b ∈ C.B tb, InRange b.1 b.2 q ∧ (b ∈ C.Bp ∨ b ∈ C.sfBlk tb)) ∨ C.Fixed m.dmem q := by
  rcases h.fp_cases hq with ⟨b, hb, hq⟩ | ⟨b, hb, hq⟩ | hq | ⟨hf, -⟩
  · exact .inl ⟨b, CallG.bp_B hb, hq, .inl hb⟩
  · exact .inl ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hq, .inr (CallG.buf_sfBlk hb)⟩
  · exact .inr (.inl ⟨tb, .inl hq⟩)
  · exact .inr hf

/-- A byte of a worker's scratch: kept by no table, off the frame, the pool, `IN_TASK` and the GOT
slots. -/
theorem lineOff (h2 : 2 ≤ C.T) {i : Nat} (hi : i < C.T) {q : BitVec 64}
    (hq : InScratch (scratchCell (C.tbs i) C.off) (C.lines i) q) : Body.LineOff S 0 (C.ghost m.dmem) m q := by
  have hnf : ¬ C.Fixed m.dmem q := h.scrApart q ⟨h2, i, hi, hq⟩
  -- The scratch's byte is the call's stack or in a live block apart from every table's.
  have hcase : (¬ scratchRet m (S + 224) q ∧ ¬ InLive C.σ q ∧ GotApart q 1) ∨
      ∃ lb ∈ C.σ.live, InRange lb.1 lb.2 q ∧ lb ∉ C.sfBlks ++ C.Bp := by
    rcases hq with hq | hq
    · obtain ⟨-, -, h3, h4, h5⟩ := h.fixed q (.inr ⟨h2, i, hi, hq⟩)
      exact .inl ⟨h4, h3, h5⟩
    · have hpos : 0 < (C.lines i).2 := by
        by_contra h0
        simp only [lineBlock, lineBytes] at hq
        unfold InRange at hq
        omega
      exact .inr ⟨_, ((h.scratch h2) i hi).2.1 hpos, hq, h.linesB h2 i hi⟩
  have hnscr : ¬ scratchRet m (S + 224) q := by
    rcases hcase with ⟨h1, -⟩ | ⟨lb, hl, hin, -⟩
    · exact h1
    · exact fun hs ↦ h.stackLive q hs ⟨lb, hl, hin⟩
  refine ⟨fun hl ↦ hnscr (h.low_scr hl), fun hu ↦ hnscr (h.upper_scr hu), fun t _ hk ↦ ?_,
    fun hp ↦ h.scrPool q ⟨h2, i, hi, hq⟩ ⟨h2, hp⟩,
    fun hit ↦ hnf (CallG.fixed_of (.inr (.inr (.inl hit)))), ?_⟩
  · rcases hk with hf | ⟨b, hb, hin⟩ | hp
    · exact hnf hf
    · have hbl := h.blk_live (CallG.mem_B hb)
      rcases hcase with ⟨-, h2', -⟩ | ⟨lb, hl, hlin, hlb⟩
      · exact h2' ⟨b, hbl, hin⟩
      · exact inRange_live_apart h.la hl hbl (fun e ↦ hlb (e ▸ CallG.mem_B hb)) hlin hin
    · exact h.scrPool q ⟨h2, i, hi, hq⟩ hp
  · rcases hcase with ⟨-, -, h3⟩ | ⟨lb, hl, hlin, -⟩
    · exact h3
    · intro l hlm j hj hin
      have e := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
      exact h.pre.2.2.2.2.1.2.1 lb hl l hlm j hj (e ▸ hlin)

end AppendCallPre

/-- **`RowSet::append`'s precondition from its caller's**: `AppendCallPre` gives `AppendPre` for the
canonical ghosts. -/
theorem Body.append_call_pre {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
    (h : AppendCallPre rt S Sw Sd C m) : Body.AppendPre rt S Sw Sd (C.ghost m.dmem) m := by
  have hla := h.la
  -- What a table keeps, and its blocks.
  have hKd : ∀ {tb q}, (C.ghost m.dmem).Kd tb q → ¬ scratchRet m (S + 224) q ∧ ¬ C.σ.own q ∧ (m.dmem.get? q).isSome :=
    fun ⟨_, _, hk⟩ ↦ h.k_ok hk
  have hBd : ∀ {tb b}, b ∈ (C.ghost m.dmem).Bd tb → b ∈ C.σ.live ∧ 0 < b.2 := fun {_ b} hb ↦ by
    obtain ⟨t, -, hbt⟩ := Body.AGhost.of_mem_Bd hb
    exact h.live b (CallG.mem_B hbt)
  have hKdB : ∀ {tb t : Tbl} {b q}, tb.idx ≤ t.idx → b ∈ C.B t → InRange b.1 b.2 q → (C.ghost m.dmem).Kd tb q :=
    fun hle hb hq ↦ ⟨_, hle, .inr (.inl ⟨_, hb, hq⟩)⟩
  -- The fixed bytes the resize keeps.
  have hKrd : ∀ {tb : Tbl} {q},
      ((∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
        InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q) →
      (C.ghost m.dmem).Krd tb q := fun hx ↦ CallG.krd_of (CallG.fixed_of hx) (h.noHdr hx)
  have hit : InRange C.it 1 C.it := by simp [InRange]
  have hvt : ∀ (tb : Tbl) {i}, i < 8 → InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8
      (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun _ _ hi ↦ inRange_self_add hi
  have hlen : ∀ (tb : Tbl) {i}, i < 8 → C.Hdr tb (C.sf + BitVec.ofNat 64 (tb.H + 24) + BitVec.ofNat 64 i) :=
    fun tb i hi ↦ by
      unfold CallG.Hdr
      rw [add_ofNat_add_ofNat, Nat.add_assoc, ← add_ofNat_add_ofNat]
      exact inRange_self_add (by omega)
  have hdr24 : ∀ (tb : Tbl) {q}, InRange (C.sf + BitVec.ofNat 64 tb.H) 24 q → C.Hdr tb q :=
    fun _ _ hq ↦ inRange_mono hq (by omega)
  have hfit := h.frameFit
  exact
    { pro :=
        { rsp := h.rsp
          rdi := h.rdi
          rsi := h.rsi
          rdx := h.rdx
          df := h.df.df
          len := h.len .xor
          P64 := h.P64
          frameNw := by
            have := h.frameHi
            show (C.F - 8#64).toNat + 232 ≤ 2 ^ 64
            rw [h.eF]; omega
          frameLo := h.frameLo
          lenNw := by
            obtain ⟨e, hb⟩ := h.sf_toNat .xor (o := 24) (by omega)
            show (C.sf + BitVec.ofNat 64 (Tbl.xor.H + 24)).toNat + 8 ≤ _
            rw [e]; omega
          apart := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
            (h.fixed _ (.inl (.inl ⟨.xor, .inl (hlen .xor hi)⟩))).2.2.2.1 (h.frame_scr hin)
          pre := h.pre
          stackLive := h.stackLive
          keep := fun q hq ↦ ⟨fun hin ↦ (hKd hq).1 (h.frame_scr hin), (hKd hq).2.1⟩
          zLive := fun q ⟨_, _, hz⟩ ↦ h.fixed_noLive hz
          bLive := fun b hb ↦ (hBd hb).1 }
      thyp := fun tb ↦
        { frame := hfit
          got := fun l hl i hi hin ↦ h.got l hl i hi (by
            have hin' : InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 176) _ := hin
            unfold InRange at hin' ⊢; omega)
          parts := h.parts tb
          fit := h.fit tb
          keepParts := fun q hq ↦ by
            obtain ⟨b, hb, hin⟩ := h.parts_blk tb hq
            exact hKdB (Nat.le_refl _) (CallG.bp_B hb) hin
          keepLow := fun q hq hl ↦ (hKd hq).1 (h.low_scr hl)
          keepMapped := fun q hq ↦ (hKd hq).2.2
          zKeep := fun q ⟨t, ht, hz⟩ ↦ ⟨t, ht, .inl hz⟩
          bKeep := fun b hb ↦ ⟨(hBd hb).2, fun i hi ↦ by
            obtain ⟨t, ht, hbt⟩ := Body.AGhost.of_mem_Bd hb
            exact hKdB ht hbt (inRange_self_add hi)⟩ }
      rtab := fun tb ↦
        { vec := h.vec tb
          len := h.clen tb
          c0cap := h.c0cap tb
          cap63 := h.cap63 tb
          ptrs := h.ptrs tb
          chunkNe := h.chunkNe tb
          chunkInj := h.chunkInj tb
          c0le := h.c0le tb
          gotHdr := fun l hl i hi hin ↦ by
            have hg := (h.fixed _ (.inl (.inl ⟨tb, .inl (hdr24 tb hin)⟩))).2.2.2.2
            exact hg l hl i hi (by simp [InRange])
          hdrNw := by
            obtain ⟨e, hb⟩ := h.sf_toNat tb (o := 0) (by omega)
            show (C.sf + BitVec.ofNat 64 tb.H).toNat + 24 ≤ 2 ^ 64
            rw [Nat.add_zero] at e
            rw [e]; omega
          keepHdr := fun q ⟨t, ht, _, hn⟩ hq ↦ hn tb ht (hdr24 tb hq)
          zHdr := fun q hq ↦ ⟨tb, Nat.le_refl _, .inl ⟨tb, .inl (hdr24 tb hq)⟩⟩
          zKr := fun q ⟨t, ht, hf, _⟩ ↦ ⟨t, ht, hf⟩
          bBuf := fun b hb ↦ Body.AGhost.mem_Bd (Nat.le_refl _) (List.mem_append_left _ (CallG.buf_sfBlk hb))
          bChunks := fun c hc ↦ Body.AGhost.mem_Bd (Nat.le_refl _)
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))) }
      job := fun tb ↦
        have hother : ∀ b ∈ C.Bp, Body.OtherBlk tb (C.hc0 tb) (C.c0 tb) (C.cp0 tb) b := fun b hb ↦
          ⟨fun hb' ↦ h.bpOther b hb (CallG.mem_sfBlks (CallG.buf_sfBlk hb')), fun c hc e ↦
            h.bpOther b hb (CallG.mem_sfBlks (tb := tb) (by
              rw [e]; exact List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))⟩
        have hbd : ∀ {b}, b ∈ C.Bp → b ∈ (C.ghost m.dmem).Bd tb := fun hb ↦ Body.AGhost.mem_Bd (Nat.le_refl _) (CallG.bp_B hb)
        { srcW := h.srcW tb
          rows := h.rows tb
          vecB := fun p hp c hc ↦ by
            obtain ⟨b, hb, hin⟩ := h.vecB tb p hp c hc
            exact ⟨b, hbd hb, hin, hother b hb⟩
          srcB := fun p hp c hc ↦ by
            obtain ⟨b, hb, hin⟩ := h.srcB tb p hp c hc
            exact ⟨b, hbd hb, hin, hother b hb⟩
          offsB := fun p hp c hc ↦ by
            obtain ⟨b, hb, hin⟩ := h.offsB tb p hp c hc
            exact ⟨b, hbd hb, hin, hother b hb⟩ }
      pub := fun tb ↦
        { align := h.align
          sw := h.sw
          sd := h.sd
          tlt := h.tlt
          pub := h.pub
          pubK := fun q hq ↦ by
            rcases hq with hq | hq | hq
            · exact hKrd (.inr (.inl hq))
            · exact hKrd (.inr (.inr (.inl hq)))
            · exact hKrd (.inr (.inr (.inr (.inl hq))))
          vt := h.vt tb
          vtNw := h.vtNw tb
          vtK := fun i hi ↦ hKrd (.inl ⟨tb, hvt tb hi⟩)
          vtIt := h.vtIt tb
          pool := fun h2 ↦ ⟨C.p, C.wp, h.pool h2, fun _ hq ↦ ⟨h2, hq⟩, h.poolVt h2 tb⟩ }
      xtls :=
        { mapped := fun i hi ↦ (h.fixed _ (.inl (CallG.fixed_of (.inr (.inr (.inr (.inr
            (inRange_self_add hi)))))))).1
          noWrap := h.xtlsNw
          off := h.xtlsOff
          keep := fun i hi ↦ hKrd (.inr (.inr (.inr (.inr (inRange_self_add hi))))) }
      pp := fun _ ↦ rfl
      P := fun _ ↦ rfl
      pool := h.pool
      poolK := fun h2 tb _ hq ↦ ⟨tb, Nat.le_refl _, .inr (.inr ⟨h2, hq⟩)⟩
      poolVt := h.poolVt
      poolLive := fun h2 q hq ↦ by
        obtain ⟨b, hb, hin, hn⟩ := h.poolBlk h2 q hq
        refine ⟨b, hb, hin, ⟨by unfold InRange at hin; omega,
          fun tb hbt ↦ hn (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hbt))),
          fun h2' i hi e ↦ ?_⟩, fun tb hbt ↦ hn (CallG.mem_B hbt)⟩
        -- A worker's line holds no byte of the pool's memory.
        exact h.scrPool q ⟨h2', i, hi, .inr (e ▸ hin)⟩ ⟨h2', hq⟩
      fpParts := fun _ _ hq ↦ .inl hq
      fpHdr := fun _ _ hq ↦ .inr (.inl hq)
      fpPtrs := fun _ c hc i hi ↦ .inr (.inr (.inl ⟨c, hc, i, hi, rfl⟩))
      fpSrc := fun _ _ hq ↦ .inr (.inr (.inr (.inl hq)))
      fpPub := fun _ _ hq ↦ hq.elim (fun h ↦ .inr (.inr (.inr (.inr (.inl h)))))
        fun h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))
      fpVt := fun tb _ hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (hvt tb hi))))))
      len := h.len
      lenNw := fun tb ↦ by
        obtain ⟨e, hb⟩ := h.sf_toNat tb (o := 24) (by omega)
        show (C.sf + BitVec.ofNat 64 (tb.H + 24)).toNat + 8 ≤ 2 ^ 64
        rw [e]; omega
      fpK := fun tb q hq ↦ by
        rcases h.fp_live hq with ⟨b, hb, hin, -⟩ | hf
        · exact .inr (.inl ⟨b, hb, hin⟩)
        · exact .inl hf
      fpKr := fun tb t q hlt hq ↦ by
        rcases h.fp_cases hq with ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hh | ⟨hf, hn⟩
        · exact .inr ⟨b, Body.AGhost.mem_Bd (Nat.le_refl _) (CallG.bp_B hb), hin⟩
        · exact .inr ⟨b, Body.AGhost.mem_Bd (Nat.le_of_lt hlt) (List.mem_append_left _ (CallG.buf_sfBlk hb)), hin⟩
        · refine .inl ⟨tb, Nat.le_refl _, .inl ⟨t, .inl hh⟩, fun t' hle ht' ↦ ?_⟩
          have := h.hdr_eq ht' hh
          subst this
          omega
        · exact .inl (CallG.krd_of hf hn)
      fpWr := fun tb t q hlt hq hw ↦ by
        have hne : tb ≠ t := fun e ↦ by subst e; omega
        -- The bytes table `tb`'s run writes: its `RowSet` words or its blocks'.
        have hw' : C.Hdr tb q ∨ ∃ b ∈ C.sfBlk tb, InRange b.1 b.2 q := by
          rcases hw with hw | ⟨b, hb, hin⟩ | ⟨c, hc, hin⟩
          · exact .inl hw
          · exact .inr ⟨b, CallG.buf_sfBlk hb, hin⟩
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩), hin⟩
        rcases h.fp_live hq with ⟨b', hb', hin', hbo⟩ | hf
        · have hl' := h.blk_live (CallG.mem_B hb')
          rcases hw' with hh | ⟨b, hb, hin⟩
          · exact h.fixed_noLive (.inl ⟨tb, .inl hh⟩) ⟨b', hl', hin'⟩
          · have hl := h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))
            refine inRange_live_apart h.la hl hl' (fun e ↦ ?_) hin hin'
            subst e
            rcases hbo with hbo | hbo
            · exact h.bpOther b hbo (CallG.mem_sfBlks hb)
            · exact h.sfApart tb t hne b hb hbo
        · rcases hw' with hh | ⟨b, hb, hin⟩
          · rcases h.fp_cases hq with ⟨b', hb', hin'⟩ | ⟨b', hb', hin'⟩ | hh' | ⟨-, hn⟩
            · exact h.fixed_noLive hf ⟨b', h.blk_live (List.mem_append_right _ hb'), hin'⟩
            · exact h.fixed_noLive hf
                ⟨b', h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))), hin'⟩
            · exact hne (h.hdr_eq hh hh')
            · exact hn tb hh
          · exact h.fixed_noLive hf ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb)), hin⟩
      fpIt := fun tb q hq hin ↦ by
        have e : q = C.it := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
        have hF : C.Fixed m.dmem q := by rw [e]; exact CallG.fixed_of (.inr (.inr (.inl hit)))
        rcases hq with hq | hq | ⟨c, hc, i, hi, hq⟩ | hq | hq | hq | hq
        · obtain ⟨b, hb, hin'⟩ := h.parts_blk tb hq
          exact h.fixed_noLive hF ⟨b, h.blk_live (List.mem_append_right _ hb), hin'⟩
        · exact (h.hdrApart tb q hq).2.2.1 hin
        · obtain ⟨b, hb, hin'⟩ := h.ptr_blk tb hc hi
          rw [← hq] at hin'
          exact h.fixed_noLive hF
            ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin'⟩
        · obtain ⟨b, hb, hin'⟩ := h.src_blk tb hq
          exact h.fixed_noLive hF ⟨b, h.blk_live (List.mem_append_right _ hb), hin'⟩
        · rw [e] at hq; exact h.pub.itStatics hq
        · rw [e] at hq; exact h.pub.itCell hq
        · have := h.vtIt tb ((q - (tb.vt + BitVec.ofNat 64 vtableCall)).toNat) hq
          rw [← addr_of_sub] at this
          exact this hin
      fpPool := fun h2 tb q hq hp ↦ by
        rcases hq with hq | hq | ⟨c, hc, i, hi, rfl⟩ | hq | hq | hq | hq
        · obtain ⟨b, hb, hin'⟩ := h.parts_blk tb hq
          exact h.pool_apart h2 hp (List.mem_append_right _ hb) hin'
        · exact (h.hdrApart tb q hq).2.2.2.2.2 ⟨h2, hp⟩
        · obtain ⟨b, hb, hin'⟩ := h.ptr_blk tb hc hi
          exact h.pool_apart h2 hp (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))) hin'
        · obtain ⟨b, hb, hin'⟩ := h.src_blk tb hq
          exact h.pool_apart h2 hp (List.mem_append_right _ hb) hin'
        · exact (h.pool h2).not_statics hp hq
        · have := (h.pool h2).cellApart ((q - C.cell).toNat) hq
          rw [← addr_of_sub] at this
          exact this hp
        · have := h.poolVt h2 tb ((q - (tb.vt + BitVec.ofNat 64 vtableCall)).toNat) hq
          rw [← addr_of_sub] at this
          exact this hp
      rows := h.rowsLt
      gotFP := h.fpGot
      zRows := fun tb q hq ↦ .inl ⟨tb, .inl hq⟩
      sfNw := fun tb ↦ by
        show C.sf.toNat + tb.H + 32 ≤ 2 ^ 64
        have := h.sfNw
        have := tb.idx_le
        unfold NoWrap at *
        rw [Tbl.H_eq]; omega
      kBuf := fun tb t q hlt hk ⟨b, hb, hin⟩ ↦ by
        have hne : tb ≠ t := fun e ↦ by subst e; omega
        have hbs : b ∈ C.sfBlk tb := CallG.buf_sfBlk hb
        have hl := h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hbs))
        rcases hk with hf | ⟨b', hb', hin'⟩ | ⟨h2, hp⟩
        · exact h.fixed_noLive hf ⟨b, hl, hin⟩
        · refine inRange_live_apart h.la hl (h.blk_live (CallG.mem_B hb')) (fun e ↦ ?_) hin hin'
          subst e
          rcases List.mem_append.mp hb' with h' | h'
          · exact h.sfApart tb t hne b hbs h'
          · exact h.bpOther b h' (CallG.mem_sfBlks hbs)
        · exact h.pool_apart h2 hp (List.mem_append_left _ (CallG.mem_sfBlks hbs)) hin
      wrApart := fun tb t q hne hw hw' ↦ by
        -- A table's bytes: its `RowSet` words, or its blocks'.
        have hc : ∀ {t : Tbl}, ((C.ghost m.dmem).g t).Wr t C.sf q →
            C.Hdr t q ∨ ∃ b ∈ C.sfBlk t, InRange b.1 b.2 q := by
          rintro t (h' | ⟨b, hb, hin⟩ | ⟨c, hc, hin⟩)
          · exact .inl h'
          · exact .inr ⟨b, CallG.buf_sfBlk hb, hin⟩
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩), hin⟩
        have hl : ∀ {t : Tbl} {b}, b ∈ C.sfBlk t → b ∈ C.σ.live := fun hb ↦
          h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))
        have hn : ∀ {t t' : Tbl}, C.Hdr t q → ¬ ∃ b ∈ C.sfBlk t', InRange b.1 b.2 q := fun hh ⟨b, hb, hin⟩ ↦
          h.fixed_noLive (.inl ⟨_, .inl hh⟩) ⟨b, hl hb, hin⟩
        rcases hc hw with h1 | h1 <;> rcases hc hw' with h2 | h2
        · exact hne (h.hdr_eq h1 h2)
        · exact hn h1 h2
        · exact hn h2 h1
        · obtain ⟨b, hb, hin⟩ := h1
          obtain ⟨b', hb', hin'⟩ := h2
          exact inRange_live_apart h.la (hl hb) (hl hb')
            (fun e ↦ h.sfApart tb t hne b hb (e ▸ hb')) hin hin'
      scratch := fun h2 ↦ ⟨h.scratch h2, fun i hi q hq ↦ h.lineOff h2 hi hq⟩ }

end

end

#guard_axioms Body.append_call_pre

end ProverX64V3Clmul.Trace.Append
