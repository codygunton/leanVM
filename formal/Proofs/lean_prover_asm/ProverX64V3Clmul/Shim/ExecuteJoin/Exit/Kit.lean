import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverX64V3Clmul.Shim.ProveExec.Sites.Edge
import ProverX64V3Clmul.Shim.Drop.Trace.Caps
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: one state between its steps (x86-64)

The code writes three words of its frame, the output and its buffer, and gives blocks back. `Now` is the state between two steps, with what the run from a start `m1` has changed:

- `Obj`: a byte of the call's stack, of the output or of its buffer. `Pt`: at a state, each such byte is data memory and not the runtime's, and RSP is the frame's;
- `Start`: the start of a run, with the blocks `all` that it will give back, in this order;
- `Now`: the blocks `d` are given back, a prefix of `all`; the run wrote only `Wr`. `Now.frm`, `Now.out`, `Now.blk`: a byte of the objects that no step writes, and a byte of a block still to give back, are as at the start;
- `Now.same`, `Now.write`, `Now.call`: the three kinds of steps.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.ProveExec.Sites
open ProverX64V3Clmul.Shim.Drop (not_mem_of_prefix Blk)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs)

/-- The entry's code. -/
abbrev ec : List Directive := ProverX64V3Clmul.Prove.LeanvmProverExecute.code

theorem ec_len : ec.length = 457 := by decide +kernel

section
variable [Host] (c : Call)

/-- **The output and its buffer.** -/
def Io (q : BitVec 64) : Prop := InRange (reg c.m .rsi) 32 q ∨ InRange c.buf (8 * c.cap) q

/-- **A byte of the call's stack, of the output or of its buffer.** -/
def Obj (q : BitVec 64) : Prop := scratchRet c.m c.n q ∨ Io c q

/-- The stack below RSP in the entry's own code. -/
def Low (q : BitVec 64) : Prop := InRange (rspOf c.m - BitVec.ofNat 64 c.n) (c.n - 968) q

/-- **The frame's words that the code writes**: 8, 16 and 24(%rsp), and the slot of `Memory::word`. -/
def Loc (q : BitVec 64) : Prop := InRange (c.base + 8#64) 24 q ∨ InRange (c.base + 64#64) 24 q

/-- **What a run may write**: the callees' stack, and `X` of the objects. -/
def Wr (X : BitVec 64 → Prop) (q : BitVec 64) : Prop := Low c q ∨ X q

/-- **A state of the entry's own code**, with the runtime at `σ`. -/
structure Pt (σ : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.base
  df : m.df = false
  rt : RtAt c.rt σ m.dmem
  obj : ∀ q, Obj c q → (m.dmem.get? q).isSome ∧ ¬ σ.own q

/-- **The start of a run** at `m1`, with the runtime at `σ1`: it gives the blocks `all` back and writes `X` of the objects. -/
structure Start (σ1 : RtState) (m1 : MachineData) (all : List Blk) (X : BitVec 64 → Prop) : Prop where
  legal : c.Legal
  pt : Pt c σ1 m1
  nodup : all.Nodup
  live : ∀ b ∈ all, b ∈ σ1.live
  off : ∀ b ∈ all, ∀ q, InRange b.1 b.2 q → ¬ Obj c q
  io : ∀ q, X q → Obj c q

/-- **The state `m` in the run from `m1`**, the blocks `d` given back. -/
structure Now (σ1 : RtState) (m1 : MachineData) (all : List Blk) (X : BitVec 64 → Prop) (d : List Blk) (σ : RtState) (m : MachineData) : Prop where
  pt : Pt c σ m
  eff : Frame c.rt σ1 σ (Wr c X) (InBlocks d) m1 m
  live : σ.live = eraseAll d σ1.live
  hole : HoleKept m1 m
  pfx : d <+: all

end

section
variable [Host] {c : Call} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {all d ds : List Blk} {X : BitVec 64 → Prop} {q : BitVec 64}

/-! ## Addresses -/

/-- The stack's room, and RSP at the entry, in numbers. -/
theorem rsp_facts (hc : c.Legal) : c.rt.budget + 11584 ≤ c.n ∧ c.n ≤ (rspOf c.m).toNat ∧ (rspOf c.m).toNat + 8 ≤ 2 ^ 64 ∧ (rspOf c.m).toNat % 16 = 8 :=
  have h1 := hc.room.start
  have e : entryFrame = 976 := rfl
  ⟨by omega, hc.run.1.1, hc.run.1.2.1, hc.align⟩

theorem base_toNat (hc : c.Legal) : c.base.toNat = (rspOf c.m).toNat - 968 := by
  have := rsp_facts hc
  exact toNat_sub_of_le (S := 968) (by omega)

/-- An address in the frame, in numbers. -/
theorem frm_toNat (hc : c.Legal) {o : Nat} (ho : o ≤ 976) (h : o < 976 ∨ (rspOf c.m).toNat + 8 < 2 ^ 64) : (c.base + BitVec.ofNat 64 o).toNat = (rspOf c.m).toNat - 968 + o := by
  have := rsp_facts hc
  have := base_toNat hc
  rw [toNat_add_of_lt (by omega)]
  omega

theorem stk_iff (hc : c.Legal) : scratchRet c.m c.n q ↔ (rspOf c.m).toNat - c.n ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat + 8 :=
  have h := rsp_facts hc
  scratchRet_iff h.2.1 h.2.2.1

theorem low_iff (hc : c.Legal) : Low c q ↔ (rspOf c.m).toNat - c.n ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat - 968 := by
  have h := rsp_facts hc
  unfold Low
  rw [inRange_num (toNat_sub_of_le h.2.1) (by omega)]
  omega

theorem loc_iff (hc : c.Legal) : Loc c q ↔ ((rspOf c.m).toNat - 960 ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat - 936) ∨
    ((rspOf c.m).toNat - 904 ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat - 880) := by
  have h := rsp_facts hc
  have h1 := frm_toNat hc (o := 8) (by omega) (by omega)
  have h2 := frm_toNat hc (o := 64) (by omega) (by omega)
  unfold Loc
  rw [inRange_num h1 (by omega), inRange_num h2 (by omega)]
  omega

/-- A byte of the frame is the call's stack. -/
theorem frm_obj (hc : c.Legal) {o : Nat} (ho : o < 976) : scratchRet c.m c.n (c.base + BitVec.ofNat 64 o) := by
  have h := rsp_facts hc
  rw [stk_iff hc, frm_toNat hc (by omega) (.inl ho)]
  omega

theorem frame_obj (hc : c.Legal) (h : InRange c.base 976 q) : scratchRet c.m c.n q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h
  exact frm_obj hc hi

/-- The output and its buffer are off the stack. -/
theorem io_stk (hc : c.Legal) (h : Io c q) : ¬ scratchRet c.m c.n q :=
  h.elim (fun h ↦ (hc.out q h).2.1) fun h ↦ (hc.buffer q h).1

/-- No byte of the objects is in a GOT slot. -/
theorem obj_got (hc : c.Legal) (h : Obj c q) : ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
  rintro l hl i hi rfl
  rcases h with h | h
  · exact hc.run.2.2.2.2.2 l hl i hi h
  · exact hc.got _ (.inr h) l hl i hi (by unfold InRange; simp)

theorem loc_obj (hc : c.Legal) (h : Loc c q) : Obj c q := by
  have h0 := rsp_facts hc
  left
  rw [loc_iff hc] at h
  rw [stk_iff hc]
  omega

theorem wr_obj (hc : c.Legal) (hX : ∀ q, X q → Obj c q) (h : Wr c X q) : Obj c q := by
  have h0 := rsp_facts hc
  rcases h with h | h
  · left; rw [low_iff hc] at h; rw [stk_iff hc]; omega
  · exact hX q h

/-- The runtime's precondition at a state, for a call with `c.S` bytes of stack. -/
theorem Pt.rtPre (P : Pt c σ m) (hc : c.Legal) : RtPre c.rt (c.S + 8) σ m := by
  have h := rsp_facts hc
  have hb := base_toNat hc
  have hS : c.S = c.n - 976 := rfl
  have e : ∀ q, scratchRet m (c.S + 8) q → scratchRet c.m c.n q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [P.rsp]; omega) (by rw [P.rsp]; omega), P.rsp] at hq
    rw [stk_iff hc]
    omega
  refine ⟨⟨by rw [P.rsp]; omega, by rw [P.rsp]; omega, fun i hi ↦ (P.obj _ (.inl (e _ ?_))).1⟩, P.rt.1, P.rt.2.1, fun q hq ↦ (P.obj q (.inl (e q hq))).2, P.rt.2.2,
    fun l hl i hi hq ↦ hc.run.2.2.2.2.2 l hl i hi (e _ hq)⟩
  exact ProverAsm.Runtime.inRange_add hi

theorem Pt.align (P : Pt c σ m) (hc : c.Legal) : (rspOf m).toNat % 16 = 0 := by
  have h := rsp_facts hc
  have hb := base_toNat hc
  rw [P.rsp]
  omega

/-- **The frame** is data memory that does not wrap around. -/
theorem Pt.frame (P : Pt c σ m) (hc : c.Legal) : Mapped m.dmem c.base 976 ∧ NoWrap c.base 976 := by
  have h := rsp_facts hc
  have hb := base_toNat hc
  exact ⟨fun i hi ↦ (P.obj _ (.inl (frm_obj hc hi))).1, by unfold NoWrap; omega⟩

/-! ## The start -/

theorem Start.now (S : Start c σ1 m1 all X) : Now c σ1 m1 all X [] σ1 m1 where
  pt := S.pt
  eff := Frame.refl (S.pt.rtPre S.legal)
  live := rfl
  hole := HoleKept.refl _
  pfx := List.nil_prefix

/-- A byte of a block of `all` is data memory and not the runtime's. -/
theorem Start.blk (S : Start c σ1 m1 all X) {b : Blk} (hb : b ∈ all) (hq : InRange b.1 b.2 q) : (m1.dmem.get? q).isSome ∧ ¬ σ1.own q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
  exact ⟨(S.pt.rt.2.1.2.2 b (S.live b hb)).1 i hi, S.pt.rt.2.1.1 b (S.live b hb) i hi⟩

/-- **A byte that no step writes** and that is in no block given back. -/
theorem Now.get (N : Now c σ1 m1 all X d σ m) (h1 : (m1.dmem.get? q).isSome) (h2 : ¬ σ1.own q) (h3 : ¬ Wr c X q) (h4 : ¬ InBlocks d q) : m.dmem.get? q = m1.dmem.get? q :=
  N.eff.get_eq h2 h3 h4 h1

/-- No block given back has a byte of the objects. -/
theorem Now.obj_off (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) (h : Obj c q) : ¬ InBlocks d q := fun ⟨b, hb, hq⟩ ↦ S.off b (N.pfx.subset hb) q hq h

/-- **A byte of the frame that no step writes.** -/
theorem Now.frm (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {o : Nat} (ho : o < 976) (hX : ¬ X (c.base + BitVec.ofNat 64 o)) :
    m.dmem.get? (c.base + BitVec.ofNat 64 o) = m1.dmem.get? (c.base + BitVec.ofNat 64 o) := by
  have hs := frm_obj S.legal ho
  have h0 := rsp_facts S.legal
  obtain ⟨h1, h2⟩ := S.pt.obj _ (.inl hs)
  refine N.get h1 h2 (fun h ↦ ?_) (N.obj_off S (.inl hs))
  rcases h with h | h
  · rw [low_iff S.legal, frm_toNat S.legal (by omega) (.inl ho)] at h; omega
  · exact hX h

/-- **A byte of the output or its buffer that no step writes.** -/
theorem Now.out (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) (hq : Io c q) (hX : ¬ X q) : m.dmem.get? q = m1.dmem.get? q := by
  have hs := io_stk S.legal hq
  have h0 := rsp_facts S.legal
  obtain ⟨h1, h2⟩ := S.pt.obj _ (.inr hq)
  refine N.get h1 h2 (fun h ↦ ?_) (N.obj_off S (.inr hq))
  rcases h with h | h
  · rw [low_iff S.legal] at h; rw [stk_iff S.legal] at hs; omega
  · exact hX h

/-- **A byte of a block still to give back.** -/
theorem Now.blk (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {b : Blk} (hb : b ∈ all) (hd : b ∉ d) (hq : InRange b.1 b.2 q) : m.dmem.get? q = m1.dmem.get? q := by
  obtain ⟨h1, h2⟩ := S.blk hb hq
  refine N.get h1 h2 (fun h ↦ S.off b hb q hq (wr_obj S.legal S.io h)) ?_
  rintro ⟨b', hb', hq'⟩
  exact hd (ProverAsm.Runtime.liveApart_eq S.pt.rt.2.1 (S.live b hb) (S.live b' (N.pfx.subset hb')) hq hq' ▸ hb')

/-- A block still to give back is live. -/
theorem Now.mem (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {b : Blk} (hb : b ∈ all) (hd : b ∉ d) : b ∈ σ.live := by
  rw [N.live]
  exact mem_eraseAll (S.live b hb) hd

/-! ## The steps -/

/-- **A step that leaves the memory alone.** -/
theorem Now.same (N : Now c σ1 m1 all X d σ m) (hr : rspOf m' = rspOf m) (hd : m'.dmem = m.dmem) (hdf : m'.df = m.df) : Now c σ1 m1 all X d σ m' where
  pt := ⟨hr.trans N.pt.rsp, hdf.trans N.pt.df, by rw [hd]; exact N.pt.rt, by rw [hd]; exact N.pt.obj⟩
  eff := N.eff.congr hd
  live := N.live
  hole := fun p hp hn ↦ by rw [hd]; exact N.hole p hp hn
  pfx := N.pfx

/-- **A step that writes the frame's own words, the output or its buffer.** -/
theorem Now.write (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) (hr : rspOf m' = rspOf m) (hdf : m'.df = m.df) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (Wr c X)) : Now c σ1 m1 all X d σ m' := by
  have hw : ∀ q, Wr c X q → Obj c q := fun q ↦ wr_obj S.legal S.io
  have e := N.eff.ext hk hs (fun q h ↦ (N.pt.obj q (hw q h)).2) fun l hl i hi h ↦ obj_got S.legal (hw _ h) l hl i hi rfl
  refine ⟨⟨hr.trans N.pt.rsp, hdf.trans N.pt.df, e.rtAt, fun q hq ↦ ⟨hk q (N.pt.obj q hq).1, (N.pt.obj q hq).2⟩⟩, e.mono (fun _ h ↦ h.elim id id) fun _ h ↦ h, N.live, ?_, N.pfx⟩
  exact N.hole.trans (HoleKept.of_sameOutside hs fun q h ↦ (N.pt.obj q (hw q h)).1)

/-- **A call that gives the next blocks `ds` back**: `m` is the state at the call, `e` the callee's entry. -/
theorem Now.call (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {k i : Nat} {l : Label} {cs : MachineState} (e : Edge k i l m cs)
    (hp : d ++ ds <+: all) (hr : rspOf m' = rspOf m) (hdf : m'.df = false) (post : RtPostRel c.rt c.S σ σ' (InBlocks ds) (InBlocks ds) cs.data m')
    (hl : σ'.live = eraseAll ds σ.live) (hh : HoleKept cs.data m') : Now c σ1 m1 all X (d ++ ds) σ' m' := by
  have h0 := rsp_facts S.legal
  have hb := base_toNat S.legal
  have hS : c.S = c.n - 976 := rfl
  have hpre := N.pt.rtPre S.legal
  have slot : ∀ q, InRange (rspOf m - 8#64) 8 q → scratchRet m (c.S + 8) q := fun q hq ↦ slot_in hpre.1 hq
  have f1 : Frame c.rt σ σ (InRange (rspOf m - 8#64) 8) (fun _ ↦ False) m cs.data := Frame.of_writes hpre e.kept e.same slot
  have f2 := (N.eff.trans f1).trans (Frame.of_postRel post fun _ h ↦ h)
  have low1 : ∀ q, InRange (rspOf m - 8#64) 8 q → Low c q := fun q hq ↦ by
    rw [N.pt.rsp, inRange_num (toNat_sub_of_le (S := 8) (by omega)) (by omega)] at hq
    rw [low_iff S.legal]
    omega
  have low2 : ∀ q, scratch cs.data c.S q → Low c q := fun q hq ↦ by
    have e8 : (rspOf cs.data).toNat = c.base.toNat - 8 := by rw [e.rsp, N.pt.rsp]; exact toNat_sub_of_le (S := 8) (by omega)
    rw [scratch_iff (by omega)] at hq
    rw [low_iff S.legal]
    omega
  have eff : Frame c.rt σ1 σ' (Wr c X) (InBlocks (d ++ ds)) m1 m' := f2.mono (fun q h ↦ by
    rcases h with (h | h) | h
    · exact h
    · exact .inl (low1 q h)
    · exact .inl (low2 q h)) fun q h ↦ by
    rcases h with (⟨b, hb, h⟩ | h) | ⟨b, hb, h⟩
    · exact ⟨b, List.mem_append_left _ hb, h⟩
    · exact h.elim
    · exact ⟨b, List.mem_append_right _ hb, h⟩
  have off : ∀ q, Obj c q → ¬ InBlocks (d ++ ds) q := fun q hq ⟨b, hb, h⟩ ↦ S.off b (hp.subset hb) q h hq
  refine ⟨⟨hr.trans N.pt.rsp, hdf, eff.rtAt, fun q hq ↦ ?_⟩, eff, ?_, N.hole.trans ((HoleKept.of_sameOutside e.same fun q h ↦ mapped_of_scratchRet hpre.1 (slot q h)).trans hh), hp⟩
  · obtain ⟨h1, h2⟩ := S.pt.obj q hq
    refine ⟨eff.kept_at h1 h2 (off q hq), fun h ↦ ?_⟩
    rcases eff.2.2.2.2.1 q h with h | h | h
    · exact h2 h
    · exact not_isNone_of_isSome h1 h
    · exact off q hq h
  · rw [hl, N.live]
    simp only [eraseAll, List.foldl_append]

end

end ProverX64V3Clmul.Shim.ExecuteExit
