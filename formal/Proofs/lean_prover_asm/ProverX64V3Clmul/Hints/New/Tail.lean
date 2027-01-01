module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.New.Calls
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `GPow::new`: the table before it grows

From `b25` to `b29`: `Index::new` at RSP `8` (`b25`) and `64` (`b26`), the strides' header and the
64 powers copied into the local `GPow` (`b27`, `memcpy`), the two indices copied into it and `1`
indexed in `coarse` (`b28`, `Index::insert`): at `b29`, the local `GPow` holds `base` (`AtGP`).

- `InFr c lo hi`: the frame's bytes from `lo` to `hi`, as numbers.
- `blk_step`: a block's writes to the frame keep what the run keeps.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowNew ProverAsm.FieldE
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim wordAt_write load_word
  wordAt_of_copy)

@[expose] public section

variable [Host]

/-- The frame's bytes from `lo` to `hi`, as numbers. -/
def InFr (c : NCall) (lo hi : Nat) (q : BitVec 64) : Prop :=
  c.base.toNat + lo ≤ q.toNat ∧ q.toNat < c.base.toNat + hi

/-- None of the frame's ranges `R`. -/
def Avoid (c : NCall) (R : List (Nat × Nat)) (q : BitVec 64) : Prop := ∀ r ∈ R, ¬ InFr c r.1 r.2 q

/-- **Memory kept** from `d` to `d'` on the frame and the blocks `B`, but in the frame's ranges `R`. -/
def Agree (c : NCall) (B : List Region) (R : List (Nat × Nat)) (d d' : DataMem) : Prop :=
  ∀ q, (FrameByte c q ∨ InRegions B q) → Avoid c R q → d'.get? q = d.get? q


/-- The local `GPow`'s header: the strides' block `p` of capacity `1`, the two indices'. -/
def hdr0 (p : BitVec 64) (h1 h2 : IndexHdr) : GPowHdr := ⟨BitVec.ofNat 64 1, p, h1, h2⟩

/-- **At `b29`**: the local `GPow` holds `base` in the blocks the run handed out. -/
structure AtGP (k : Nat) (c : NCall) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b29Offset)
  rsp : rspOf st.data = c.base + 8#64
  df : st.data.df = false
  carry : ∃ σ h, NCarry c σ (h.blocks base) st.data ∧ GPowAt st.data.dmem c.loc h base ∧
    reg st.data .rbx = c.out ∧ reg st.data .r14 = reg c.m0 .rsi ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st.data r = reg c.m0 r

end

public section

variable [Host] {c : NCall}

theorem fr_off (C : NCtx c) {o : Nat} (ho : o < 1320) :
    (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := (frame_byte C ho).2

/-- A byte of the blocks is none of the frame's. -/
theorem NCarry.avoid (C : NCtx c) {σ : RtState} {B : List Region} {d : MachineData}
    (cr : NCarry c σ B d) {q : BitVec 64} (hq : InRegions B q) {R : List (Nat × Nat)}
    (hR : ∀ r ∈ R, r.2 ≤ 1320) : Avoid c R q := fun r hr ⟨h1, h2⟩ ↦ by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  have := hR r hr
  exact cr.blk_not_stk C hq (by rw [C.stk_iff]; omega)

/-- A frame byte at `o` avoids the ranges it is outside of. -/
theorem avoid_off (C : NCtx c) {o : Nat} (ho : o < 1320) {R : List (Nat × Nat)}
    (hR : ∀ r ∈ R, o < r.1 ∨ r.2 ≤ o) : Avoid c R (c.base + BitVec.ofNat 64 o) :=
  fun r hr ⟨h1, h2⟩ ↦ by rw [fr_off C ho] at h1 h2; have := hR r hr; omega

omit [Host] in
theorem Agree.mono {B B' : List Region} {R : List (Nat × Nat)} {d d' : DataMem}
    (h : Agree c B R d d') (hB : ∀ b ∈ B', b ∈ B) : Agree c B' R d d' := fun q hq ↦
  h q (hq.imp_right fun ⟨b, hb, hq⟩ ↦ ⟨b, hB b hb, hq⟩)

/-- A word in the frame at `o`, kept. -/
theorem word_keep (C : NCtx c) {B : List Region} {R : List (Nat × Nat)} {d d' : DataMem}
    (hag : Agree c B R d d') {o v : Nat} (h : WordAt d (c.base + BitVec.ofNat 64 o) 8 v)
    (hR : ∀ r ∈ R, o + 8 ≤ r.1 ∨ r.2 ≤ o) (ho : o + 8 ≤ 1320) :
    WordAt d' (c.base + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ by
    rw [add_off]
    exact hag _ (.inl (frame_byte C (by omega)).1)
      (avoid_off C (by omega) fun r hr ↦ by have := hR r hr; omega)

/-- A word of the blocks `B`, kept. -/
theorem blk_word_keep (C : NCtx c) {σ : RtState} {B : List Region} {d0 : MachineData}
    (cr : NCarry c σ B d0) {B' : List Region} (hB : ∀ b ∈ B', b ∈ B) {R : List (Nat × Nat)}
    (hR : ∀ r ∈ R, r.2 ≤ 1320) {d d' : DataMem} (hag : Agree c B' R d d') {a : BitVec 64}
    {n v : Nat} (h : WordAt d a n v) (hin : ∀ i < n, InRegions B' (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v :=
  h.of_agree fun i hi ↦ hag _ (.inr (hin i hi)) (cr.avoid C (by
    obtain ⟨b, hb, hq⟩ := hin i hi; exact ⟨b, hB b hb, hq⟩) hR)

/-- An `Index` in the frame at `o`, its blocks in `B`, kept. -/
theorem index_keep (C : NCtx c) {σ : RtState} {B : List Region} {d0 : MachineData}
    (cr : NCarry c σ B d0) {B' : List Region} (hB : ∀ b ∈ B', b ∈ B) {R : List (Nat × Nat)}
    (hR : ∀ r ∈ R, r.2 ≤ 1320) {d d' : DataMem} (hag : Agree c B' R d d') {o : Nat}
    {h : IndexHdr} {t : Index} (hx : IndexAt d (c.base + BitVec.ofNat 64 o) h t)
    (hRo : ∀ r ∈ R, o + 56 ≤ r.1 ∨ r.2 ≤ o) (ho : o + 56 ≤ 1320)
    (hhB : ∀ b ∈ h.blocks t.slots.size, b ∈ B') : IndexAt d' (c.base + BitVec.ofNat 64 o) h t :=
  IndexAt.of_agree hx fun q hq ↦ by
    rcases hq with hq | ⟨b, hb', hq⟩
    · obtain ⟨i, hi', rfl⟩ := inRange_elim hq
      simp only [indexBytes] at hi'
      rw [add_off]
      exact hag _ (.inl (frame_byte C (by omega)).1)
        (avoid_off C (by omega) fun r hr ↦ by have := hRo r hr; omega)
    · exact hag _ (.inr ⟨b, hhB b hb', hq⟩) (cr.avoid C ⟨b, hB b (hhB b hb'), hq⟩ hR)

/-- **A block's writes to the frame**, at `0` (the calls' return slot) and from `lo` to `hi`: the
run keeps what it kept. -/
theorem blk_step (C : NCtx c) {σ : RtState} {B : List Region} {d : MachineData}
    (cr : NCarry c σ B d) {env : Env} {S : SState} {d' : MachineData} (hm : Match env S d')
    (hwf : env.WF) (hm0 : env.mem0 = d.dmem) (hb0 : env.regions[0]? = some (c.base, 1320))
    {lo hi : Nat} (hhi : hi ≤ 1288)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ (lo ≤ w.off ∧ w.off + w.n ≤ hi))) :
    NCarry c σ B d' ∧ Agree c B [(0, 8), (lo, hi)] d.dmem d'.dmem := by
  have hag : ∀ q, ¬ InFr c 0 8 q → ¬ InFr c lo hi q → d'.dmem.get? q = d.dmem.get? q :=
    fun q h1 h2 ↦ by
      rw [← hm0]
      refine hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hbw, e1, e2⟩ ↦ ?_
      obtain ⟨hr, hn⟩ := hw w hw'
      rw [hr, hb0] at hbw
      cases hbw
      rcases hn with hn | ⟨hn1, hn2⟩
      · exact h1 ⟨by omega, by omega⟩
      · exact h2 ⟨by omega, by omega⟩
  have hb := C.base_toNat; have := C.T; have := C.top; have := c.N_eq
  refine ⟨cr.write C (fun q h ↦ ?_) fun q hq ↦ hag q (fun h ↦ hq (.inl ?_)) fun h ↦ hq (.inl ?_),
    fun q _ hq ↦ hag q (hq _ List.mem_cons_self) (hq _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · have := hm.kept hwf q
    rw [hm0] at this
    exact this h
  · obtain ⟨e1, e2⟩ := h; rw [C.inLoc_iff]; omega
  · obtain ⟨e1, e2⟩ := h; rw [C.inLoc_iff]; omega

omit [Host] in
theorem out1 {a b o n : Nat} (h : o + n ≤ a ∨ b ≤ o) : ∀ r ∈ [(a, b)], o + n ≤ r.1 ∨ r.2 ≤ o := by
  intro r hr; rw [List.mem_singleton] at hr; subst hr; exact h

omit [Host] in
theorem out2 {a b a' b' o n : Nat} (h : o + n ≤ a ∨ b ≤ o) (h' : o + n ≤ a' ∨ b' ≤ o) :
    ∀ r ∈ [(a, b), (a', b')], o + n ≤ r.1 ∨ r.2 ≤ o := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h
  · exact h'

/-- A byte of `P` and of `O`, blocks of the run: none. -/
theorem NCarry.not_both {σ : RtState} {P O : List Region} {d : MachineData}
    (cr : NCarry c σ (P ++ O) d) {q : BitVec 64} (hP : InRegions P q) (hO : InRegions O q) : False := by
  obtain ⟨b, hb, hq⟩ := hP
  obtain ⟨b', hb', hq'⟩ := hO
  have hp := (List.pairwise_cons.mp (List.pairwise_cons.mp cr.disj.2).2).2
  rw [List.pairwise_append] at hp
  exact ExtendProof.not_inRange_of_apart (cr.disj.1 b (by simp [hb])) (cr.disj.1 b' (by simp [hb']))
    (hp.2.2 b hb b' hb') hq hq'

omit [Host] in
/-- The local `GPow`'s word at `o`. -/
theorem loc_off (o : Nat) : c.loc + BitVec.ofNat 64 o = c.base + BitVec.ofNat 64 (128 + o) :=
  add_off _ _ _

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : NCall}

theorem ptr_eval {d : MachineData} {rs : List (BitVec 64 × Nat)} {v : Nat → BitVec 64}
    {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (Env.ofMachine d ((c.base, 1320) :: rs) v ret) =
      c.base + BitVec.ofNat 64 o := by
  show c.base + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

omit [Host] in
theorem memcpy_rt : ("memcpy" : Label) ∈ runtimeSyms := by decide

/-- A runtime GOT slot is apart from the frame. -/
theorem got_apart (C : NCtx c) {l : Label} (hl : l ∈ runtimeSyms) : Apart c.base 1320 (gotAddr l) 8 := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  have hgnw := (C.rtpre.2.2.2.2.1.1 l hl).2.1
  unfold NoWrap at hgnw
  exact apart_of_notIn (by decide) (by decide) (by unfold NoWrap; omega) fun i hi hin ↦
    C.rtpre.2.2.2.2.2 l hl i hi (by
      obtain ⟨he, hj⟩ := IndexNewProof.eq_add_of_inRange hin
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
      rw [C.stk_iff]
      omega)

/-- The environment at the tail's `memcpy`s: the frame, `memcpy`'s GOT slot, ghost `20` = `p`. -/
abbrev cpEnv (c : NCall) (d : MachineData) (p ret : BitVec 64) : Env :=
  Env.ofMachine d [(c.base, 1320), (gotAddr "memcpy", 8)] (fun _ ↦ p) ret

theorem cpEnv_wf (C : NCtx c) {σ : RtState} {B : List Region} {d : MachineData}
    (cr : NCarry c σ B d) (p ret : BitVec 64) : (cpEnv c d p ret).WF := by
  have hfw := frEnv_wf C cr ret
  have hg := (cr.fr.2.2.2.2.2.1.1 "memcpy" memcpy_rt)
  refine Env.wf_of ⟨⟨hfw.mapped 0 _ _ rfl, hfw.noWrap 0 _ _ rfl⟩, ⟨hg.1.1, hg.2.1⟩, trivial⟩
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact got_apart C memcpy_rt)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))

theorem cpEnv_match {σ : RtState} {B : List Region} {d : MachineData} (cr : NCarry c σ B d)
    (hr : rspOf d = c.base + 8#64) {p : BitVec 64} (hp : reg d .r15 = p) (ret : BitVec 64) :
    Match (cpEnv c d p ret) cpyS d := by
  have hb := match_ofMachine (m := d) (regions := [(c.base, 1320), (gotAddr "memcpy", 8)])
    (vars := fun _ ↦ p) (ret := ret) (sregions := [1320, 8]) (known := [(.rsp, .ptr 0 8), (.r15, .var 20)])
    (labels := []) (bounds := []) (aliases := [(.label "memcpy@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
    ⟨hr.trans (ptr_eval 8).symm, hp, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hb.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcpy")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    using IndexNewProof.got_byte cr.fr.2.2.2.2.2.1 memcpy_rt hi

omit [Host] in
/-- An agreement from a call's `(o, o + 56)`. -/
theorem agree_of_call {B : List Region} {d d' : DataMem} {o : Nat}
    (h : ∀ q, FrameByte c q ∨ InRegions B q →
      (c.base.toNat + o ≤ q.toNat → q.toNat < c.base.toNat + o + 56 → False) → d'.get? q = d.get? q) :
    Agree c B [(o, o + 56)] d d' := fun q hq ha ↦
  h q hq fun h1 h2 ↦ ha _ List.mem_cons_self ⟨h1, by omega⟩

/-- **From `b25` to `b29`**, or a stop. -/
theorem tail_step (hp : Placed code k) (C : NCtx c)
    (hidx : IndexNewIn c.run (c.T + 80)) (hins : ExtendProof.InsertIn c.run AllocAbort (c.T + 32)) {st : MachineState} (H : AtTail k c st) :
    Eventually c.run.tr (fun st' ↦ AllocAbort st' ∨ AtGP k c st') st := by
  obtain ⟨hpc, hrsp, hdf, σ, p, cr, rg, hp1, hpows⟩ := H
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have hstop : ∀ st', AllocAbort st' →
      Eventually c.run.tr (fun st' ↦ AllocAbort st' ∨ AtGP k c st') st' :=
    fun st' h ↦ .done _ (.inl h)
  have hpB : ∀ i < 8, InRegions [(p, 8)] (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ ⟨_, List.mem_cons_self, inRange_off0 hi⟩
  -- `b25`: `Index::new(RSP + 8)`.
  let ret25 := (Host.addrOf (k + b25Offset + b25.length)).toBitVec
  have hwf := frEnv_wf C cr ret25
  refine run_blk C.ok.toOk (b25_in_code.trans hp.1 (List.cons_ne_nil _ _)) q25.run hwf (.cons C.frIn .nil) (fun _ _ ↦ rfl) hpc
    (frEnv_match hrsp ret25) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q25_exit] at hpc1
  obtain ⟨hrsp1, hrdi1, hkr1⟩ := q25_regs
  obtain ⟨cr1, ag1⟩ := blk_step C cr hm1 hwf rfl rfl (lo := 0) (hi := 0) (by decide) fun w hw ↦ by
    rw [q25_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, .inl (by decide)⟩
  have rg1 := rg.blk fun r hr ↦ hm1.regs _ _ (hkr1 r hr)
  have ersp1 : rspOf st1.data = c.base :=
    (hm1.regs _ _ hrsp1).trans ((ptr_eval (rs := []) 0).trans (BitVec.add_zero _))
  refine index_call C hidx (o := 16) (by decide) (by decide) cr1 ersp1
    ((hm1.regs _ _ hrdi1).trans (ptr_eval (rs := []) 16)) (hdf1.trans hdf) hpc1 hstop
    fun st2 σ2 h1 hpc2 hrsp2 hdf2 cr2 hix1 hsv2 hag2 ↦ ?_
  have ag2 := agree_of_call hag2
  -- `b26`: `Index::new(RSP + 64)`.
  let ret26 := (Host.addrOf (k + b26Offset + b26.length)).toBitVec
  have hwf2 := frEnv_wf C cr2 ret26
  refine run_blk C.ok.toOk (b26_in_code.trans hp.1 (List.cons_ne_nil _ _)) q26.run hwf2 (.cons C.frIn .nil) (fun _ _ ↦ rfl)
    (by rw [hpc2, Nat.add_assoc, b25_next]) (frEnv_match hrsp2 ret26) fun st3 hm3 hpc3 hdf3 ↦ ?_
  rw [q26_exit] at hpc3
  obtain ⟨hrsp3, hrdi3, hkr3⟩ := q26_regs
  obtain ⟨cr3, ag3⟩ := blk_step C cr2 hm3 hwf2 rfl rfl (lo := 0) (hi := 0) (by decide) fun w hw ↦ by
    rw [q26_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, .inl (by decide)⟩
  have rg3 := (rg1.call hsv2).blk fun r hr ↦ hm3.regs _ _ (hkr3 r hr)
  have ersp3 : rspOf st3.data = c.base :=
    (hm3.regs _ _ hrsp3).trans ((ptr_eval (rs := []) 0).trans (BitVec.add_zero _))
  refine index_call C hidx (o := 72) (by decide) (by decide) cr3 ersp3
    ((hm3.regs _ _ hrdi3).trans (ptr_eval (rs := []) 72)) (hdf3.trans hdf2) hpc3 hstop
    fun st4 σ4 h2 hpc4 hrsp4 hdf4 cr4 hix2 hsv4 hag4 ↦ ?_
  have ag4 := agree_of_call hag4
  have rg4 := rg3.call hsv4
  -- The facts so far, at `st4`.
  set B2 := [(p, 8)] ++ h1.blocks 16 with hB2
  set B4 := B2 ++ h2.blocks 16 with hB4
  have m2 : ∀ b ∈ B2, b ∈ B4 := fun b hb' ↦ List.mem_append_left _ hb'
  have m1 : ∀ b ∈ [(p, 8)], b ∈ B2 := fun b hb' ↦ List.mem_append_left _ hb'
  have m14 : ∀ b ∈ [(p, 8)], b ∈ B4 := fun b hb' ↦ m2 b (m1 b hb')
  have mh1 : ∀ b ∈ h1.blocks 16, b ∈ B2 := fun b hb' ↦ List.mem_append_right _ hb'
  have mh2 : ∀ b ∈ h2.blocks 16, b ∈ B4 := fun b hb' ↦ List.mem_append_right _ hb'
  have R0 : ∀ r ∈ [((0 : Nat), (8 : Nat)), (0, 0)], r.2 ≤ 1320 := by decide
  have hp4 : WordAt st4.data.dmem p 8 1 :=
    blk_word_keep C cr4 m14 (by decide) (ag4.mono m1) (blk_word_keep C cr3 m1 (by decide) (ag3.mono m1)
      (blk_word_keep C cr2 m1 (by decide) ag2 (blk_word_keep C cr1 (fun _ h ↦ h) R0 ag1 hp1 hpB) hpB) hpB) hpB
  have hpows4 : ∀ j < 64, WordAt st4.data.dmem (powW c j) 8 (g ^ j).lane.toNat := fun j hj ↦ by
    exact word_keep C ag4 (word_keep C ag3 (word_keep C ag2 (word_keep C ag1 (hpows j hj)
      (out2 (by omega) (by omega)) (by omega)) (out1 (by omega)) (by omega))
      (out2 (by omega) (by omega)) (by omega)) (out1 (by omega)) (by omega)
  have hix1' : IndexAt st4.data.dmem (c.base + BitVec.ofNat 64 16) h1 Index.new :=
    index_keep C cr4 m2 (by decide) (ag4.mono (fun b h ↦ h))
      (index_keep C cr3 (fun b h ↦ h) R0 (ag3.mono fun b h ↦ h) hix1 (by decide) (by decide) mh1)
      (by decide) (by decide) mh1
  -- `b27`: the strides' header, `memcpy` of the powers.
  let ret27 := (Host.addrOf (k + b27Offset + b27.length)).toBitVec
  have hwf4 := cpEnv_wf C cr4 p ret27
  refine run_blkRo C.ok.toOk [1] (b27_in_code.trans hp.1 (List.cons_ne_nil _ _)) q27_ro hwf4 rfl
    (.cons C.frIn (.cons (C.ok.has_got memcpy_rt (by decide) (by decide)) .nil)) (fun _ _ ↦ rfl)
    (by rw [hpc4, Nat.add_assoc, b26_next]) (cpEnv_match cr4 hrsp4 rg4.r15 ret27)
    fun st5 hm5 hpc5 hdf5 ↦ ?_
  rw [q27_exit] at hpc5
  obtain ⟨hrsp5, hrdi5, hrsi5, hrdx5, hr155, hkr5⟩ := q27_regs
  obtain ⟨cr5, ag5⟩ := blk_step C cr4 hm5 hwf4 rfl rfl (lo := 128) (hi := 152) (by decide) fun w hw ↦ by
    rw [q27_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
  obtain ⟨w128, w136, w144⟩ := q27_w
  have hh128 : WordAt st5.data.dmem (c.base + BitVec.ofNat 64 128) 8 1 :=
    wordAt_write hm5 (r := 0) (o := 128) rfl (by decide) w128
  have hh136 : WordAt st5.data.dmem (c.base + BitVec.ofNat 64 136) 8 p.toNat :=
    wordAt_write hm5 (r := 0) (o := 136) rfl (by decide) w136
  have hh144 : WordAt st5.data.dmem (c.base + BitVec.ofNat 64 144) 8 1 :=
    wordAt_write hm5 (r := 0) (o := 144) rfl (by decide) w144
  have R5 : ∀ r ∈ [((0 : Nat), (8 : Nat)), (128, 152)], r.2 ≤ 1320 := by decide
  have hp5 := blk_word_keep C cr5 (fun _ h ↦ h) R5 ag5 hp4 (fun i hi ↦ ⟨_, m14 _ List.mem_cons_self,
    inRange_off0 hi⟩)
  have hix1'5 := index_keep C cr5 (fun _ h ↦ h) R5 ag5 hix1' (by decide) (by decide) fun b h ↦ m2 b (mh1 b h)
  have hix2'5 := index_keep C cr5 (fun _ h ↦ h) R5 ag5 hix2 (by decide) (by decide) mh2
  have rg5 : Regs c p st5.data :=
    ⟨(hm5.regs _ _ (hkr5 .rbx (by simp))).trans rg4.rbx, (hm5.regs _ _ (hkr5 .r14 (by simp))).trans rg4.r14,
      hm5.regs _ _ hr155, fun r hr ↦ (hm5.regs _ _ (hkr5 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))).trans (rg4.keep r hr)⟩
  have ersp5 : rspOf st5.data = c.base :=
    (hm5.regs _ _ hrsp5).trans ((ptr_eval 0).trans (BitVec.add_zero _))
  have hloc := fun (o n : Nat) (hon : o + n ≤ 1320) (i : Nat) (hi : i < n) ↦
    cr5.stk_mapped C (q := c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) (by
      rw [add_off]; exact (frame_byte C (by omega)).1.1)
  refine memcpy_call C cr5 (hno := fun i hi ↦ cr5.stk_not_own C (by rw [add_off]; exact (frame_byte C (by omega)).1.1)) ersp5 (hdf5.trans hdf4) (dst := c.base + BitVec.ofNat 64 264)
    (src := c.base + BitVec.ofNat 64 776) (n := 512)
    ((hm5.regs _ _ hrdi5).trans (ptr_eval 264)) ((hm5.regs _ _ hrsi5).trans (ptr_eval 776))
    (by rw [show reg st5.data .rdx = _ from hm5.regs _ _ hrdx5]; rfl)
    (hloc 264 512 (by decide)) (hloc 776 512 (by decide))
    (by unfold NoWrap; rw [fr_off C (by decide)]; omega)
    (by unfold NoWrap; rw [fr_off C (by decide)]; omega)
    (by unfold Apart; rw [fr_off C (by decide), fr_off C (by decide)]; omega)
    (by unfold Apart; rw [fr_off C (by decide)]; omega) (fun q hq ↦ (C.fr_mine (by decide) q hq _).1)
    (fun q hq ↦ (C.fr_mine (by decide) q hq _).2) (by rw [fr_off C (by decide)]; omega) hpc5
    fun st6 hpc6 hrsp6 hdf6 hsv6 hk6 hcp6 hso6 ↦ ?_
  -- After the copy.
  have hfr6 : ∀ q, FrameByte c q ∨ InRegions B4 q → ¬ scratch st5.data c.S q := fun q hq hs ↦ by
    rw [scratch_iff (by rw [ersp5]; omega), ersp5] at hs
    rcases hq with hq | hq
    · exact absurd hq.2 (by omega)
    · exact cr5.blk_not_stk C hq (by rw [C.stk_iff]; omega)
  have ag6 : Agree c B4 [(264, 776)] st5.data.dmem st6.data.dmem := fun q hq ha ↦
    hso6 q (fun hin ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_elim hin
      rw [add_off] at ha
      exact ha _ List.mem_cons_self ⟨by rw [fr_off C (by omega)]; omega,
        by rw [fr_off C (by omega)]; omega⟩) (hfr6 q hq)
  have cr6 : NCarry c σ4 B4 st6.data := cr5.write C hk6 fun q hq ↦ by
    by_cases hin : InRange (c.base + BitVec.ofNat 64 264) 512 q
    · exact absurd (.inl (by
        obtain ⟨i, hi, rfl⟩ := inRange_elim hin
        rw [C.inLoc_iff, add_off, fr_off C (by omega)]; omega)) hq
    · refine hso6 q hin fun hs ↦ hq (.inl ?_)
      rw [scratch_iff (by rw [ersp5]; omega), ersp5] at hs
      rw [C.inLoc_iff]; omega
  have R6 : ∀ r ∈ [((264 : Nat), (776 : Nat))], r.2 ≤ 1320 := by decide
  have hfirst : ∀ i < 64, WordAt st6.data.dmem (c.base + BitVec.ofNat 64 (264 + 8 * i)) 8
      (g ^ i).lane.toNat := fun i hi ↦ by
    rw [← add_off c.base 264 (8 * i)]
    refine wordAt_of_copy hcp6 ?_ (by omega)
    rw [add_off]
    exact word_keep C ag5 (hpows4 i hi) (out2 (by omega) (by omega)) (by omega)
  -- `b28`: the indices copied, `insert(coarse, 1, 0)`.
  have rg6 := rg5.call hsv6
  have hrsp6' : rspOf st6.data = c.base + 8#64 := by rw [hrsp6]
  let ret28 := (Host.addrOf (k + b28Offset + b28.length)).toBitVec
  have hwf6 := frEnv_wf C cr6 ret28
  refine run_blk C.ok.toOk (b28_in_code.trans hp.1 (List.cons_ne_nil _ _)) q28.run hwf6 (.cons C.frIn .nil) (fun _ _ ↦ rfl)
    (by rw [hpc6, Nat.add_assoc, b27_next]) (frEnv_match hrsp6' ret28) fun st7 hm7 hpc7 hdf7 ↦ ?_
  rw [q28_exit] at hpc7
  obtain ⟨hrsp7, hrdi7, hrsi7, hrdx7, hkr7⟩ := q28_regs
  obtain ⟨cr7, ag7⟩ := blk_step C cr6 hm7 hwf6 rfl rfl (lo := 152) (hi := 264) (by decide) q28_where
  have R7 : ∀ r ∈ [((0 : Nat), (8 : Nat)), (152, 264)], r.2 ≤ 1320 := by decide
  -- The two `Index`es at `st6`, and their copies.
  have hix1'6 := index_keep C cr6 (fun _ h ↦ h) R6 ag6 hix1'5 (by decide) (by decide) fun b h ↦ m2 b (mh1 b h)
  have hix2'6 := index_keep C cr6 (fun _ h ↦ h) R6 ag6 hix2'5 (by decide) (by decide) mh2
  have hcw : ∀ (dst src : Nat), dst = 152 + (src - 16) → 16 ≤ src → src + 8 ≤ 128 → (src - 16) % 8 = 0 →
      ∀ v, WordAt st6.data.dmem (c.base + BitVec.ofNat 64 src) 8 v →
        WordAt st7.data.dmem (c.base + BitVec.ofNat 64 dst) 8 v := by
    intro dst src hd hs1 hs2 hs3 v hv
    refine copy_word hm7 rfl (by omega) (fun i hi ↦ ?_) hv
    have := q28_copy (src - 16 + i) (by omega)
    rw [show 152 + (src - 16 + i) = dst + i by omega,
      show 16 + 8 * ((src - 16 + i) / 8) = src by omega, show (src - 16 + i) % 8 = i by omega] at this
    exact this
  have hidx1 : IndexAt st7.data.dmem (c.base + BitVec.ofNat 64 152) h1 Index.new :=
    NewProof.IndexAt.of_words (a := c.base + BitVec.ofNat 64 16) hix1'6 (fun j v hj hw ↦ by
      rw [add_off] at hw ⊢
      exact hcw (152 + 8 * j) (16 + 8 * j) (by omega) (by omega) (by omega) (by omega) v hw)
      fun q ⟨b, hb', hq⟩ ↦ ag7 q (.inr ⟨b, m2 _ (mh1 _ hb'), hq⟩)
        (cr7.avoid C ⟨b, m2 _ (mh1 _ hb'), hq⟩ R7)
  have hidx2 : IndexAt st7.data.dmem (c.base + BitVec.ofNat 64 208) h2 Index.new :=
    NewProof.IndexAt.of_words (a := c.base + BitVec.ofNat 64 72) hix2'6 (fun j v hj hw ↦ by
      rw [add_off] at hw ⊢
      exact hcw (208 + 8 * j) (72 + 8 * j) (by omega) (by omega) (by omega) (by omega) v hw)
      fun q ⟨b, hb', hq⟩ ↦ ag7 q (.inr ⟨b, mh2 _ hb', hq⟩) (cr7.avoid C ⟨b, mh2 _ hb', hq⟩ R7)
  -- The header and the powers at `st7`.
  have hh128' := word_keep C ag7 (word_keep C ag6 hh128 (out1 (by omega)) (by omega))
    (out2 (by omega) (by omega)) (by omega)
  have hh136' := word_keep C ag7 (word_keep C ag6 hh136 (out1 (by omega)) (by omega))
    (out2 (by omega) (by omega)) (by omega)
  have hh144' := word_keep C ag7 (word_keep C ag6 hh144 (out1 (by omega)) (by omega))
    (out2 (by omega) (by omega)) (by omega)
  have hfirst' : ∀ i < 64, WordAt st7.data.dmem (c.base + BitVec.ofNat 64 (264 + 8 * i)) 8
      (g ^ i).lane.toNat := fun i hi ↦
    word_keep C ag7 (hfirst i hi) (out2 (by omega) (by omega)) (by omega)
  have hp7 := blk_word_keep C cr7 m14 R7 (ag7.mono m14)
    (blk_word_keep C cr6 m14 R6 (ag6.mono m14) hp5 (fun i hi ↦ ⟨_, List.mem_cons_self, inRange_off0 hi⟩))
    (fun i hi ↦ ⟨_, List.mem_cons_self, inRange_off0 hi⟩)
  have rg7 := rg6.blk fun r hr ↦ hm7.regs _ _ (hkr7 r hr)
  have ersp7 : rspOf st7.data = c.base :=
    (hm7.regs _ _ hrsp7).trans ((ptr_eval (rs := []) 0).trans (BitVec.add_zero _))
  have erdi7 : reg st7.data .rdi = c.base + BitVec.ofNat 64 208 :=
    (hm7.regs _ _ hrdi7).trans (ptr_eval (rs := []) 208)
  have hkey : (⟨UInt64.ofBitVec (reg st7.data .rsi)⟩ : K) = 1 := by
    rw [show reg st7.data .rsi = _ from hm7.regs _ _ hrsi7]
    rfl
  have hexp : ((reg st7.data .rdx).setWidth 32).toNat = 0 := by
    rw [show reg st7.data .rdx = _ from hm7.regs _ _ hrdx7]
    rfl
  -- `insert(coarse, 1, 0)`.
  have e : c.T + 32 + insertFrame = c.S := by rw [c.S_eq]; rfl
  obtain ⟨hwf0, hm0⟩ := Index.WF.new
  have hpre : InsertPre c.rt (c.T + 32) σ4 h2 Index.new st7.data := by
    unfold InsertPre
    rw [e, erdi7]
    refine ⟨cr7.rtPre C ersp7, (by call_rule hdf7.trans hdf6),
      by have := C.hT; simp only [insertFrame]; omega, hidx2, hwf0,
      cr7.heapOk C ersp7 (o := 208) (n := 56) (by decide) (by decide) (by decide) ?_, ?_, ?_⟩
    · exact List.sublist_append_right _ _
    · rw [hkey]; exact one_ne_zero
    · rw [hkey]; exact hm0 1
  refine fnS_then hpc7 (hins σ4 h2 Index.new (by simp [Index.new])) ⟨hpre, by rw [erdi7]; exact C.fr_mine (n := 56) (by decide)⟩
    (C.onStk ersp7 (Nat.le_of_eq e)) (fun st8 hpc8 hrsp8 hpost ↦ ?_) hstop
  unfold InsertPost at hpost
  rw [e, erdi7] at hpost
  obtain ⟨hdf8, σ8, h2', hrt8, hown8, hix8, hswap8, -, hmv8, hhk8⟩ := hpost
  rw [hkey, hexp] at hix8 hswap8 hmv8
  have hn' : 0 < (Index.new.insert 1 0).slots.size :=
    Nat.lt_of_lt_of_le (by decide) (insert_size Index.new 1 0)
  obtain ⟨hlive, hNp, hNpos⟩ := idx_blocks hrt8.2.2.1 hswap8 hn'
  have cr8 := cr7.call (P := B2) (O := h2.blocks 16) (N := h2'.blocks (Index.new.insert 1 0).slots.size)
    (Q := []) C ersp7 hrt8 (fun _ h ↦ ⟨h, .inr h⟩) (fun q hq ↦ hq.elim (fun hq ↦ .inl ⟨by
        obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        simp only [indexBytes] at hi
        rw [C.inLoc_iff, add_off, fr_off C (by omega)]; omega,
        hown8 q ⟨_, List.mem_singleton_self _, hq⟩⟩) .inr) (by simp [hB4]) hlive hswap8 hmv8 hNp hNpos
    hhk8
  have ag8 : Agree c B2 [(208, 264)] st7.data.dmem st8.data.dmem := fun q hq ha ↦
    cr7.agree C ersp7 hrt8 (hq.imp_right fun ⟨b, hb', hq⟩ ↦ ⟨b, m2 b hb', hq⟩) fun hG ↦ by
      rcases hG with hG | hG
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hG
        simp only [indexBytes] at hi
        rw [add_off] at ha
        exact ha _ List.mem_cons_self ⟨by rw [fr_off C (by omega)]; omega,
          by rw [fr_off C (by omega)]; omega⟩
      · rcases hq with hq | hq
        · obtain ⟨b, hb', hq'⟩ := hG
          exact cr7.blk_not_stk C ⟨b, mh2 b hb', hq'⟩ hq.1
        · exact cr7.not_both hq hG
  -- At `b29`: the local `GPow` holds `base`.
  have rg8 := rg7.call hrt8.1.1
  have R8 : ∀ r ∈ [((208 : Nat), (264 : Nat))], r.2 ≤ 1320 := by decide
  have mB2 : ∀ b ∈ B2, b ∈ B2 ++ h2'.blocks (Index.new.insert 1 0).slots.size ++ [] :=
    fun b hb' ↦ by simp [hb']
  have hbl : (hdr0 p h1 h2').blocks base =
      B2 ++ h2'.blocks (Index.new.insert 1 0).slots.size ++ [] := by
    simp [GPowHdr.blocks, hdr0, base, hB2, Index.new]
  refine .done _ (.inr ⟨hpc8.trans (by rw [Nat.add_assoc, b28_next]), by rw [hrsp8, ersp7],
    hdf8, σ8, hdr0 p h1 h2', hbl ▸ cr8, ?_, rg8.rbx, rg8.r14, rg8.keep⟩)
  have w128 := word_keep C ag8 hh128' (out1 (by omega)) (by omega)
  have w136 := word_keep C ag8 hh136' (out1 (by omega)) (by omega)
  have w144 := word_keep C ag8 hh144' (out1 (by omega)) (by omega)
  have v136 : WordAt st8.data.dmem (c.loc + 8#64) 8 p.toNat := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, loc_off 8]; exact w136
  have v144 : WordAt st8.data.dmem (c.loc + 16#64) 8 1 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, loc_off 16]; exact w144
  refine ⟨⟨w128, v136, v144, by simp [base, hdr0]⟩, by simp [hdr0], fun j hj ↦ ?_, ?_, ?_, by simp [base, stride_eq], fun i hi ↦ ?_⟩
  · obtain rfl : j = 0 := by simpa [base] using hj
    have := blk_word_keep C cr8 mB2 R8 ag8 hp7 (fun i hi ↦ ⟨_, m1 _ List.mem_cons_self,
      inRange_off0 hi⟩)
    have e0 : p + BitVec.ofNat 64 (8 * 0) = p := BitVec.add_zero p
    show WordAt _ (p + BitVec.ofNat 64 (8 * 0)) 8 1
    rw [e0]; exact this
  · rw [loc_off, show 128 + indexOff = 152 from rfl]
    exact index_keep C cr8 mB2 R8 ag8 hidx1 (out1 (by omega)) (by omega) mh1
  · rw [loc_off, show 128 + coarseOff = 208 from rfl]; exact hix8
  · have hi' : i < 64 := by simpa [base, stride_eq] using hi
    rw [loc_off, show 128 + (firstOff + 8 * i) = 264 + 8 * i by simp only [firstOff]; omega]
    have := word_keep C ag8 (hfirst' i hi') (out1 (by omega)) (by omega)
    simpa [base, stride_eq] using this

end

end ProverX64V3Clmul.Hints.NewProof
