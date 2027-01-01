module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Closure.Run
public import ProverX64V3Clmul.Hints.LogMiss.Index
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `TABLE`'s closure: calls from the frame's base

- `frEnv`: the frame as region 0, its 1384 bytes.
- `CCarry.agree`: a byte of the frame above its base, or of the blocks, none of a callee's gifts,
  is kept across the call; `CCarry.agree_g`: the slot and `TABLE`, none of its gifts.
- `memcpy_call`: `memcpy` from the frame's base.
- `insert_call`: `Index::insert` on the local `GPow`'s `index`: the `GPow` with the key inserted.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim not_inRange_of_apart apart_of_pred
  )
open ProverX64V3Clmul.Hints.NewProof (handed_mono idx_blocks)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {c : CCall}

/-- A byte of the frame: on the entry's stack, above the frame's base. -/
@[expose] def FrameByte (c : CCall) (q : BitVec 64) : Prop :=
  scratchRet c.m0 c.N q ∧ c.base.toNat ≤ q.toNat

theorem frame_byte (C : CCtx c) {j : Nat} (hj : j < 1384) :
    FrameByte c (c.base + BitVec.ofNat 64 j) ∧
      (c.base + BitVec.ofNat 64 j).toNat = c.base.toNat + j := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  have e : (c.base + BitVec.ofNat 64 j).toNat = c.base.toNat + j := toNat_add_of_lt (by omega)
  exact ⟨⟨by rw [C.stk_iff, e]; omega, by omega⟩, e⟩

/-- A byte of the range at the frame's `o` is a byte of the frame. -/
theorem frame_of_inRange (C : CCtx c) {o n : Nat} (hon : o + n ≤ 1384) {q : BitVec 64}
    (hq : InRange (c.base + BitVec.ofNat 64 o) n q) : FrameByte c q := by
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  rw [add_off]
  exact (frame_byte C (by omega)).1

namespace CCarry

variable {σ : RtState} {B : List Region} {d : MachineData}

/-- **A byte kept across a call** from the frame's base: of the frame or of the blocks, none of the
callee's gifts. -/
theorem agree (C : CCtx c) (cr : CCarry c σ B d) (hr : rspOf d = c.base) {σ' : RtState}
    {d' : MachineData} {G Gr : BitVec 64 → Prop} (hpost : RtPostRel c.rt c.S σ σ' G Gr d d') {q : BitVec 64}
    (hq : FrameByte c q ∨ InRegions B q) (hG : ¬ G q) : d'.dmem.get? q = d.dmem.get? q := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1376 := by rw [hr, hb]
  refine hpost.2.2.2.1 q fun h ↦ ?_
  rcases h with h | h | h | h
  · rcases hq with hq | hq
    · exact cr.stk_not_own C hq.1 h
    · exact cr.blk_not_own hq h
  · rw [scratch_iff (by omega), hrd] at h
    rcases hq with hq | hq
    · have := hq.2; omega
    · exact cr.blk_not_stk C hq (by rw [C.stk_iff]; omega)
  · exact hG h
  · rcases hq with hq | ⟨b, hb', hq⟩
    · exact not_isNone_of_isSome (cr.stk_mapped C hq.1) h
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact not_isNone_of_isSome ((cr.live b hb').2.1 i hi) h

/-- **The slot and `TABLE` kept across a call** from the frame's base that does not give them. -/
theorem agree_g (C : CCtx c) (cr : CCarry c σ B d) (hr : rspOf d = c.base) {σ' : RtState}
    {d' : MachineData} {G Gr : BitVec 64 → Prop} (hpost : RtPostRel c.rt c.S σ σ' G Gr d d') {q : BitVec 64}
    (hq : Gc c q) (hG : ¬ G q) : d'.dmem.get? q = d.dmem.get? q := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1376 := by rw [hr, hb]
  refine hpost.2.2.2.1 q fun h ↦ ?_
  rcases h with h | h | h | h
  · exact cr.g_not_own C hq h
  · rw [scratch_iff (by omega), hrd] at h
    exact C.g_not_stk hq (by rw [C.stk_iff]; omega)
  · exact hG h
  · rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact not_isNone_of_isSome (cr.slot_mapped C i hi) h
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact not_isNone_of_isSome
        (cr.tab_mapped C i (by simp only [giantOff, tableBytes] at hi ⊢; omega)) h

end CCarry

/-- The frame's environment at a state `d`: region 0 the frame. -/
abbrev frEnv (c : CCall) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(c.base, 1384)] (fun _ ↦ 0) ret

theorem frEnv_wf (C : CCtx c) {σ : RtState} {B : List Region} {d : MachineData}
    (cr : CCarry c σ B d) (ret : BitVec 64) : (frEnv c d ret).WF := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  refine Env.wf_of ⟨⟨fun i hi ↦ cr.stk_mapped C ?_, ?_⟩, trivial⟩
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  · show scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 i)
    have hi' : i < 1384 := hi
    rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
  · show c.base.toNat + 1384 ≤ 2 ^ 64; omega

theorem frEnv_match {d : MachineData} (hr : rspOf d = c.base + 8#64) (ret : BitVec 64) :
    Match (frEnv c d ret) frS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans (by simp [Sym.eval, Env.base_ofMachine_eq]), trivial⟩
    trivial trivial trivial

end

/-! ## `memcpy` -/

public section

variable [Host] {c : CCall}

/-- **`memcpy(dst, src, n)`** from the frame's base. -/
theorem memcpy_call (C : CCtx c) {σ : RtState} {B : List Region}
    {st : MachineState} (cr : CCarry c σ B st.data) (hr : rspOf st.data = c.base)
    (hdf : st.data.df = false) {dst src : BitVec 64} {n : Nat} (hrdi : reg st.data .rdi = dst)
    (hrsi : reg st.data .rsi = src) (hrdx : (reg st.data .rdx).toNat = n)
    (hmd : Mapped st.data.dmem dst n) (hms : Mapped st.data.dmem src n) (hnd : NoWrap dst n) (hno : ∀ i < n, ¬ σ.own (dst + BitVec.ofNat 64 i))
    (hns : NoWrap src n) (hds : Apart dst n src n) (hdr : Apart dst n c.base 8)
    (hrd : ∀ q, InRange src n q → c.run.Rd st.data.dmem q) (hwr : ∀ q, InRange dst n q → c.run.Wr st.data.dmem q)
    (hdst : c.base.toNat ≤ dst.toNat ∨ dst.toNat + n ≤ (rspOf c.m0).toNat - c.N) {env : Env}
    {next : Int64} (hpc : PcOk env (.call "memcpy") next st) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → rspOf st'.data = c.base + 8#64 → st'.data.df = false →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Kept st.data.dmem st'.data.dmem → BytesAt st'.data.dmem dst (bytesOf st.data.dmem src n) →
      (∀ q, ¬ InRange dst n q → ¬ scratch st.data c.S q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually c.run.tr R st') :
    Eventually c.run.tr R st := by
  have hst := (cr.rtPre C hr).1
  have hst0 := ProverX64V3Clmul.Runtime.StackOk.mono hst (S' := 0) (Nat.zero_le _)
  have hpre : MemcpyPre st.data := by
    unfold MemcpyPre
    simp only [hrdi, hrsi, hrdx, hr]
    exact ⟨hst0, hmd, hms, hnd, hns, hds, hdr⟩
  refine Cfg.call_thenR hpc (C.ok.memcpy _ C.budgetS) ⟨⟨⟨hpre, hst, .of_rt (by call_rule hdf) (cr.rtPre C hr) fun q hq ↦ by
      rw [hrdi, hrdx] at hq
      obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact hno i hi⟩, by rw [hrsi, hrdx]; exact hrd,
    by rw [hrdi, hrdx]; exact hwr⟩, C.onStk hr (Nat.le_refl _)⟩ fun st' hpc' hrsp' ⟨hup, hdf'⟩ ↦ ?_
  obtain ⟨⟨dd, hpost, hsod⟩, hk⟩ := hup
  unfold MemcpyPost at hpost
  simp only [hrdi, hrsi, hrdx] at hpost
  obtain ⟨-, hbytes, hso, hsaved⟩ := hpost
  refine cont st' hpc' (by rw [hrsp', hr]) hdf' hsaved.1 hk (fun i hi ↦ ?_) fun q hq hq' ↦ ?_
  · rw [hsod _ fun h ↦ ?_]
    · exact hbytes i hi
    · have hb := C.base_toNat; have := C.T; have := C.top; have := c.N_eq; have := c.S_eq
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
      unfold Apart at hdr
      unfold NoWrap at hnd
      rw [scratch_iff (by rw [hr]; omega), hr, toNat_add_of_lt (by omega)] at h
      omega
  · rw [hsod q hq', hso q hq]

end

/-! ## `Index::insert` -/

public section

/-- The local `GPow`'s `index`, at RSP `48`. -/
abbrev CCall.idx (c : CCall) : BitVec 64 := c.loc + BitVec.ofNat 64 indexOff

theorem idx_eq (c : CCall) : c.idx = c.base + BitVec.ofNat 64 56 :=
  FindProof.add_ofNat_add' _ _ _

variable [Host] {c : CCall}

/-- A table with its `index` replaced. -/
abbrev withIndex (t : GPow) (ti : Index) : GPow := { t with index := ti }

/-- **`Index::insert(&GPow.index, x, kk)`** from the frame's base, the key `x` (RSI) missed: the
local `GPow` with `x` inserted at `kk`, in new blocks for its `index` if it grew. -/
theorem insert_call (C : CCtx c) (hins : ExtendProof.InsertIn c.run AllocAbort (c.U + 1232)) {σ : RtState}
    {h : GPowHdr} {t : GPow} {st : MachineState} (cr : CCarry c σ (h.blocks t) st.data)
    (hg : GPowAt st.data.dmem c.loc h t) (hinv : t.Inv) (hr : rspOf st.data = c.base)
    (hdf : st.data.df = false) (hrdi : reg st.data .rdi = c.idx)
    (hx0 : FindProof.kOf (reg st.data .rsi) ≠ 0)
    (hfind : t.index.find (FindProof.kOf (reg st.data .rsi)) = none) {kk : Nat}
    (hkk : ((reg st.data .rdx).setWidth 32).toNat = kk) {env : Env} {next : Int64}
    (hpc : PcOk env (.call indexInsertLabel) next st) {R : MachineState → Prop}
    (hstop : ∀ st', AllocAbort st' → Eventually c.run.tr R st')
    (cont : ∀ st' σ' (hi : IndexHdr), st'.pc = next → rspOf st'.data = c.base + 8#64 →
      st'.data.df = false →
      CCarry c σ' ({ h with index := hi }.blocks
        (withIndex t (t.index.insert (FindProof.kOf (reg st.data .rsi)) kk))) st'.data →
      GPowAt st'.data.dmem c.loc { h with index := hi }
        (withIndex t (t.index.insert (FindProof.kOf (reg st.data .rsi)) kk)) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ q, FrameByte c q → ¬ InRange c.idx indexBytes q →
        st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, Gc c q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually c.run.tr R st') :
    Eventually c.run.tr R st := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have e : c.U + 1232 + insertFrame = c.S := by rw [c.S_eq]; simp only [insertFrame]
  have hwf := hinv.index_wf
  have hixb : (h.index.blocks t.index.slots.size).Sublist (h.blocks t) := by
    simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append]
    exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).cons _
  have hheap := cr.heapOk C hr (o := 56) (n := indexBytes) (by decide) (by decide) (by decide) hixb
  rw [← idx_eq] at hheap
  have hpre : InsertPre c.rt (c.U + 1232) σ h.index t.index st.data := by
    rw [InsertPre, hrdi, e]
    exact ⟨cr.rtPre C hr, (by call_rule hdf), by simp only [insertFrame]; omega, hg.2.2.2.1, hwf, hheap, hx0,
      (Index.find_eq_none_iff hwf).mp hfind⟩
  refine fnS_then hpc (hins σ h.index t.index (Nat.lt_of_le_of_lt hinv.index_size (by decide)))
    ⟨hpre, by rw [hrdi, idx_eq]; exact C.fr_mine (n := 56) (by decide)⟩ (C.onStk hr (Nat.le_of_eq e)) (fun st' hpc' hrsp' hpost ↦ ?_) hstop
  rw [InsertPost, hrdi, hkk, e] at hpost
  obtain ⟨hdf2, σ', hi, hrp, hown24, hix', hswap, -, hmv, hhk⟩ := hpost
  set ti := t.index.insert (FindProof.kOf (reg st.data .rsi)) kk with hti
  have hwf' : ti.WF := (hwf.insert hx0 ((Index.find_eq_none_iff hwf).mp hfind) kk).1
  have hn2 : 2 ≤ ti.slots.size := FindProof.two_le_of_pow hwf'.pow
  obtain ⟨hlive, hNp, hNpos⟩ := idx_blocks (n := ti.slots.size) hrp.2.2.1 hswap (by omega)
  -- The blocks: the strides' (`P`), the index's (`O`), the coarse index's (`Q`).
  have hbl : h.blocks t = [(h.strides, 8 * h.cap.toNat)] ++ h.index.blocks t.index.slots.size ++
      h.coarse.blocks t.coarse.slots.size := rfl
  have hin : ∀ q, InRange c.idx indexBytes q → InLoc c q ∧ FrameByte c q := fun q hq ↦ by
    rw [idx_eq] at hq
    obtain ⟨i, hi', rfl⟩ := inRange_elim hq
    have hi'' : i < 56 := hi'
    obtain ⟨hf, he⟩ := frame_byte C (j := 56 + i) (by omega)
    rw [add_off]
    refine ⟨?_, hf⟩
    rw [C.inLoc_iff, he]
    omega
  have cr2 := cr.call (P := [(h.strides, 8 * h.cap.toNat)])
    (O := h.index.blocks t.index.slots.size) (N := hi.blocks ti.slots.size)
    (Q := h.coarse.blocks t.coarse.slots.size) C hr hrp (fun _ h ↦ ⟨h, .inr h⟩)
    (fun q hq ↦ hq.imp_left fun hq ↦ ⟨(hin q hq).1, hown24 q ⟨_, List.mem_singleton_self _, hq⟩⟩)
    hbl hlive hswap hmv hNp hNpos hhk
  -- The bytes the call keeps.
  have hdisj := cr.disj
  rw [hbl] at hdisj
  have hBp : (h.blocks t).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp cr.disj.2).2).2).2
  rw [hbl] at hBp
  simp only [List.pairwise_append, List.mem_append] at hBp
  obtain ⟨⟨-, -, hPO⟩, -, hPOQ⟩ := hBp
  have hnw : ∀ b ∈ h.blocks t, NoWrap b.1 b.2 := fun b hb' ↦
    cr.disj.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')))
  have hkeep : ∀ q, FrameByte c q ∨
      InRegions ((h.strides, 8 * h.cap.toNat) :: h.coarse.blocks t.coarse.slots.size) q →
      ¬ InRange c.idx indexBytes q → st'.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq hq'
    have hq2 : FrameByte c q ∨ InRegions (h.blocks t) q := by
      rcases hq with hq | ⟨r, hr', h1⟩
      · exact .inl hq
      · refine .inr ⟨r, ?_, h1⟩
        rcases List.mem_cons.mp hr' with rfl | hr' <;> simp [GPowHdr.blocks, *]
    refine cr.agree C hr hrp hq2 fun hG ↦ ?_
    rcases hG with hG | ⟨b, hb', hqb⟩
    · exact hq' hG
    rcases hq with hq | ⟨r, hr', hqr⟩
    · exact cr.blk_not_stk C ⟨b, hixb.subset hb', hqb⟩ hq.1
    have hbB : b ∈ h.blocks t := hixb.subset hb'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · have hrB : (h.strides, 8 * h.cap.toNat) ∈ h.blocks t := by simp [GPowHdr.blocks]
      exact not_inRange_of_apart (hnw _ hrB) (hnw b hbB)
        (hPO _ List.mem_cons_self b hb') hqr hqb
    · have hrB : r ∈ h.blocks t := by simp [GPowHdr.blocks, hr']
      exact not_inRange_of_apart (hnw r hrB) (hnw b hbB)
        (apart_symm (hPOQ b (.inr hb') r hr')) hqr hqb
  have hgp : GPowAt st'.data.dmem c.loc { h with index := hi } (withIndex t ti) := by
    refine LogMissProof.GPowAt.of_index hg hix' (fun q hq ↦ ?_) ?_
    · rcases hq with ⟨hq, hq'⟩ | hq
      · exact hkeep q (.inl (frame_of_inRange C (o := 32) (by decide) hq)) hq'
      · refine hkeep q (.inr hq) fun hq' ↦ ?_
        obtain ⟨r, hr', hqr⟩ := hq
        have hrB : r ∈ h.blocks t := by
          rcases List.mem_cons.mp hr' with rfl | hr' <;> simp [GPowHdr.blocks, *]
        exact cr.blk_not_stk C ⟨r, hrB, hqr⟩ (hin q hq').2.1
    · unfold NoWrap; rw [show c.loc.toNat = c.base.toNat + 32 from (frame_byte C (by decide)).2]
      simp only [gpowBytes]; omega
  exact cont st' σ' hi hpc' (by rw [hrsp', hr]) hdf2 cr2 hgp hrp.1.1
    (fun q hq hq' ↦ hkeep q (.inl hq) hq') fun q hq ↦ cr.agree_g C hr hrp hq fun hG ↦
      hG.elim (fun hG ↦ C.g_not_stk hq (hin q hG).2.1) fun ⟨b, hb', hqb⟩ ↦
        cr.g_not_blk C hq ⟨b, hixb.subset hb', hqb⟩

end

end ProverX64V3Clmul.Hints.ClosureProof
