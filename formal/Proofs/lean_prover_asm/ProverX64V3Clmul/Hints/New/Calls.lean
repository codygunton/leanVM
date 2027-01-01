module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.New.Entry
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `GPow::new`: calls from the frame's base

- `NCarry.agree`: a byte on the stack above the frame's base, or of the blocks, none of a callee's
  gifts, is kept across the call.
- `frame_same`: a block's writes to the frame below the pushes.
- `copy_word`: a word a block copied from the frame.
- `index_call`: `Index::new` at the frame's `o`.
- `memcpy_call`: `memcpy` inside the frame.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowNew ProverAsm.FieldE
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim not_inRange_of_apart apart_of_pred
  wordAt_write load_word )

public section

variable [Host] {c : NCall}

/-- A byte of the frame: on the entry's stack, above the frame's base. -/
@[expose] def FrameByte (c : NCall) (q : BitVec 64) : Prop :=
  scratchRet c.m0 c.N q ∧ c.base.toNat ≤ q.toNat

theorem frame_byte (C : NCtx c) {j : Nat} (hj : j < 1320) :
    FrameByte c (c.base + BitVec.ofNat 64 j) ∧ (c.base + BitVec.ofNat 64 j).toNat = c.base.toNat + j := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  have e : (c.base + BitVec.ofNat 64 j).toNat = c.base.toNat + j := toNat_add_of_lt (by omega)
  exact ⟨⟨by rw [C.stk_iff, e]; omega, by omega⟩, e⟩

namespace NCarry

variable {σ : RtState} {B : List Region} {d : MachineData}

/-- **A byte kept across a call** from the frame's base: of the frame or of the blocks, none of the
callee's gifts. -/
theorem agree (C : NCtx c) (cr : NCarry c σ B d) (hr : rspOf d = c.base) {σ' : RtState}
    {d' : MachineData} {G Gr : BitVec 64 → Prop} (hpost : RtPostRel c.rt c.S σ σ' G Gr d d') {q : BitVec 64}
    (hq : FrameByte c q ∨ InRegions B q) (hG : ¬ G q) : d'.dmem.get? q = d.dmem.get? q := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1312 := by rw [hr, hb]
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

end NCarry

omit [Host] in
/-- **An `Index`'s two new blocks**: live, pairwise apart, not empty. -/
theorem idx_blocks {σ σ' : RtState} {d' : DataMem} {O : List Region} {h : IndexHdr} {n : Nat}
    (hla : LiveApart σ' d') (hswap : LiveSwap σ σ' O (h.blocks n)) (hn : 0 < n) :
    BlocksLive σ' d' (h.blocks n) ∧ (h.blocks n).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
      ∀ b ∈ h.blocks n, 0 < b.2 := by
  have hl : ∀ b ∈ h.blocks n, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inr hb)
  have h1 : (h.slots, 16 * n) ∈ h.blocks n := by simp [IndexHdr.blocks]
  have h2 : (h.tags, n) ∈ h.blocks n := by simp [IndexHdr.blocks]
  refine ⟨fun b hb ↦ ⟨hl b hb, (hla.2.2 b (hl b hb)).1, (hla.2.2 b (hl b hb)).2.1⟩, ?_, fun b hb ↦ ?_⟩
  · simp only [IndexHdr.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    refine ExtendProof.apart_of_live hla.2.1 (hl _ h1) (hl _ h2) fun he ↦ ?_
    simp only [Prod.mk.injEq] at he
    omega
  · simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> dsimp only <;> omega

/-- **A block's writes to the frame below the pushes**: memory changes only there. -/
theorem frame_same (C : NCtx c) {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hwf : env.WF) (hb0 : env.regions[0]? = some (c.base, 1320))
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 1288) : SameOutside env.mem0 d.dmem (InLoc c) := by
  intro q hq
  refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hbw, h1, h2⟩ ↦ hq ?_
  obtain ⟨hr, hn⟩ := hmem w hw
  rw [hr, hb0] at hbw
  cases hbw
  have hb := C.base_toNat
  have := C.T; have := C.top; have := c.N_eq
  rw [C.inLoc_iff]
  omega

/-- **A word a block copied** in region `0` from its offset `src`. -/
theorem copy_word {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {B0 : BitVec 64}
    {sz dst src v : Nat} (hb : env.regions[0]? = some (B0, sz)) (hle : dst + 8 ≤ sz)
    (hw : ∀ i < 8, findWrite 0 (dst + i) S.mem = some (.load 0 src 8, i))
    (hv : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 src) 8 v) :
    WordAt d.dmem (B0 + BitVec.ofNat 64 dst) 8 v := by
  have := wordAt_write hm hb hle hw
  rwa [load_word hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ExtendProof.lt_of_wordAt8 hv)] at this

end

/-! ## `Index::new` -/

public section

variable [Host] {c : NCall}

/-- `Index::new` under the run `R`. -/
@[expose] def IndexNewIn (R : RunCfg) (S : Nat) : Prop :=
  ∀ σ, R.FnS AllocAbort (S + indexNewFrame) (Kraken.label! indexNewLabel)
    (fun m ↦ IndexNewPre R.rt S σ m ∧ ∀ q, InRange (reg m .rdi) indexBytes q → R.Mine q) (IndexNewPost R.rt S σ)

/-- **`Index::new` at the frame's `o`**, from the frame's base. -/
theorem index_call (C : NCtx c) (hidx : IndexNewIn c.run (c.T + 80)) {o : Nat} (ho : 8 ≤ o)
    (ho' : o + 56 ≤ 1288) {σ : RtState} {B : List Region} {st : MachineState}
    (cr : NCarry c σ B st.data) (hr : rspOf st.data = c.base)
    (hrdi : reg st.data .rdi = c.base + BitVec.ofNat 64 o) (hdf : st.data.df = false) {env : Env}
    {next : Int64} (hpc : PcOk env (.call indexNewLabel) next st) {R : MachineState → Prop}
    (hstop : ∀ st', AllocAbort st' → Eventually c.run.tr R st')
    (cont : ∀ st' σ' (h : IndexHdr), st'.pc = next → rspOf st'.data = c.base + 8#64 →
      st'.data.df = false → NCarry c σ' (B ++ h.blocks 16) st'.data →
      IndexAt st'.data.dmem (c.base + BitVec.ofNat 64 o) h Index.new →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ q, FrameByte c q ∨ InRegions B q →
        (c.base.toNat + o ≤ q.toNat → q.toNat < c.base.toNat + o + 56 → False) →
        st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually c.run.tr R st') :
    Eventually c.run.tr R st := by
  have e : c.T + 80 + indexNewFrame = c.S := by rw [c.S_eq]; rfl
  have hpre : IndexNewPre c.rt (c.T + 80) σ st.data := by
    unfold IndexNewPre
    rw [e, hrdi]
    exact ⟨cr.rtPre C hr, (by call_rule hdf), cr.heapOk C hr ho (by omega) (by decide) (List.nil_sublist _)⟩
  refine fnS_then hpc (hidx σ) ⟨hpre, by rw [hrdi]; exact C.fr_mine (n := 56) (by omega)⟩ (C.onStk hr (Nat.le_of_eq e)) (fun st' hpc' hrsp' hpost ↦ ?_) hstop
  unfold IndexNewPost at hpost
  rw [e, hrdi] at hpost
  obtain ⟨hdf', σ', h, hrt, hown, hix, hswap, hhand, hhk⟩ := hpost
  obtain ⟨hlive, hNp, hNpos⟩ := idx_blocks (n := 16) hrt.2.2.1 hswap (by decide)
  have := cr.call (P := B) (O := []) (N := h.blocks 16) (Q := []) C hr hrt (fun _ h ↦ h.elim)
    (fun q hq ↦ .inl ⟨by
      obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      have := (frame_byte C (j := o + i) (by simp only [indexBytes] at hi; omega)).2
      rw [C.inLoc_iff, add_off, this]
      have := C.T; have := c.N_eq; have := C.base_toNat
      simp only [indexBytes] at hi
      omega, hown q ⟨_, List.mem_singleton_self _, hq⟩⟩) (by simp) hlive (by simpa using hswap)
    (.inr fun b hb ↦ handed_mono (hhand b hb) fun _ h ↦ h.elim) hNp hNpos hhk
  exact cont st' σ' h hpc' (by rw [hrsp', hr]) hdf' (by simpa using this) hix hrt.1.1
    fun q hq hq' ↦ cr.agree C hr hrt hq fun hin ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_elim hin
      have := (frame_byte C (j := o + i) (by simp only [indexBytes] at hi; omega)).2
      rw [add_off] at hq'
      rw [this] at hq'
      simp only [indexBytes] at hi
      exact hq' (by omega) (by omega)

/-- **`memcpy(dst, src, n)`** from the frame's base. -/
theorem memcpy_call (C : NCtx c) {σ : RtState} {B : List Region}
    {st : MachineState} (cr : NCarry c σ B st.data) (hr : rspOf st.data = c.base)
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

end ProverX64V3Clmul.Hints.NewProof
