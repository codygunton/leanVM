module

public import ProverAsm.Runtime.X64.Eprint.Calls
public import ProverAsm.Runtime.X64.Eprint.Frame
import ProverAsm.Runtime.X64.Hrk.Steps

/-!
# The frame of a function that formats to `stderr`

A function entered at `m0` with a frame of `B` bytes below RSP, the writer at `a`. `WrF` is what it and its callees write: the stack below
RSP and the writer's regions. A walk's regions are the frame and what the function names, `env_wf`; its writes are a `Run`, `leaf_run`.
`Low`: what a callee writes; the frame above the call keeps its words (`word_frame`), and so do the bytes that are only read (`read`).
`callee`: the writer at a call. `post`: the return.
-/

namespace ProverAsm.Runtime.Eprint.Wr

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The frame's base. -/
abbrev base (B : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 B

/-- The writes of a function with the writer at `a`. -/
def WrF [Kraken.Labels] (S : Nat) (a : BitVec 64) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 S p ∨ InRegions (writerRegions a) p

/-- The writes of a call with RSP at the frame's base. -/
def LowF [Kraken.Labels] (B : Nat) (a : BitVec 64) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (scratchRet m0 (rspOf m0).toNat p ∧ p.toNat < (rspOf m0).toNat - B) ∨ InRegions (writerRegions a) p

/-- The words `sv` are on the frame, each by its place. -/
def Saved (B : Nat) (m0 : MachineData) (sv : List (Nat × BitVec 64)) (m : MachineData) : Prop :=
  ∀ q ∈ sv, WordAt m.dmem (base B m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- A region that a walk from `m` only reads: off the function's stack and off the writer's regions. -/
def ReadAt [Kraken.Labels] (S : Nat) (a : BitVec 64) (m0 m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, (m.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧ ¬ scratchRet m0 S (r.1 + BitVec.ofNat 64 i) ∧
    ¬ InRegions (writerRegions a) (r.1 + BitVec.ofNat 64 i)

end

end ProverAsm.Runtime.Eprint.Wr

namespace ProverAsm.Runtime.Eprint.WriterBase

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

public section

variable [Kraken.Labels] {rt : Runtime} {S Sf B : Nat} {σ0 σ σ' : RtState} {a : BitVec 64} {m0 m m1 : MachineData}
  {W : BitVec 64 → Prop}

section
variable (H : WriterBase rt S σ0 a m0)
include H

theorem ret_iff {p : BitVec 64} : scratchRet m0 S p ↔ (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 :=
  scratchRet_iff H.call.1.1.1 H.call.1.1.2.1

theorem scr_iff {p : BitVec 64} : scratch m0 S p ↔ (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat :=
  scratch_iff H.call.1.1.1

/-- A byte of the writer's regions. -/
theorem region {p : BitVec 64} (h : InRegions (writerRegions a) p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧ ¬ scratchRet m0 S p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨r, hr, hp⟩ := h
  have hg := H.regions.got r hr
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  obtain ⟨h1, -, h3⟩ := H.regions.bytes r hr
  exact ⟨h1 i hi, (h3 i hi).1, (h3 i hi).2, fun l hl j hj h ↦ hg l hl j hj (h ▸ hp)⟩

/-- A byte of the stack. -/
theorem stack {p : BitVec 64} (h : scratchRet m0 S p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i :=
  ⟨stackOk_mapped H.call.1.1 h, H.call.1.2.2.2.1 p h, fun l hl i hi e ↦ H.call.1.2.2.2.2.2 l hl i hi (e ▸ h)⟩

theorem wr {p : BitVec 64} (h : WrF S a m0 p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i :=
  h.elim (fun h ↦ H.stack (H.ret_iff.mpr (by rw [H.scr_iff] at h; omega))) fun h ↦ ⟨(H.region h).1, (H.region h).2.1, (H.region h).2.2.2⟩

theorem not_own {p : BitVec 64} (hr : Run rt σ0 σ (WrF S a m0) m0 m) (h : WrF S a m0 p) : ¬ σ.own p ∧ (m.dmem.get? p).isSome :=
  let ⟨h1, h2, _⟩ := H.wr h; ⟨hr.not_own h1 h2, hr.kept p h1 h2⟩

theorem read {p : BitVec 64} (h : Unwritten σ0 S (writerRegions a) m0 p) : ¬ WrF S a m0 p := fun hw ↦
  hw.elim (fun hw ↦ h.2.2.1 (H.ret_iff.mpr (by rw [H.scr_iff] at hw; omega))) h.2.2.2

/-- A byte of the frame, or of the return address above it. -/
theorem frame (hB : B ≤ S) {o : Nat} (ho : o < B + 8) :
    (base B m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - B + o ∧ scratchRet m0 S (base B m0 + BitVec.ofNat 64 o) := by
  have h1 := H.call.1.1.1
  have h2 := H.call.1.1.2.1
  have hf : (base B m0).toNat = (rspOf m0).toNat - B := toNat_sub_of_le (Nat.le_trans hB h1)
  have h := toNat_add_of_lt (a := base B m0) (i := o) (by omega)
  exact ⟨by omega, H.ret_iff.mpr (by omega)⟩

theorem base_wrap (hB : B ≤ S) : NoWrap (base B m0) (B + 8) := by
  have h1 := H.call.1.1.1
  have h2 := H.call.1.1.2.1
  have hf : (base B m0).toNat = (rspOf m0).toNat - B := toNat_sub_of_le (Nat.le_trans hB h1)
  unfold NoWrap
  omega

omit H in
theorem borrow_off {p : BitVec 64} (h : InRange (addrOf stderrLabel + 16#64) 8 p) : InRegions (writerRegions a) p := ⟨_, .tail _ (.head _), h⟩
omit H in
theorem error_off {p : BitVec 64} (h : InRange (a + 8#64) 8 p) : InRegions (writerRegions a) p := ⟨_, .head _, h⟩
omit H in
theorem os_off {p : BitVec 64} (h : InRange (addrOf hrkOsFunctions) 8 p) : InRegions (writerRegions a) p := ⟨_, .tail _ (.tail _ (.head _)), h⟩

/-- The writer's regions are pairwise apart. -/
theorem aparts : Apart (a + 8#64) 8 (addrOf stderrLabel + 16#64) 8 ∧ Apart (a + 8#64) 8 (addrOf hrkOsFunctions) 8 ∧
    Apart (addrOf stderrLabel + 16#64) 8 (addrOf hrkOsFunctions) 8 := by
  have h := H.regions.apart
  simp only [writerRegions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
    implies_true, List.Pairwise.nil, and_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem wraps : NoWrap (a + 8#64) 8 ∧ NoWrap (addrOf stderrLabel + 16#64) 8 ∧ NoWrap (addrOf hrkOsFunctions) 8 :=
  ⟨(H.regions.bytes _ (.head _)).2.1, (H.regions.bytes _ (.tail _ (.head _))).2.1, (H.regions.bytes _ (.tail _ (.tail _ (.head _)))).2.1⟩

/-! ## A walk -/

/-- **A walk's environment**: the frame, the writer's regions `ws` that the walk may write, and the regions `rs` that it only reads. -/
theorem env_wf (hB : B ≤ S) (hr : Run rt σ0 σ (WrF S a m0) m0 m) {env : Env} {ws rs : List (BitVec 64 × Nat)}
    (he : env.regions = ((base B m0, B + 8) :: ws) ++ rs) (hro : env.roRegions = List.range' (ws.length + 1) rs.length) (hm : env.mem0 = m.dmem)
    (hws : ws.Sublist (writerRegions a)) (hrs : ∀ r ∈ rs, ReadAt S a m0 m r) : env.WFRo := by
  have hf := H.base_wrap hB
  have hw : ∀ r ∈ ws, r ∈ writerRegions a := fun r h ↦ hws.subset h
  have hpos : ∀ r ∈ writerRegions a, 0 < r.2 := fun r h ↦ by
    simp only [writerRegions, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact Nat.zero_lt_succ _
  have hwo : ∀ r ∈ ws, NoWrap r.1 r.2 := fun r h ↦ (H.regions.bytes r (hw r h)).2.1
  refine wfRo_split _ rs he (by rw [hro]; rfl) (fun r h ↦ ?_) (.cons (fun r h ↦ ?_) (H.regions.apart.sublist hws)) fun w hw' r h ↦ ?_
  · rw [hm]
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨fun i hi ↦ let ⟨h1, h2, _⟩ := H.stack (H.frame hB hi).2; hr.kept _ h1 h2, hf⟩
      · obtain ⟨h1, h2, h3⟩ := H.regions.bytes r (hw r h)
        exact ⟨fun i hi ↦ hr.kept _ (h1 i hi) (h3 i hi).1, h2⟩
    · obtain ⟨-, h1, h2⟩ := hrs r h
      exact ⟨fun i hi ↦ (h2 i hi).1, h1⟩
  · exact apart_of_off (Nat.zero_lt_succ _) (hpos r (hw r h)) hf (hwo r h) fun i hi hp ↦ (H.region ⟨r, hw r h, hp⟩).2.2.1 (H.frame hB hi).2
  · obtain ⟨h0, h1, h2⟩ := hrs r h
    rcases List.mem_cons.mp hw' with rfl | hw'
    · refine apart_of_off (Nat.zero_lt_succ _) h0 hf h1 fun i hi hp ↦ ?_
      obtain ⟨j, hj, e⟩ := inRange_off hp
      exact (h2 j hj).2.1 (e ▸ (H.frame hB hi).2)
    · refine apart_of_off (hpos w (hw w hw')) h0 (hwo w hw') h1 fun i hi hp ↦ ?_
      obtain ⟨j, hj, e⟩ := inRange_off hp
      exact (h2 j hj).2.2 ⟨w, hw w hw', e ▸ inRange_at (hwo w hw') hi⟩

omit H in
/-- A text is read. -/
theorem read_text (hr : Run rt σ0 σ (WrF S a m0) m0 m) {p : BitVec 64} {n : Nat} (h0 : 0 < n) (h : TextAt σ0 S a m0 p n) :
    ReadAt S a m0 m (p, n) :=
  ⟨h0, h.1, fun i hi ↦ ⟨hr.kept _ (h.2 i hi).1 (h.2 i hi).2.1, (h.2 i hi).2.2.1, (h.2 i hi).2.2.2⟩⟩

/-- `errno` is read: it is the runtime's. -/
theorem read_errno (hr : Run rt σ0 σ (WrF S a m0) m0 m) {e : BitVec 64} (h : ErrnoOwned σ m.dmem e) : ReadAt S a m0 m (e, 4) :=
  ⟨Nat.zero_lt_succ 3, h.2.1, fun i hi ↦ ⟨h.1 i hi, fun hs ↦ hr.not_own (H.stack hs).1 (H.stack hs).2.1 (h.2.2 i hi),
    fun hw ↦ hr.not_own (H.region hw).1 (H.region hw).2.1 (h.2.2 i hi)⟩⟩

/-- **A walk's writes are a `Run`**, with `OS_FUNCTIONS` as `ho` says. -/
theorem leaf_run (hr : Run rt σ0 σ (WrF S a m0) m0 m) {env : Env} (hwf : env.WFRo) (hm0 : env.mem0 = m.dmem) {S1 : SState}
    (hm : Match env S1 m1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S1 lim = true) (hl : ∀ p, InLim env lim p → W p)
    (hW : ∀ p, W p → WrF S a m0 p) (ho : OsStep m.dmem m1.dmem) : Run rt σ σ W m m1 :=
  Run.of_writes hr.rtAt (hm0 ▸ hm.kept_ro hwf) ((hm0 ▸ hm.sameOutside_within hwf hw).mono hl)
    (fun p hp ↦ (H.not_own hr (hW p hp)).1) (fun p hp ↦ (H.not_own hr (hW p hp)).2)
    (fun l hl i hi h ↦ (H.wr (hW _ h)).2.2 l hl i hi rfl) ho

/-- Writes off `OS_FUNCTIONS` leave it. -/
theorem os_keep {d d' : DataMem} (h : SameOutside d d' W) (hW : ∀ p, W p → ¬ InRange (addrOf hrkOsFunctions) 8 p) : OsStep d d' :=
  .inl fun _ hi ↦ h _ fun hp ↦ hW _ hp (inRange_at H.wraps.2.2 hi)

theorem stack_os {p : BitVec 64} (h : scratchRet m0 S p) : ¬ InRange (addrOf hrkOsFunctions) 8 p := fun h' ↦
  (H.region (os_off h')).2.2.1 h

/-! ## What a stretch keeps -/

/-- A word of the frame that a stretch does not write. -/
theorem word_frame (hB : B ≤ S) (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hr' : Run rt σ σ' W m m1) {o n v : Nat} (ho : o + n ≤ B + 8)
    (hW : ∀ p : BitVec 64, (rspOf m0).toNat - B + o ≤ p.toNat → p.toNat < (rspOf m0).toNat - B + o + n → scratchRet m0 S p → ¬ W p)
    (h : WordAt m.dmem (base B m0 + BitVec.ofNat 64 o) n v) : WordAt m1.dmem (base B m0 + BitVec.ofNat 64 o) n v := by
  refine hr'.word h (fun i hi ↦ ?_) fun i hi ↦ ?_ <;> rw [addr_add] <;> obtain ⟨h1, h2⟩ := H.frame hB (o := o + i) (by omega)
  · exact hr.not_own (H.stack h2).1 (H.stack h2).2.1
  · exact hW _ (by omega) (by omega) h2

/-- A byte that is only read, after a run. -/
theorem read_eq (hr : Run rt σ0 σ (WrF S a m0) m0 m) {p : BitVec 64} (h : Unwritten σ0 S (writerRegions a) m0 p) :
    m.dmem.get? p = m0.dmem.get? p := hr.get_eq h.1 h.2.1 (H.read h)

theorem read_word (hr : Run rt σ0 σ (WrF S a m0) m0 m) {q : BitVec 64} {n v : Nat} (h : WordAt m0.dmem q n v)
    (hu : ∀ i < n, Unwritten σ0 S (writerRegions a) m0 (q + BitVec.ofNat 64 i)) : WordAt m.dmem q n v :=
  h.of_agree fun i hi ↦ H.read_eq hr (hu i hi)

/-! ## A call -/

theorem low_wr (hS : B + Sf ≤ S) {p : BitVec 64} (hsp : rspOf m = base B m0) (h : scratch m Sf p ∨ InRegions (writerRegions a) p) :
    LowF B a m0 p ∧ WrF S a m0 p := by
  have h1 := H.call.1.1.1
  have h2 := H.call.1.1.2.1
  have hf : (rspOf m).toNat = (rspOf m0).toNat - B := by rw [hsp]; exact toNat_sub_of_le (by omega)
  rcases h with h | h
  · rw [scratch_iff (by omega), hf] at h
    refine ⟨.inl ⟨(scratchRet_iff (Nat.le_refl _) h2).mpr (by omega), by omega⟩, .inl (H.scr_iff.mpr (by omega))⟩
  · exact ⟨.inr h, .inr h⟩

/-- The frame above a call. -/
theorem low_frame {p : BitVec 64} (h : (rspOf m0).toNat - B ≤ p.toNat) (hs : scratchRet m0 S p) : ¬ LowF B a m0 p := fun hl ↦
  hl.elim (fun hl ↦ by have := hl.2; omega) fun hl ↦ (H.region hl).2.2.1 hs

/-- **A callee's runtime precondition**, RSP at the frame's base. -/
theorem call_pre (hS : B + Sf ≤ S) (h16 : B % 16 = 0) (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hsp : rspOf m = base B m0) (hd : m.df = false) :
    CallPre rt Sf σ m := by
  have h1 := H.call.1.1.1
  have h2 := H.call.2.2
  refine ⟨hr.rtPre H.call.1 hsp hS, hd, ?_⟩
  rw [hsp, toNat_sub_of_le (by omega)]
  omega

theorem call_scr (hS : B + Sf ≤ S) (hsp : rspOf m = base B m0) {p : BitVec 64} (h : scratchRet m Sf p) :
    scratchRet m0 S p ∧ p.toNat < (rspOf m0).toNat - B + 8 := by
  have h1 := H.call.1.1.1
  have h2 := H.call.1.1.2.1
  have hf : (rspOf m).toNat = (rspOf m0).toNat - B := by rw [hsp]; exact toNat_sub_of_le (by omega)
  rw [scratchRet_iff (by omega) (by omega), hf] at h
  exact ⟨H.ret_iff.mpr (by omega), h.2⟩

/-- A byte that is only read is so for the callee. -/
theorem callee_read (hS : B + Sf ≤ S) (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hsp : rspOf m = base B m0) {p : BitVec 64}
    (h : Unwritten σ0 S (writerRegions a) m0 p) : Unwritten σ Sf (writerRegions a) m p :=
  ⟨hr.kept p h.1 h.2.1, hr.not_own h.1 h.2.1, fun hs ↦ h.2.2.1 (H.call_scr hS hsp hs).1, h.2.2.2⟩

theorem callee_text (hS : B + Sf ≤ S) (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hsp : rspOf m = base B m0) {p : BitVec 64} {n : Nat}
    (h : TextAt σ0 S a m0 p n) : TextAt σ Sf a m p n := ⟨h.1, fun i hi ↦ H.callee_read hS hr hsp (h.2 i hi)⟩

/-- A byte of the frame above the call's return address is only read by the callee. -/
theorem callee_frame (hS : B + Sf ≤ S) (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hsp : rspOf m = base B m0) {o : Nat} (h8 : 8 ≤ o) (ho : o < B + 8) :
    Unwritten σ Sf (writerRegions a) m (base B m0 + BitVec.ofNat 64 o) := by
  obtain ⟨h1, h2⟩ := H.frame (by omega) ho
  refine ⟨hr.kept _ (H.stack h2).1 (H.stack h2).2.1, hr.not_own (H.stack h2).1 (H.stack h2).2.1, fun hs ↦ ?_, fun hw ↦ (H.region hw).2.2.1 h2⟩
  have := (H.call_scr hS hsp hs).2
  omega

/-- **The writer at a call**, but its error and the borrow flag. -/
theorem callee (hS : B + Sf ≤ S) (h16 : B % 16 = 0) (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hsp : rspOf m = base B m0) (hd : m.df = false) :
    WriterBase rt Sf σ a m := by
  have hu := fun p ↦ H.callee_read (p := p) hS hr hsp
  obtain ⟨x, h1, h2, hn, h3⟩ := H.lock
  refine ⟨H.call_pre hS h16 hr hsp hd, ⟨x, H.read_word hr h1 fun i hi ↦ (h3 i hi).1, H.read_word hr h2 fun i hi ↦ (h3 i hi).2, hn,
    fun i hi ↦ ⟨hu _ (h3 i hi).1, hu _ (h3 i hi).2⟩⟩, ⟨fun r h ↦ ?_, H.regions.apart, H.regions.got⟩,
    fun w hw ↦ ⟨H.read_word hr (H.words w hw).1 (H.words w hw).2, fun i hi ↦ hu _ ((H.words w hw).2 i hi)⟩⟩
  obtain ⟨h4, h5, h6⟩ := H.regions.bytes r h
  exact ⟨fun i hi ↦ hr.kept _ (h4 i hi) (h6 i hi).1, h5, fun i hi ↦ ⟨hr.not_own (h4 i hi) (h6 i hi).1, fun hs ↦ (h6 i hi).2 (H.call_scr hS hsp hs).1⟩⟩

/-- **A call's return**: what it changed. -/
theorem back (hS : B + Sf ≤ S) (hsp : rspOf m = base B m0) {G : BitVec 64 → Prop} (hG : ∀ p, G p → InRegions (writerRegions a) p)
    (h1 : RtPost rt Sf σ σ' G m m1) (h2 : NoGift σ σ' m) (h3 : σ'.live = σ.live) (h4 : HoleKept m m1) (h5 : OsStep m.dmem m1.dmem) :
    Run rt σ σ' (LowF B a m0) m m1 ∧ Run rt σ σ' (WrF S a m0) m m1 :=
  ⟨Run.of_post h1 h2 h3 h4 (fun _ hp ↦ (H.low_wr hS hsp (hp.imp_right (hG _))).1) h5,
    Run.of_post h1 h2 h3 h4 (fun _ hp ↦ (H.low_wr hS hsp (hp.imp_right (hG _))).2) h5⟩

/-- The words on the frame above a call. -/
theorem saved (hB : B ≤ S) (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hr' : Run rt σ σ' (LowF B a m0) m m1) {sv : List (Nat × BitVec 64)}
    (hsv : ∀ q ∈ sv, q.1 ≤ B) (h : Saved B m0 sv m) : Saved B m0 sv m1 := fun q hq ↦
  H.word_frame hB hr hr' (o := q.1) (n := 8) (by have := hsv q hq; omega) (fun p hp _ hs ↦ H.low_frame (by omega) hs) (h q hq)

omit H in
/-- **The return.** -/
theorem post {e : BitVec 64} {F : Kept} (hr : Run rt σ0 σ (WrF S a m0) m0 m) (hs : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r)
    (hd : m.df = false) (hb : WordAt m.dmem (addrOf stderrLabel + 16#64) 8 0)
    (h : (reg m .rax).setWidth 8 = 0#8 ∧ WordAt m.dmem (a + 8#64) 8 0 ∨
      (reg m .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt m.dmem (a + 8#64) 8 w.toNat) ∧ FailedWrite e F) :
    WriterPost rt S σ0 e a F m0 m :=
  ⟨⟨σ, hr.post hs fun _ hp ↦ hp, hr.gift, hr.liveEq, hr.hole⟩, hd, hr.osf, hb, h⟩

end

end

end ProverAsm.Runtime.Eprint.WriterBase
