module

public import ProverAsm.Runtime.X64.Eprint.WriterKit
public import ProverAsm.Runtime.X64.Hrk.Steps

/-!
# Walks in the frame of a function that formats to `stderr`

`St`: the function's state between its walks: the run so far, the direction flag, the words `sv` on the frame. `walk`: a walk from such a
state, its regions the frame, the writer's regions `ws` that it may write and the regions `rs` that it reads; each leaf wrote the parts
`fl` of the frame and the regions `wl` of `ws` (`StepW`). `step` and `call`: the state after a walk and after a call.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

namespace Wr

@[expose] public section

/-- The function's state between its walks. -/
structure St [Kraken.Labels] (B : Nat) (sv : List (Nat × BitVec 64)) (rt : Runtime) (S : Nat) (σ0 : RtState) (a : BitVec 64) (m0 : MachineData)
    (σ : RtState) (m : MachineData) : Prop where
  run : Run rt σ0 σ (WrF S a m0) m0 m
  df : m.df = false
  saved : Saved B m0 sv m

/-- A walk's environment. -/
def envS [Kraken.Labels] (B : Nat) (m0 : MachineData) (ws rs : List (BitVec 64 × Nat)) (m : MachineData) (vs : Nat → BitVec 64) (ret : BitVec 64) :
    Env :=
  { Env.ofMachine m (((base B m0, B + 8) :: ws) ++ rs) vs ret with roRegions := List.range' (ws.length + 1) rs.length }

/-- A walk's first state, `nw` of the regions for writes besides the frame. -/
def cutS (B nw : Nat) (szs : List Nat) (regs : List (Reg64 × Sym)) (labs : List (Label × Nat)) (bds : List (Sym × Nat)) (als : List (Sym × Nat × Int))
    (kn : List Write) : SState :=
  { init ((B + 8) :: szs) regs labs bds als with known := kn, roRegions := List.range' (nw + 1) (szs.length - nw) }

/-- What a walk writes: the parts `fl` of the frame, and the regions `wl` of `ws`. -/
def StepW (B : Nat) (fl : List (Nat × Nat)) (ws : List (BitVec 64 × Nat)) (wl : List Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (∃ r ∈ fl, (rspOf m0).toNat - B + r.1 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - B + r.2) ∨ ∃ i ∈ wl, ∃ r, ws[i]? = some r ∧ InRange r.1 r.2 p

/-- The writer's error and the borrow flag are kept. -/
def KeepW [Kraken.Labels] (a : BitVec 64) (d d' : DataMem) : Prop :=
  (∀ v, WordAt d (a + 8#64) 8 v → WordAt d' (a + 8#64) 8 v) ∧
    ∀ v, WordAt d (addrOf stderrLabel + 16#64) 8 v → WordAt d' (addrOf stderrLabel + 16#64) 8 v

/-- The ranges of the walk's writes. -/
def limS (fl : List (Nat × Nat)) (wl : List Nat) : List (Nat × Nat × Nat) := fl.map (0, ·) ++ wl.map fun i ↦ (i + 1, 0, 8)

end

end Wr

namespace WriterBase

public section

variable [Kraken.Labels] {rt : Runtime} {S Sf B : Nat} {fl : List (Nat × Nat)} {σ0 σ σ' : RtState} {a : BitVec 64} {m0 m m1 : MachineData}
  {ws rs : List (BitVec 64 × Nat)} {wl : List Nat} {sv sv' : List (Nat × BitVec 64)}

section
variable (H : WriterBase rt S σ0 a m0)
include H

/-- **The state at the entry**: the return address on the frame. -/
theorem start (hB : B ≤ S) : St B [(B, (retOf m0).toBitVec)] rt S σ0 a m0 σ0 m0 := by
  refine ⟨Run.refl H.call.1, H.call.2.1, fun q hq ↦ ?_⟩
  obtain rfl := List.mem_singleton.mp hq
  have e0 : base B m0 + BitVec.ofNat 64 B = rspOf m0 := BitVec.sub_add_cancel _ _
  simp only [e0]
  refine wordAt_ret fun i hi ↦ ?_
  rw [← e0, addr_add]
  exact (H.stack (H.frame hB (by omega)).2).1

theorem step_wr (hB : B ≤ S) (hlo : ∀ r ∈ fl, r.2 ≤ B) (hws : ws.Sublist (writerRegions a)) {p : BitVec 64} (h : StepW B fl ws wl m0 p) : WrF S a m0 p := by
  have h1 := H.call.1.1.1
  rcases h with ⟨r, hr, h⟩ | ⟨i, -, r, h2, h3⟩
  · have := hlo r hr
    exact .inl (H.scr_iff.mpr (by omega))
  · exact .inr ⟨r, hws.subset (List.mem_of_getElem? h2), h3⟩

/-- **A walk's environment is well formed.** -/
theorem envS_wf (hB : B ≤ S) (h : St B sv rt S σ0 a m0 σ m) (hws : ws.Sublist (writerRegions a)) (hrs : ∀ r ∈ rs, ReadAt S a m0 m r)
    {vs : Nat → BitVec 64} {ret : BitVec 64} : (envS B m0 ws rs m vs ret).WFRo :=
  H.env_wf hB h.run (ws := ws) (rs := rs) rfl rfl rfl hws hrs

/-- What a walk wrote. -/
theorem step_same (hB : B ≤ S) (hws : ws.Sublist (writerRegions a)) (hwl : ∀ i ∈ wl, i < ws.length) {vs : Nat → BitVec 64} {ret p : BitVec 64}
    (h : InLim (envS B m0 ws rs m vs ret) (limS fl wl) p) : StepW B fl ws wl m0 p := by
  have hf := (H.frame hB (o := 0) (by omega)).1
  rw [show base B m0 + BitVec.ofNat 64 0 = base B m0 from BitVec.add_zero _] at hf
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    cases hb
    refine .inl ⟨r, hr, ?_⟩
    simp only at h1 h2
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hb' : ws[i]? = some (b, sz) := by
      have : (((base B m0, B + 8) :: ws) ++ rs)[i + 1]? = some (b, sz) := hb
      rwa [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (hwl i hi)] at this
    have hr := hws.subset (List.mem_of_getElem? hb')
    have hn := (H.regions.bytes _ hr).2.1
    have h8 : sz = 8 := by
      simp only [writerRegions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
      omega
    subst h8
    refine .inr ⟨i, hi, _, hb', (Sym.inRange_iff hn).mpr ?_⟩
    show b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + 8
    simp only at h1 h2
    omega

/-- **The state after a walk** that keeps `OS_FUNCTIONS`. -/
theorem step (hB : B ≤ S) (hlo : ∀ r ∈ fl, r.2 ≤ B) (h : St B sv rt S σ0 a m0 σ m) (hws : ws.Sublist (writerRegions a))
    (hr : Run rt σ σ (StepW B fl ws wl m0) m m1) (hd : m1.df = false) (hsv : ∀ q ∈ sv', (q ∈ sv ∧ (∀ r ∈ fl, q.1 + 8 ≤ r.1 ∨ r.2 ≤ q.1) ∧ q.1 ≤ B) ∨
      WordAt m1.dmem (base B m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat) : St B sv' rt S σ0 a m0 σ m1 := by
  refine ⟨h.run.trans (hr.mono fun p ↦ H.step_wr hB hlo hws), hd, fun q hq ↦ (hsv q hq).elim (fun ⟨h1, h2, h3⟩ ↦ ?_) id⟩
  refine H.word_frame hB h.run hr (o := q.1) (n := 8) (by omega) (fun p hp _ hs hw ↦ ?_) (h.saved q h1)
  rcases hw with ⟨r, hr, hw⟩ | ⟨i, -, r, h4, h5⟩
  · have := h2 r hr
    omega
  · exact (H.region ⟨r, hws.subset (List.mem_of_getElem? h4), h5⟩).2.2.1 hs

/-- **The state after a call**, RSP at the frame's base. -/
theorem called (hS : B + Sf ≤ S) (h : St B sv rt S σ0 a m0 σ m) (hsp : rspOf m = base B m0) {G : BitVec 64 → Prop}
    (hG : ∀ p, G p → InRegions (writerRegions a) p) (h1 : RtPost rt Sf σ σ' G m m1) (h2 : NoGift σ σ' m) (h3 : σ'.live = σ.live)
    (h4 : HoleKept m m1) (h5 : OsStep m.dmem m1.dmem) (hd : m1.df = false) (hsv : ∀ q ∈ sv, q.1 ≤ B) : St B sv rt S σ0 a m0 σ' m1 :=
  let ⟨h6, h7⟩ := H.back hS hsp hG h1 h2 h3 h4 h5
  ⟨h.run.trans h7, hd, H.saved (by omega) h.run h6 hsv h.saved⟩

/-- A word of a writer's region that a walk does not write. -/
theorem region_word (hB : B ≤ S) (hlo : ∀ r ∈ fl, r.2 ≤ B) (h : St B sv rt S σ0 a m0 σ m) (hws : ws.Sublist (writerRegions a))
    (hr : Run rt σ σ (StepW B fl ws wl m0) m m1) {r : BitVec 64 × Nat} (hrm : r ∈ writerRegions a)
    (hoff : ∀ i ∈ wl, ∀ r', ws[i]? = some r' → Apart r.1 r.2 r'.1 r'.2) {v : Nat} (hw : WordAt m.dmem r.1 r.2 v) :
    WordAt m1.dmem r.1 r.2 v := by
  have hn := (H.regions.bytes r hrm).2.1
  have hin : ∀ i < r.2, InRegions (writerRegions a) (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ ⟨r, hrm, inRange_at hn hi⟩
  have hf := H.call.1.1.1
  refine hr.word hw (fun i hi ↦ h.run.not_own (H.region (hin i hi)).1 (H.region (hin i hi)).2.1) fun i hi hx ↦ ?_
  rcases hx with ⟨q, hq, hx⟩ | ⟨j, hj, r', h1, h2⟩
  · have := hlo q hq
    exact (H.region (hin i hi)).2.2.1 (H.ret_iff.mpr (by omega))
  · exact not_inRange_of_apart hn (H.regions.bytes r' (hws.subset (List.mem_of_getElem? h1))).2.1 (hoff j hj r' h1) (inRange_at hn hi) h2

/-- The writer's error and the borrow flag, after a walk that writes at most `OS_FUNCTIONS` of the writer's regions. -/
theorem step_keep (hB : B ≤ S) (hlo : ∀ r ∈ fl, r.2 ≤ B) (h : St B sv rt S σ0 a m0 σ m) (hws : ws.Sublist (writerRegions a))
    (hr : Run rt σ σ (StepW B fl ws wl m0) m m1) (ho : ∀ i ∈ wl, ws[i]? = some (addrOf hrkOsFunctions, 8)) : KeepW a m.dmem m1.dmem := by
  have hx : ∀ i ∈ wl, ∀ r', ws[i]? = some r' → r' = (addrOf hrkOsFunctions, 8) := fun i hi r' h ↦ Option.some.inj (h.symm.trans (ho i hi))
  exact ⟨fun v ↦ H.region_word hB hlo h hws hr (r := (a + 8#64, 8)) (.head _) fun i hi r' h ↦ hx i hi r' h ▸ H.aparts.2.1,
    fun v ↦ H.region_word hB hlo h hws hr (r := (addrOf stderrLabel + 16#64, 8)) (.tail _ (.head _)) fun i hi r' h ↦ hx i hi r' h ▸ H.aparts.2.2⟩

/-- A walk keeps the runtime's memory. -/
theorem step_own (hB : B ≤ S) (hlo : ∀ r ∈ fl, r.2 ≤ B) (h : St B sv rt S σ0 a m0 σ m) (hws : ws.Sublist (writerRegions a))
    (hs : SameOutside m.dmem m1.dmem (StepW B fl ws wl m0)) : ∀ p, σ.own p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦
  hs p fun hw ↦ (H.not_own h.run (H.step_wr hB hlo hws hw)).1 hp

/-- **The state after a call that writes the runtime's memory and its stack only.** -/
theorem called_false (hS : B + Sf ≤ S) (h : St B sv rt S σ0 a m0 σ m) (hsp : rspOf m = base B m0)
    (h1 : RtPost rt Sf σ σ' (fun _ ↦ False) m m1) (h2 : NoGift σ σ' m) (h3 : σ'.live = σ.live) (h4 : HoleKept m m1) (hd : m1.df = false)
    (hsv : ∀ q ∈ sv, q.1 ≤ B) : St B sv rt S σ0 a m0 σ' m1 ∧ KeepW a m.dmem m1.dmem := by
  have hreg : ∀ p, InRegions (writerRegions a) p → ¬ scratch m Sf p := fun p hp hs ↦ by
    have h1 := H.call.1.1.1
    have h2 := H.call.1.1.2.1
    have hf : (rspOf m).toNat = (rspOf m0).toNat - B := by rw [hsp]; exact toNat_sub_of_le (by omega)
    rw [scratch_iff (by omega), hf] at hs
    exact (H.region hp).2.2.1 (H.ret_iff.mpr (by omega))
  have hk : ∀ p, InRegions (writerRegions a) p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ h1.2.2.2.1 p fun h' ↦ by
    have hn := H.not_own h.run (.inr hp)
    rcases h' with h' | h' | h' | h'
    · exact hn.1 h'
    · exact hreg p hp h'
    · exact h'
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hn.2 h'
  have hw : ∀ r ∈ writerRegions a, ∀ v, WordAt m.dmem r.1 r.2 v → WordAt m1.dmem r.1 r.2 v := fun r hr v hv ↦
    hv.of_agree fun i hi ↦ hk _ ⟨r, hr, inRange_at (H.regions.bytes r hr).2.1 hi⟩
  exact ⟨H.called hS h hsp (fun _ h ↦ h.elim) h1 h2 h3 h4 (.inl fun i hi ↦ hk _ (os_off (inRange_at H.wraps.2.2 hi))) hd hsv,
    hw _ (.head _), hw _ (.tail _ (.head _))⟩

/-- **The state after a call that writes its stack only.** -/
theorem called_quiet (hS : B + Sf ≤ S) (h : St B sv rt S σ0 a m0 σ m) (hsp : rspOf m = base B m0) (hq : NoEffectPost Sf m m1)
    (hd : m1.df = false) (hsv : ∀ q ∈ sv, q.1 ≤ B) :
    St B sv rt S σ0 a m0 σ m1 ∧ (∀ p, σ.own p → m1.dmem.get? p = m.dmem.get? p) ∧ KeepW a m.dmem m1.dmem := by
  have hw : ∀ p, scratch m Sf p → LowF B a m0 p ∧ WrF S a m0 p := fun p hp ↦ H.low_wr hS hsp (.inl hp)
  have hreg : ∀ p, InRegions (writerRegions a) p → ¬ scratch m Sf p := fun p hp hs ↦ by
    have h1 := H.call.1.1.1
    have h2 := H.call.1.1.2.1
    have hf : (rspOf m).toNat = (rspOf m0).toNat - B := by rw [hsp]; exact toNat_sub_of_le (by omega)
    rw [scratch_iff (by omega), hf] at hs
    exact (H.region hp).2.2.1 (H.ret_iff.mpr (by omega))
  have hr : Run rt σ σ (scratch m Sf) m m1 := Run.of_writes h.run.rtAt hq.2.2 hq.1 (fun p hp ↦ (H.not_own h.run (hw p hp).2).1)
    (fun p hp ↦ (H.not_own h.run (hw p hp).2).2) (fun l hl i hi hx ↦ (H.wr (hw _ hx).2).2.2 l hl i hi rfl)
    (H.os_keep hq.1 fun p hp ho ↦ hreg p (os_off ho) hp)
  have hk : ∀ r ∈ writerRegions a, ∀ v, WordAt m.dmem r.1 r.2 v → WordAt m1.dmem r.1 r.2 v := fun r hr v hv ↦
    hv.of_agree fun i hi ↦ hq.1 _ (hreg _ ⟨r, hr, inRange_at (H.regions.bytes r hr).2.1 hi⟩)
  exact ⟨⟨h.run.trans (hr.mono fun p hp ↦ (hw p hp).2), hd, H.saved (by omega) h.run (hr.mono fun p hp ↦ (hw p hp).1) hsv h.saved⟩,
    fun p hp ↦ hq.1 p fun hs ↦ (H.not_own h.run (hw p hs).2).1 hp, hk _ (.head _), hk _ (.tail _ (.head _))⟩

/-- `OS_FUNCTIONS` after a walk that does not write it. -/
theorem step_os (hB : B ≤ S) (hlo : ∀ r ∈ fl, r.2 ≤ B) {d d' : DataMem} (h : SameOutside d d' (StepW B fl ws wl m0)) (hws : ws.Sublist (writerRegions a))
    (hoff : ∀ i ∈ wl, ∀ r, ws[i]? = some r → r ≠ (addrOf hrkOsFunctions, 8)) : OsStep d d' := by
  refine H.os_keep h fun p hp ho ↦ ?_
  have hf := H.call.1.1.1
  rcases hp with ⟨q, hq, hp⟩ | ⟨i, hi, r, h1, h2⟩
  · have := hlo q hq
    exact H.stack_os (H.ret_iff.mpr (by omega)) ho
  · have hr := hws.subset (List.mem_of_getElem? h1)
    simp only [writerRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact not_inRange_of_apart H.wraps.1 H.wraps.2.2 H.aparts.2.1 h2 ho
    · exact not_inRange_of_apart H.wraps.2.1 H.wraps.2.2 H.aparts.2.2 h2 ho
    · exact hoff i hi _ h1 rfl

end

end

end WriterBase

public section

theorem Wr.KeepW.refl [Kraken.Labels] {a : BitVec 64} {d : DataMem} : KeepW a d d := ⟨fun _ h ↦ h, fun _ h ↦ h⟩

theorem Wr.KeepW.trans [Kraken.Labels] {a : BitVec 64} {d d1 d2 : DataMem} (h1 : KeepW a d d1) (h2 : KeepW a d1 d2) : KeepW a d d2 :=
  ⟨fun v h ↦ h2.1 v (h1.1 v h), fun v h ↦ h2.2 v (h1.2 v h)⟩

theorem shl32 [Kraken.Labels] {env : Env} {a : Sym} : (Sym.bin .shl .W64 a (.lit 32)).eval env = a.eval env <<< 32 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide]

theorem shr32 [Kraken.Labels] {env : Env} {a : Sym} : (Sym.bin .shr .W64 a (.lit 32)).eval env = a.eval env >>> 32 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide]
  rfl

/-- A word above the part `[0, lo)` of the frame. -/
theorem Wr.above {lo o : Nat} (h : lo ≤ o) : ∀ r ∈ [(0, lo)], o + 8 ≤ r.1 ∨ r.2 ≤ o := fun r hr ↦ .inr (by
  rw [List.mem_singleton.mp hr]
  exact h)

/-- A word on the frame, loaded. -/
theorem Wr.St.load [Kraken.Labels] {B S : Nat} {sv : List (Nat × BitVec 64)} {rt : Runtime} {σ0 σ : RtState} {a ret : BitVec 64}
    {m0 m : MachineData} {ws rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} (h : St B sv rt S σ0 a m0 σ m) {q : Nat × BitVec 64}
    (hq : q ∈ sv) : (Sym.load 0 q.1 8).eval (envS B m0 ws rs m vs ret) = q.2 :=
  load_reg (a := base B m0 + BitVec.ofNat 64 q.1) rfl (h.saved q hq)

/-- **A return** from a leaf that pops the caller's registers. -/
theorem Wr.St.back [Host] {B S : Nat} {sv : List (Nat × BitVec 64)} {rt : Runtime} {σ0 σ : RtState} {a ret : BitVec 64}
    {m0 : MachineData} {st : MachineState} {ws rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} (h : St B sv rt S σ0 a m0 σ st.data)
    {lf : Leaf} {k : Nat} {st' : MachineState} (hl : lf.Holds (envS B m0 ws rs st.data vs ret) k st')
    (hsp : lf.S.reg .rsp = some (.ptr 0 (B + 8 : Nat))) (hst : lf.stop = .ret (.load 0 B 8)) (hr : (B, (retOf m0).toBitVec) ∈ sv) :
    BackFrom m0 st' := by
  obtain ⟨c, s, stop⟩ := lf
  subst hst
  refine ⟨?_, ?_⟩
  · rw [show st'.pc = Int64.ofBitVec _ from hl.2.2, h.load hr]
    exact Int64.ofBitVec_toBitVec _
  · refine (hl.1.regs .rsp _ hsp).trans ?_
    show rspOf m0 - BitVec.ofNat 64 B + BitVec.ofInt 64 _ = _
    rw [BitVec.ofInt_natCast, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ x ∈ l, P x
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hx => allOf_mem h.2 _ hx

private theorem regionsOk : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk l⟩

/-- **A walk from a state between walks.** At each leaf, what it wrote: a `Run` if `OS_FUNCTIONS` is as `OsStep` says. -/
theorem WriterBase.walk [Host] {rt : Runtime} {S B : Nat} {fl : List (Nat × Nat)} {σ0 σ : RtState} {a : BitVec 64} {m0 : MachineData} {st : MachineState}
    {ws rs : List (BitVec 64 × Nat)} {wl szs cuts : List Nat} {sv : List (Nat × BitVec 64)} {code : List Directive} {k i : Nat}
    {jt : List (Nat × Nat)} {lv : List Leaf} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {bds : List (Sym × Nat)}
    {als : List (Sym × Nat × Int)} {kn : List Write} (H : WriterBase rt S σ0 a m0) (hB : B ≤ S) (hlo : ∀ r ∈ fl, r.2 ≤ B)
    (h : St B sv rt S σ0 a m0 σ st.data) (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (cutS B ws.length szs regs labs bds als kn) = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hws : ws.Sublist (writerRegions a)) (hrs : ∀ r ∈ rs, ReadAt S a m0 st.data r) (vs : Nat → BitVec 64) (j : Nat)
    (hret : rets j lv = true) (hwl : ∀ i ∈ wl, i < ws.length) (hlim : lv.all (fun lf ↦ writesWithin lf.S (limS fl wl)) = true)
    (hszs : szs = (ws ++ rs).map (·.2))
    (hregs : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec)) regs)
    (hlabs : AllOf (fun p ↦ (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labs)
    (hbds : AllOf (fun p ↦ (p.1.eval (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bds)
    (hals : AllOf (fun p ↦ p.1.eval (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec) =
      (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) als)
    (hkn : AllOf (fun w ↦ ∀ i < w.n, st.data.dmem.get? ((envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec)) i)) kn)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec) k st' →
      SameOutside st.data.dmem st'.data.dmem (StepW B fl ws wl m0) →
      (OsStep st.data.dmem st'.data.dmem → Run rt σ σ (StepW B fl ws wl m0) st.data st'.data) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  subst hszs
  have hwf := H.envS_wf hB h hws hrs (vs := vs) (ret := (Host.addrOf (k + j)).toBitVec)
  have hl : (((ws ++ rs).map (·.2)).length - ws.length) = rs.length := by
    rw [List.length_map, List.length_append, Nat.add_sub_cancel_left]
  have hm : Match (envS B m0 ws rs st.data vs (Host.addrOf (k + j)).toBitVec) (cutS B ws.length ((ws ++ rs).map (·.2)) regs labs bds als kn) st.data := by
    unfold cutS
    rw [hl]
    exact { match_ofMachine_ro (m := st.data) (vars := vs) (ret := (Host.addrOf (k + j)).toBitVec) (ro := List.range' (ws.length + 1) rs.length)
      (regionsOk (((base B m0, B + 8) :: ws) ++ rs)) hregs hlabs hbds hals with
        known := fun w hw ↦ allOf_mem hkn w hw }
  refine walk_run hp hw hwf (rets_ok hret rfl) hpc hm (limS fl wl) (fun lf hlf ↦ List.all_eq_true.mp hlim lf hlf) fun lf hlf st' h1 hk hs ↦ ?_
  have hs' : SameOutside st.data.dmem st'.data.dmem (StepW B fl ws wl m0) := hs.mono fun p ↦ H.step_same hB hws hwl
  have hwr := fun p ↦ H.step_wr (wl := wl) hB hlo hws (p := p)
  exact cont lf hlf st' h1 hs' fun ho ↦ Run.of_writes h.run.rtAt hk hs' (fun p hp ↦ (H.not_own h.run (hwr p hp)).1)
    (fun p hp ↦ (H.not_own h.run (hwr p hp)).2) (fun l hl i hi hx ↦ (H.wr (hwr _ hx)).2.2 l hl i hi rfl) ho

end

end ProverAsm.Runtime.Eprint
