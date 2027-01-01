module

public import ProverX64V3Clmul.Ntt.Transpose.JobReg
public import ProverX64V3Clmul.Ntt.Transpose.Spec
public import ProverAsm.Runtime.OnceOwner
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.Transpose.Walks
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: the entry's segment, and the run to the head

- `entry_seg`: from the closure's entry to `__tls_get_addr`, where the segment ends. Its argument is `SCRATCH`'s
  `tls_index`, whose bytes are the named input `Site.tls`.
- `At15`: the boundary at its return, with the worker's thread-local block.
- `pro_head`: from there to the task loop's head at the first tile. The run writes the claim's stack only.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- **At the closure's entry**, in a memory with the claim's return address. -/
def AtEntry (D : Disp) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = D.job.entry ∧ (∃ d, st.data = { m0 with dmem := d }) ∧
    ProverX64V3Clmul.Runtime.ReservePcsSeg.W8 st.data.dmem (rspOf m0) (r16 m0)

/-- **At the return of `__tls_get_addr`**: ghost `42` the worker's block, ghost `20` the closure. -/
def At15 [Host] (k : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ g, Anch k m0 (r16 m0) c15 g st ∧ g 42 = D.tbs c.worker ∧ g 20 = t.cl

end

public section

/-- The entry's walk with the word at RDI read-only has the same leaves. -/
theorem wEntryRo : runRo code jt cuts entry.i entry.S [1, 2, 3] =
    run code jt cuts entry.i entry.S := by
  rw [wEntry]; decide +kernel

variable [Host] {k : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {u : Nat}
  {line : BitVec 64 × Nat} {st : MachineState}

theorem At15.stay (h : At15 k D t c m0 st)
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0) {M : DataMem}
    (hag : ∀ q, Own D t c m0 q → M.get? q = st.data.dmem.get? q) :
    At15 k D t c m0 ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨g, ha, h1, h2⟩ := h
  exact ⟨g, ha.stay (u := 0) movable_c15 hp rfl (j := 4) rfl (Nat.le_refl 4) (fun h' => absurd h' (Nat.lt_irrefl 4))
    (fun h' => absurd h' (by decide)) hag, h1, h2⟩

omit [Host] in
/-- A claim's entry holds its return address. -/
theorem entry_word {N : Nat} (h0 : StackOk m0 N) :
    ProverX64V3Clmul.Runtime.ReservePcsSeg.W8 m0.dmem (rspOf m0) (r16 m0) := by
  have e := ProverX64V3Clmul.Runtime.ReservePcsSeg.W8.of_ret (m := m0) fun i hi => by
    have h := h0.2.2 (N + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at h
  rw [retOf_eq_word, Int64.toBitVec_ofBitVec] at e
  exact e

omit [Host] in
/-- The return address, as the word at the entry's RSP. -/
theorem word_of_w8 {d : DataMem} {a v : BitVec 64} (h : ProverX64V3Clmul.Runtime.ReservePcsSeg.W8 d a v) :
    NativeRustcX64.word d a = v :=
  ProverAsm.Commit.X64.word_of_bytes h

/-- The entry's regions are the claim's bytes, the frame alone written. -/
theorem entry_in (h : Site D t) (r : Rest D t c m0 γ line st.data.dmem) {x : Ctx}
    (hxe : x = jctx D t c m0 γ.rt line u st.data.dmem) :
    Cut.In (jConf D t c m0 γ).Rd (jConf D t c m0 γ).Wr { entry.toCut with ro := [1, 2, 3] } (g0 x) := by
  subst hxe
  have hx := jctx_ok h r u
  have hb : BodyIn (jConf D t c m0 γ) (jctx D t c m0 γ.rt line u st.data.dmem) := body_in h r.pre.1
  intro j b n hreg i hi
  have hreg' : (entry.envAt 0 (g0 (jctx D t c m0 γ.rt line u st.data.dmem))
      (jctx D t c m0 γ.rt line u st.data.dmem).m0).regions[j]? = some (b, n) := hreg
  rcases entry_regions hreg' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [g0_17]
    have hs := (hx.frameByte hi).2.1
    exact ⟨hb.rd _ (.inl hs), fun _ => hb.wr _ (.inl hs)⟩
  · rw [g0_5]
    exact ⟨hb.rd _ (ro_read (by simp [roRegions, bodyRegions, TCapture.reads]) rfl i hi),
      fun h' => absurd (by decide) h'⟩
  · rw [g0_18]
    exact ⟨hb.rd _ (.inr (.inr (.inr (.inl (inRange_self hi))))), fun h' => absurd (by decide) h'⟩
  · rw [g0_19]
    exact ⟨hb.rd _ (.inr (.inr (.inr (.inr (inRange_self hi))))), fun h' => absurd (by decide) h'⟩

/-- **The entry's segment**: to `__tls_get_addr`. -/
theorem entry_seg (hp : NativeRustcX64.Placed code k) (h : Site D t) (w : Here D c γ st.data.dmem)
    (b : Base D t c m0 c.start (γ.tok c.worker) st) (he : AtEntry D m0 st) {A : Prop} (hA0 : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : i + 1 ≠ n c)
    (hB : ∀ s, Base D t c m0 c.start (γ.tok c.worker) s → At15 k D t c m0 s →
      B c m0 (i + 1) (γ.tok c.worker) s) :
    Eventually (jConf D t c m0 γ).tr (fun s =>
      QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ)
        (jWr D True t.ClaimW c m0 γ) s (SegPost D True A t.ClaimW Q n B c m0 i γ st fun _ => False)) st := by
  obtain ⟨line, r⟩ := b.rest w
  have hx := jctx_ok h r c.start
  have hroom := h.room
  have h0 : StackOk m0 D.S := b.pre.2.2.2.1
  have esi : (reg m0 .rsi).toNat = c.start := r.pre.2.1
  have edx : (reg m0 .rdx).toNat = c.stop := r.pre.2.2.1
  obtain ⟨hpc0, ⟨d0, hd0⟩, hw8⟩ := he
  have hw := word_of_w8 hw8
  have est : st = ⟨(jctx D t c m0 γ.rt line c.start st.data.dmem).m0, Host.addrOf k⟩ := by
    have e1 : st.data = { m0 with dmem := st.data.dmem } := by rw [hd0]
    have e2 : st.pc = Host.addrOf k := hpc0.trans (h.entry.trans (hp.label code_0))
    calc st = ⟨st.data, st.pc⟩ := rfl
      _ = _ := by rw [e2]; exact congrArg (fun m => (⟨m, Host.addrOf k⟩ : MachineState)) e1
  have hA := entry_at (k := k) hx
  suffices H : Eventually (jConf D t c m0 γ).tr (fun s =>
      QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ)
        (jWr D True t.ClaimW c m0 γ) s (SegPost D True A t.ClaimW Q n B c m0 i γ st fun _ => False))
      ⟨(jctx D t c m0 γ.rt line c.start st.data.dmem).m0, Host.addrOf k⟩ by rwa [← est] at H
  have hreg0 : ∀ q : Reg64, q.idx < 18 → (entry.envAt k (g0 (jctx D t c m0 γ.rt line c.start st.data.dmem))
      (jctx D t c m0 γ.rt line c.start st.data.dmem).m0).vars q.idx = reg m0 q := fun q hq =>
    (entryG_low (labs := gotLabs ["memcpy", "memset"]) hq).trans
      (fixedG_reg (jctx D t c m0 γ.rt line c.start st.data.dmem).m0 176 q)
  refine At2.walkRo (jConf D t c m0 γ).lift hp hA (by decide) (entry_in h r rfl) (wEntryRo.trans wEntry)
    ⟨trivial, rfl, trivial⟩ ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  · -- no task: a claim has one
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, Bool.not_eq_true'] at hc1
    rw [show (entry.envAt k (g0 (jctx D t c m0 γ.rt line c.start st.data.dmem))
        (jctx D t c m0 γ.rt line c.start st.data.dmem).m0).vars 4 = reg m0 .rsi from hreg0 .rsi (by decide),
      show (entry.envAt k (g0 (jctx D t c m0 γ.rt line c.start st.data.dmem))
        (jctx D t c m0 γ.rt line c.start st.data.dmem).m0).vars 3 = reg m0 .rdx from hreg0 .rdx (by decide)] at hc1
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not] at hc1
    rw [esi, edx] at hc1
    exact absurd w.claim.1 hc1
  · -- the call of `__tls_get_addr`
    have hwi : writesWithin wEntry.S1 [(0, 0, 176)] = true := by
      have := wEntry_1
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2
    have hk : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
    have hs : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) :=
      (hm.sameOutside_within hA.wf hwi).mono fun a ha =>
        jctx_stk h (hx.frameLim (c := entry) rfl g0_17 (by decide) ha).1
    have hsp : rspOf s.data = rspOf m0 - 176#64 := (hm.regs .rsp _ wEntry_1_regs.1).trans (by
      show (entry.envAt k (g0 (jctx D t c m0 γ.rt line c.start st.data.dmem))
        (jctx D t c m0 γ.rt line c.start st.data.dmem).m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (b := g0 (jctx D t c m0 γ.rt line c.start st.data.dmem) 17) (n := 184) rfl, g0_17,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl)
    have hdi : reg s.data .rdi = tlsIndex :=
      (hm.regs .rdi _ wEntry_1_regs.2).trans tlsIndex_operand
    have hdf : s.data.df = false := hm.df.trans hx.1
    have hq : QuietCall D m0 γ st.data.dmem D.rt.budget s.data :=
      QuietCall.of h.ok w.claim b.stk h0 w.ghost w.solid hk hs hdf (j := 176) hsp (by omega)
    -- the `tls_index` is the dispatch's
    have hR : ∀ q, InRange tlsIndex 16 q → Shared t D.job.data q := fun q hq =>
      .inl ⟨(tlsIndex, 16), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
    have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local b.stk w.claim hq
    have htl : ∀ j < 16, s.data.dmem.get? (tlsIndex + BitVec.ofNat 64 j) =
        D.mem.get? (tlsIndex + BitVec.ofNat 64 j) := fun j hj => by
      have hin := hR _ (inRange_self hj)
      exact (hs _ fun h' => (h.bytes _ (.inl hin)).1 (loc h')).trans (b.mem _ hin)
    refine hq.tlsIn trivial hA0 hn (Nat.le_refl _)
      (.of_sub b.pre.2.2.2.2.1 hsp (by decide) hdf) hpc.1 ?_ ?_ (fun q hq => ?_)
      fun σ' s3 hpost hlive e1 e2 e3 hrax => ?_
    · rw [hdi]
      exact fun j hj => by rw [htl j hj]; exact h.tls.1 j hj
    · rw [hdi]
      exact h.tls.2.1
    · rw [hdi] at hq
      exact hR q hq
    · have hown := quiet_own h b.pre b.stk w.claim w.solid hq (by omega) hsp hpost
      obtain ⟨line', hl', ht'⟩ := b.line
      obtain ⟨-, hline⟩ := hq.line h.ok w.claim w.solid hpost hlive hl' ht'
      have solid : ∀ q, Shared t D.job.data q ∨ InRange t.out (8 * t.outLen) q →
          s3.data.dmem.get? q = st.data.dmem.get? q := fun q hq' => by
        obtain ⟨b1, b2, b3, -⟩ := h.bytes q hq'
        exact hq.solid w.solid hpost b2 b3 b1
      refine hB s3 (b.of_same (Nat.le_of_lt w.claim.1) (fun q hq => solid q (.inl hq))
        (fun q hq => solid q (.inr (h.out w.claim hq))) e3 ⟨line', hline, ht'⟩) ?_
      have back := Anch.back (m0 := m0) (B := c15) (d2 := { s3.data with dmem := s.data.dmem }) hA hw hm wEntry_1
        (Nat.le_refl 4) rfl (fun r hr => hpost.1.1 r hr) e2 rfl (fun q hq => by simp [c15, pro] at hq)
      have at3 := back.stay (D := D) (t := t) (c := c) (u := 0) movable_c15 b.pre rfl (j := 4) rfl (Nat.le_refl 4)
        (fun h' => absurd h' (Nat.lt_irrefl 4)) (fun h' => absurd h' (by decide)) (M := s3.data.dmem) hown
      have e : s3 = ⟨s3.data, Host.addrOf (k + c15.i)⟩ := by
        show (⟨s3.data, s3.pc⟩ : MachineState) = _
        rw [show s3.pc = Host.addrOf (k + c15.i) from e1.trans hpc.2]
      refine ⟨_, by rw [e]; exact at3, ?_, ?_⟩
      · show gC _ [(.rax, 42)] [] _ { s3.data with dmem := s.data.dmem } 42 = _
        simp only [gC, List.find?, beq_self_eq_true]
        show reg s3.data .rax = _
        have hoff : wordOf s.data.dmem (tlsIndex + 8#64) 8 = 0 := by
          refine Eq.trans ?_ h.tls.2.2.1.2
          unfold wordOf
          congr 1
          refine List.map_congr_left fun j hj => ?_
          have := htl (8 + j) (by have := List.mem_range.1 hj; omega)
          rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
          rw [this]
        rw [hrax, hdi, hoff]
        exact BitVec.add_zero _
      · show (Sym.load 1 0 8).eval (entry.envAt k (g0 (jctx D t c m0 γ.rt line c.start st.data.dmem))
          (jctx D t c m0 γ.rt line c.start st.data.dmem).m0) = _
        exact KeccakF.load_of_wordAt (by
          rw [Env.base_eq (b := g0 (jctx D t c m0 γ.rt line c.start st.data.dmem) 5) (n := 8) rfl, g0_5,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact hx.capture.1)

/-- The worker's cell is no outer memory of the claim's call, and data memory at its start. -/
theorem cell_out {x : Ctx} (hx : Ok x) {q : BitVec 64} (hq : InRange x.cell scratchCellBytes q) :
    ¬ (x.Out q ∨ Unm x.m0 q) := by
  have hts := hx.tls 0 hx.tlsT
  rintro ((ho | ho | ho) | ho)
  · exact hx.scratchOff 0 hx.tlsT _ (.inl hq) (outLow ho)
  · exact (hts.2.2.2.1 _ hq).1 ho
  · exact (hts.2.2.2.1 _ hq).2 ho
  · exact not_isSome ho (LocalJob.mapped_at hts.1.2.2.2.2.2.2.2.2.1 hq)

/-- **From the return of `__tls_get_addr` to the head at the first tile.** The run writes the claim's stack only. -/
theorem pro_head (hp : NativeRustcX64.Placed code k) (h : Site D t)
    (b : Base D t c m0 c.start (γ.tok c.worker) st) (r : Rest D t c m0 γ line st.data.dmem)
    (ha : At15 k D t c m0 st) {x : Ctx} (hxe : x = jctx D t c m0 γ.rt line c.start st.data.dmem) :
    Eventually (jConf D t c m0 γ).tr (fun s => (∃ g, At2 k x.m0 176 x.Out (Hh x) head (Ph x) g s (rtRel x.Rel)) ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S)) st := by
  subst hxe
  have hx := jctx_ok h r c.start
  have hi := jctx_idx h r c.start
  have hbd : BodyIn (jConf D t c m0 γ) (jctx D t c m0 γ.rt line c.start st.data.dmem) := body_in h r.pre.1
  obtain ⟨g, ha, g42, g20⟩ := ha
  have h15 : At2 k (jctx D t c m0 γ.rt line c.start st.data.dmem).m0 176
      (jctx D t c m0 γ.rt line c.start st.data.dmem).Out NoH c15
      (P15 (jctx D t c m0 γ.rt line c.start st.data.dmem)) g st
      (rtRel (jctx D t c m0 γ.rt line c.start st.data.dmem).Rel) :=
    ha.cut movable_c15 rfl hx rfl (j := 4) rfl (Nat.le_refl 4) (fun h' => absurd h' (Nat.lt_irrefl 4))
      (fun h' => absurd h' (by decide)) (fun _ h => h) (X := fun _ => False) (fun _ _ => rfl) (ha.word movable_c15)
      (fun _ h => h.elim) ⟨g42, g20, kept0 hx, b.df⟩
  -- the closure's own writes: its stack and the cell
  let C : X64.Conf := X64.Conf.claim D.rt (jConf D t c m0 γ).Rd
    (BodyWr (jctx D t c m0 γ.rt line c.start st.data.dmem))
  have hb' : BodyIn C (jctx D t c m0 γ.rt line c.start st.data.dmem) := ⟨hbd.rd, fun _ h => h⟩
  have hlt : (reg (jctx D t c m0 γ.rt line c.start st.data.dmem).m0 .rsi).toNat <
      (reg (jctx D t c m0 γ.rt line c.start st.data.dmem).m0 .rdx).toNat := by
    show (reg m0 .rsi).toNat < (reg m0 .rdx).toNat
    rw [r.pre.2.1, r.pre.2.2.1]
    exact r.claim.1
  have run17 := run_writes (rt := D.rt.loose) ((c15_c16 (C := C) hp hx hi hb' h15).bindR fun _ ⟨_, h16⟩ =>
    c16_c17 (C := C) hp hx hi hb' h16)
  have run : Eventually C.tr (fun s =>
      (∃ g, At2 k (jctx D t c m0 γ.rt line c.start st.data.dmem).m0 176
        (jctx D t c m0 γ.rt line c.start st.data.dmem).Out (Hh (jctx D t c m0 γ.rt line c.start st.data.dmem)) head
        (Ph (jctx D t c m0 γ.rt line c.start st.data.dmem)) g s
        (rtRel (jctx D t c m0 γ.rt line c.start st.data.dmem).Rel)) ∧
      SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S)) st := by
    refine Eventually.bindR run17 fun s ⟨⟨g', h17⟩, hs⟩ => ?_
    have hs17 : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := fun q hq => by
      by_cases hc : InRange (jctx D t c m0 γ.rt line c.start st.data.dmem).cell scratchCellBytes q
      · refine h17.frame q ?_
        rintro (h' | h' | h')
        · exact hq (jctx_stk h (hx.frameLim (c := c17) rfl (g17_eq h17) (by decide) h').1)
        · exact h'
        · exact cell_out hx hc h'
      · exact hs q fun h' => h'.elim (fun h' => hq (jctx_stk h h')) hc
    exact (c17_headL (C := C) hp hx hlt r.pre.2.1.symm hb' h17).monoR fun s' ⟨hA, hs'⟩ =>
      ⟨hA, fun q hq => (hs' q fun h' => hq (jctx_stk h h')).trans (hs17 q hq)⟩
  refine (Eventually.of_imp (fun s P hs => runStepIn_mono (fun _ h => h) (fun q hq => hbd.wr q hq) hs) run).monoR
    fun s ⟨⟨g', hA⟩, hs⟩ =>
      ⟨⟨g', hA⟩, r.kept h rfl hA.kept (hs.mono fun q hq => .inr (.inl hq)) fun b hb j hj => ?_, hs⟩
  -- the old lines are off the stack
  have hb' := hb
  rw [r.tok] at hb'
  obtain ⟨rfl, -⟩ := mem_lineTok.1 hb'
  rw [hs _ fun h' => r.scratch_off h (.inr (inRange_self hj)) h']
  exact r.cellAt.2.2.2.2.2.2.2.1 j hj

end

#guard_axioms entry_seg
#guard_axioms pro_head

end ProverX64V3Clmul.Ntt.Transpose
