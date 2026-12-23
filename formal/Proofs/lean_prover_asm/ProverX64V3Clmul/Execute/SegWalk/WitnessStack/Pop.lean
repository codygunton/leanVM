module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Err
public import ProverX64V3Clmul.Execute.Pop
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): `Stream::pop`, its success

- `chk_at`: `b + len ≤ MAX_CELLS`, from the entry to `chk` (904) with `PC`;
- `popStream_ok`: the model's pop of the stream: its entry, of `len` values, the cursor one more;
- `popPre_of`: `Pop.PopPre` at the call, from `WitnessPre` (the stream's 40 bytes `StreamBlockOk`,
  its entry a `Vec` on the shared reads);
- `pop_ok`: the pop succeeding in the model, the call (`Pop.pop_spec`'s contract) returns at
  `popRet` (915) with `POk`: the result `Ok` of the entry's values, the streams `st` in memory, the
  machine stepped from the entry writing also the stream's cursor (`nextBytes`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run Stream popStream)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open FrameAddress (Out NoH frameBytes edgeOk2_lim frame_sub frame_byte frame_of RcIns rc_frame
  inLim_of)
open LeanVM.Parameters (E)

@[expose] public section

/-- **At `chk`**: the entry's facts, the run within `MAX_CELLS`. -/
def PC [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (base len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P0 c r sp base len g d ∧ c.fp + base + len ≤ maxCells

/-- **After the pop, succeeding**: the ghosts, the direction flag, the run within `MAX_CELLS`; the
model's pop of `vs` leaving the streams `st`; the result `Ok` (its first 4 bytes `-1`) of the
values at `ptr`, `vs.length` of them, each a word of the shared reads `rd`; the streams `st` in
memory; the machine stepped from the entry writing also the stream's cursor. -/
def POk [Kraken.Labels] (c : HCtx) (rd : BitVec 64 → Prop) (r : Run) (sp : BitVec 64)
    (es : Nat → BitVec 64 × Nat) (base len : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  Gh c r sp base len g ∧ d.df = false ∧ c.fp + base + len ≤ maxCells ∧
    ∃ vs st, popStream r.streams c.sid len = .ok (vs, st) ∧ ∃ ptr : BitVec 64,
      WordAt d.dmem (c.R + 2312#64) 4 (2 ^ 32 - 1) ∧ WordAt d.dmem (c.R + 2320#64) 8 ptr.toNat ∧
      WordAt d.dmem (c.R + 2328#64) 8 vs.length ∧ NoWrap ptr (24 * vs.length) ∧
      (∀ j (hj : j < vs.length), WordE d.dmem (ptr + BitVec.ofNat 64 (24 * j)) vs[j] ∧
        ∀ q < 24, rd (ptr + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 q)) ∧
      (∀ i (hi : i < st.size), StreamAt d.dmem (sp + BitVec.ofNat 64 (40 * i)) (es i) st[i]) ∧
      ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
        (fun p ↦ c.W p ∨ nextBytes sp c.sid p) σ' h' c.s tb' c.m0 d

end

public section

variable [Host] {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len : Nat}

/-! ## The model -/

omit [Host] in
/-- **The model's pop succeeding**: the stream `sid` has entries, the entry at its cursor is `vs`,
of `len` values, and the streams after are `sid`'s with the cursor one more. -/
theorem popStream_ok {streams : Array Stream} {sid len : Nat} {vs : List E}
    {st : Array Stream} (h : popStream streams sid len = .ok (vs, st)) :
    ∃ (hi : sid < streams.size) (ents : Array (List E)), streams[sid].entries = some ents ∧
      ∃ (hn : streams[sid].next < ents.size), ents[streams[sid].next] = vs ∧ vs.length = len ∧
        st = streams.set! sid { streams[sid] with next := streams[sid].next + 1 } := by
  unfold popStream at h
  cases hs : streams[sid]? with
  | none => rw [hs] at h; cases h
  | some s0 =>
    obtain ⟨hi, hs0⟩ := Array.getElem?_eq_some_iff.mp hs
    rw [hs] at h
    simp only [Stream.pop, bind, Except.bind] at h
    cases he : s0.entries with
    | none => rw [he] at h; cases h
    | some ents =>
      rw [he] at h
      simp only at h
      cases hn : ents[s0.next]? with
      | none => rw [hn] at h; cases h
      | some e =>
        rw [hn] at h
        obtain ⟨hn', he'⟩ := Array.getElem?_eq_some_iff.mp hn
        by_cases hl : e.length = len
        · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          subst hs0
          exact ⟨hi, ents, he, hn', he', hl, by simp only [he]⟩
        · simp only [ne_eq, hl, not_false_eq_true, ↓reduceIte] at h
          cases h

/-! ## The stream's block -/

omit [Host] in
/-- A byte of a range is its base plus an offset within it. -/
theorem byte_of {a p : BitVec 64} {n : Nat} (hp : InRange a n p) :
    ∃ i < n, a + BitVec.ofNat 64 i = p :=
  ⟨_, hp, base_off _ _⟩

omit [Host] in
/-- The stream's address as the code forms it, `sp + (sid + 4 sid) 8`. -/
theorem streamSym_eval [Kraken.Labels] {env : Env} (h39 : env.vars 39 = sp)
    (h43 : env.vars 43 = BitVec.ofNat 64 c.sid) : streamSym.eval env = blk sp c.sid := by
  simp only [streamSym, Sym.eval, h39, h43, BinOp.apply, low_W64, ext_W64, blk]
  rw [show 40 * c.sid = (c.sid + c.sid * 4) * 8 by omega, BitVec.ofNat_mul, BitVec.ofNat_add,
    BitVec.ofNat_mul]

/-- The stream's cursor is in its 40 bytes. -/
theorem next_blk (H : WitnessPre c rd r sp es) {p : BitVec 64} (hp : nextBytes sp c.sid p) :
    InRange (blk sp c.sid) 40 p :=
  inRange_of_off (o := 32) (k := 8) H.block.noWrap (by decide) hp

/-- **The machine's footprint is apart from a stream's 40 bytes.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.StreamBlockOk.not_foot (H : HFrame c) {a : BitVec 64} (B : StreamBlockOk c rd a)
    {p : BitVec 64} (hp : Foot c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb p)
    (hq : InRange a 40 p) : False := by
  have hnwB : NoWrap a 40 := B.noWrap
  have Hh := H.on.held
  rcases hp with ⟨x, hx, hin⟩ | (hin | ⟨x, hx, b, hb, hin⟩) | ⟨e, he, hin⟩
  · exact not_inRange_of_apart' hnwB (Hh.disj.1 x hx) (B.seg x hx) hq hin
  · exact not_inRange_of_apart' hnwB Hh.table.2.1 (B.table _ List.mem_cons_self).1 hq hin
  · have ht := Hh.table
    rw [hx] at ht
    exact not_inRange_of_apart' hnwB (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb))
      ((B.table _ List.mem_cons_self).2 x hx b hb) hq hin
  · exact not_inRange_of_apart' hnwB (Hh.empty e he).1 (B.empty e he) hq hin

/-! ## `b + len ≤ MAX_CELLS` -/

/-- **From the entry to `chk`**, `b + len ≤ MAX_CELLS`. -/
theorem chk_at (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len)
    {st' : MachineState} (hm : Match (entry.envAt k (gE c r sp base len) c.m0) wEntry.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 904))
    (hc : (SBool.cmp .ult .W64 runSym (.lit 268435457)).eval
      (entry.envAt k (gE c r sp base len) c.m0) = true) :
    At2 k c.m0 8 (Out c) NoH chk (PC c r sp base len)
      (gOf [] (entry.envAt k (gE c r sp base len) c.m0)) st' := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (base := base) (len := len) H.toHandlerPre
  obtain ⟨hfp, hb, hl⟩ := nums H hh
  rw [runLt_eval hg.fp hg.bs hg.len hfp hb hl] at hc
  have hsame : ∀ q, st'.data.dmem.get? q = c.m0.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim ok_entryChk.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
  refine hA.next (B := chk) (σ := []) (p := 4) (lim := []) hm hpc ok_entryChk.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_entryChk.2
      (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
    ⟨⟨hg.over (by decide), hsame, hm.df.trans H.on.df⟩, of_decide_eq_true hc⟩

/-! ## The call -/

/-- **What the call reads at `m1`**, memory as at the entry but the frame: the stream's words
and the entry's (the shared reads `rd`) as at the entry. -/
theorem pop_words (H : WitnessPre c rd r sp es) {m1 : MachineData}
    (hw : SameOutside c.m0.dmem m1.dmem (InRange (frameReg c.R).1 (frameReg c.R).2))
    (hrsi : reg m1 .rsi = blk sp c.sid) (hsid : c.sid < r.streams.size) :
    (∀ p, rd p → m1.dmem.get? p = c.m0.dmem.get? p) ∧
      (∀ {o n v : Nat}, o + n ≤ 40 → WordAt c.m0.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v →
        WordAt m1.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v) ∧
      Pop.entriesOf m1 = (es c.sid).1 ∧ Pop.nextOf m1 = r.streams[c.sid].next ∧
      Pop.entryOf m1 = (es c.sid).1 + BitVec.ofNat 64 (24 * r.streams[c.sid].next) := by
  have hnwB : NoWrap (blk sp c.sid) 40 := H.block.noWrap
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  have hSA := H.streams.stream c.sid hsid
  have hagB : ∀ i < 40, m1.dmem.get? (blk sp c.sid + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (blk sp c.sid + BitVec.ofNat 64 i) := fun i hi ↦
    hw _ fun hq ↦ not_inRange_of_apart' hnwF hnwB H.block.frame.symm hq (inRange_off0 hi)
  have agB : ∀ {o n v : Nat}, o + n ≤ 40 → WordAt c.m0.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v →
      WordAt m1.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v := fun hon h ↦ h.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hagB _ (by omega)
  have w16 := agB (o := 16) (by decide) hSA.entries
  have w32 := agB (o := 32) (by decide) hSA.next
  have hent : Pop.entriesOf m1 = (es c.sid).1 := by
    unfold Pop.entriesOf
    rw [hrsi, w16.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnext : Pop.nextOf m1 = r.streams[c.sid].next := by
    unfold Pop.nextOf; rw [hrsi]; exact w32.2
  exact ⟨fun p hp ↦ hw p fun hq ↦ (H.rdOk p hp).2.2.2.2 (.inr hq), agB, hent, hnext,
    by unfold Pop.entryOf; rw [hent, hnext]⟩

/-- **`Stream::pop`'s precondition at the call**: from `chk` (memory as at the entry but the
frame), the stream `sid` in RSI, its entry `ents[next]` of the length in EDX. -/
theorem popPre_of (hps : Pop.popFrame + 8 ≤ c.S) (H : WitnessPre c rd r sp es) {m1 : MachineData}
    (hP : SegCallPre c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb m1)
    (hr1 : rspOf m1 = c.R - 8#64) (hk : Kept c.m0.dmem m1.dmem)
    (hw : SameOutside c.m0.dmem m1.dmem (InRange (frameReg c.R).1 (frameReg c.R).2))
    (hrdi : reg m1 .rdi = c.R + 2312#64) (hrsi : reg m1 .rsi = blk sp c.sid)
    (hsid : c.sid < r.streams.size) {ents : Array (List E)}
    (hents : r.streams[c.sid].entries = some ents) (hn : r.streams[c.sid].next < ents.size)
    (hlen : ents[r.streams[c.sid].next].length = (reg m1 .rdx).toNat % 2 ^ 32) :
    Pop.PopPre m1 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hPF : Pop.popFrame = 296 := rfl
  rw [hPF] at hps
  have hnwB : NoWrap (blk sp c.sid) 40 := H.block.noWrap
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  have hSA := H.streams.stream c.sid hsid
  obtain ⟨hd, hhdr, hnwE, hrdE, -, -⟩ := H.entries c.sid hsid ents hents _ hn
  set a := (es c.sid).1 + BitVec.ofNat 64 (24 * r.streams[c.sid].next) with ha
  obtain ⟨hrd1, agB, hent, hnext, hentry⟩ := pop_words H hw hrsi hsid
  have hrdOk : ∀ p, rd p → m1.dmem.get? p = c.m0.dmem.get? p ∧ (c.m0.dmem.get? p).isSome ∧
      ¬ c.W p := fun p hp ↦ ⟨hrd1 p hp, (H.rdOk p hp).2.1, (H.rdOk p hp).2.2.2.2⟩
  have agE : ∀ {o n v : Nat}, o + n ≤ 24 → WordAt c.m0.dmem (a + BitVec.ofNat 64 o) n v →
      WordAt m1.dmem (a + BitVec.ofNat 64 o) n v := fun hon h ↦ h.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hrdOk _ (hrdE _ (by omega))).1
  have w24 := agB (o := 24) (by decide) hSA.len
  have hlenW := agE (o := 16) (by decide) hhdr.2.2.1
  -- The numbers: `out` at `R + 2312`, the callee's frame `R - 304`.
  have hFo := frame_sub H.toHFrame (j := 2320) (n := 24) (by decide) (by decide) (by decide)
  rw [show 2320 - 8 = 2312 from rfl] at hFo
  obtain ⟨hnwO, hO, inO⟩ := hFo
  have hout : (reg m1 .rdi).toNat = c.R.toNat - 8 + 2320 := by rw [hrdi]; exact hO
  have hstk : (stackBelow m1 Pop.popFrame).toNat = c.R.toNat - 304 := by
    unfold stackBelow
    rw [hr1, KeccakGkr.toNat_sub_of_le (by rw [hR8, hPF]; omega), hR8, hPF]; omega
  have hnwStk : NoWrap (stackBelow m1 Pop.popFrame) (Pop.popFrame + 8) := by
    unfold NoWrap; rw [hstk, hPF]; omega
  have hFr : (frameReg c.R).1.toNat = c.R.toNat - 8 := hR8
  have hap := H.block.stack
  have hapF := H.block.frame
  have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
  unfold Apart at hap hapF
  rw [e2] at hap
  rw [hFr] at hapF
  simp only [frameReg, frameRegBytes, streamBytes] at hapF hap
  -- An entry byte is none of the frame's or the callees' stack.
  have offE : ∀ p, InRange a 24 p → ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p ∧
      ¬ scratchRet c.m0 (c.S + 8) p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := byte_of hp
    have hW := (hrdOk _ (hrdE i hi)).2.2
    exact ⟨fun h ↦ hW (.inr h), fun h ↦ hW (.inl h)⟩
  have hnwS : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    unfold NoWrap; rw [H.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega
  have stkW : ∀ p, InRange (stackBelow m1 Pop.popFrame) (Pop.popFrame + 8) p →
      scratchRet c.m0 (c.S + 8) p := fun p hp ↦ by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwStk, hstk, hPF] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS, H.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega
  have hnwO' : NoWrap (reg m1 .rdi) 24 := hrdi ▸ hnwO
  have inO' : ∀ p, InRange (reg m1 .rdi) 24 p → InRange (frameReg c.R).1 (frameReg c.R).2 p :=
    fun p hp ↦ inO p (hrdi ▸ hp)
  have hnwE' : NoWrap (Pop.entryOf m1) 24 := hentry ▸ hnwE
  have hrdE' : ∀ p, InRange (Pop.entryOf m1) 24 p → rd p := fun p hp ↦ by
    rw [hentry] at hp
    obtain ⟨i, hi, rfl⟩ := byte_of hp
    exact hrdE i hi
  have hnwB' : NoWrap (reg m1 .rsi) 40 := hrsi ▸ hnwB
  have hmB' : Mapped m1.dmem (reg m1 .rsi) 40 := by
    rw [hrsi]; exact fun i hi ↦ hk _ (H.block.mapped i hi)
  have hself : (reg m1 .rsi).toNat = (sp + BitVec.ofNat 64 (40 * c.sid)).toNat := by rw [hrsi]
  have outFr : Apart (reg m1 .rdi) 24 (stackBelow m1 Pop.popFrame) (Pop.popFrame + 8) := by
    unfold Apart; rw [hout, hstk, hPF]; right; omega
  have selfFr : Apart (reg m1 .rsi) 40 (stackBelow m1 Pop.popFrame) (Pop.popFrame + 8) := by
    unfold Apart; rw [hself, hstk, hPF]; omega
  have outSelf : Apart (reg m1 .rdi) 24 (reg m1 .rsi) 40 := by
    unfold Apart; rw [hout, hself]; omega
  have entFr : Apart (Pop.entryOf m1) 24 (stackBelow m1 Pop.popFrame) (Pop.popFrame + 8) :=
    apart_of_bytes (x := (Pop.entryOf m1, 24)) (b := (stackBelow m1 Pop.popFrame, Pop.popFrame + 8)) hnwE' hnwStk (Nat.succ_pos _) (Nat.succ_pos _)
      fun p hp hq ↦ by
        have hW := (hrdOk _ (hrdE' p hp)).2.2
        exact hW (.inl (stkW p hq))
  have outEnt : Apart (reg m1 .rdi) 24 (Pop.entryOf m1) 24 :=
    apart_of_bytes (x := (reg m1 .rdi, 24)) (b := (Pop.entryOf m1, 24)) hnwO' hnwE' (Nat.succ_pos _) (Nat.succ_pos _)
      fun p hp hq ↦ (hrdOk _ (hrdE' p hq)).2.2 (.inr (inO' p hp))
  have selfEnt : Apart (reg m1 .rsi) 40 (Pop.entryOf m1) 24 :=
    apart_of_bytes (x := (reg m1 .rsi, 40)) (b := (Pop.entryOf m1, 24)) hnwB' hnwE' (Nat.succ_pos _) (Nat.succ_pos _)
      fun p hp hq ↦ by
        rw [hrsi] at hp
        obtain ⟨i, hi, rfl⟩ := byte_of hp
        exact H.block.rd i hi (hrdE' _ hq)
  refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono hP.rt.1 (by rw [hPF]; omega),
    fun i hi ↦ hk _ (frame_byte H.toHFrame (inO' _ (inRange_off0 hi))).1, hnwO',
    hmB', hnwB',
    fun i hi ↦ hk _ (hrdOk _ (hrdE' _ (inRange_off0 hi))).2.1, hnwE', outFr, selfFr, outSelf,
    entFr, outEnt, selfEnt, ?_, ?_, ?_⟩
  · rw [hent]
    intro h0
    have hp := hSA.present
    rw [hents, h0] at hp
    simp at hp
  · rw [hnext, hrsi, w24.2, ← hSA.size ents hents]; exact hn
  · rw [hentry, hlenW.2, hlen]

/-- **The call's setup**, from `chk` to the call of `Stream::pop`: RSP `R - 8`, memory as at the
entry but the frame, the callee's `SegCallPre`, its arguments (`out` at `2312(%rsp)`, the stream,
`len`). -/
theorem call_setup (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH chk (PC c r sp base len) g st)
    (hm : Match (chk.envAt k g st.data) wChk.S1 st1.data) :
    rspOf st1.data = c.R - 8#64 ∧ Kept c.m0.dmem st1.data.dmem ∧
      SameOutside c.m0.dmem st1.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) ∧
      SegCallPre c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb st1.data ∧
      reg st1.data .rdi = c.R + 2312#64 ∧ reg st1.data .rsi = blk sp c.sid ∧
      (reg st1.data .rdx).toNat % 2 ^ 32 = len ∧ st1.data.df = false := by
  obtain ⟨⟨hg, hsame, hdf⟩, -⟩ := hA.p
  obtain ⟨-, hlim, -, hrsp, hrdi, hrsi, hrdx⟩ := ok_pop
  obtain ⟨b0, -, -, -⟩ := base_gh (k := k) (B := chk) rfl hg (d := st.data)
  obtain ⟨-, -, hl⟩ := nums H hh
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (chk.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0]; exact BitVec.add_zero _
  have hk : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hw : SameOutside c.m0.dmem st1.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    fun p hp ↦ (hm.sameOutside_within hA.wf hlim p fun hq ↦
      hp (lim_frame H rfl hg (by decide) p hq)).trans (hsame p)
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  refine ⟨hr1, hk, hw, SegOn.call H.on H.frame H.rsp H.align hr1 hdf1 hk hw, ?_, ?_, ?_, hdf1⟩
  · show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (chk.envAt k g st.data).base 0 + BitVec.ofInt 64 2320 = _
    rw [b0, show BitVec.ofInt 64 2320 = BitVec.ofNat 64 2320 from rfl,
      FrameAddress.sub8_add _ _ (by decide)]
  · show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    exact streamSym_eval hg.sp hg.sid
  · have hr : reg st1.data .rdx = (Sym.un (.bytes 0 4) .W64 (.var 36)).eval (chk.envAt k g st.data) :=
      hm.regs .rdx _ hrdx
    rw [hr]
    simp only [Sym.eval, UnOp.apply]
    unfold Sym.bytesOf
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    show (g 36).toNat % 2 ^ (8 * 4) % 2 ^ 64 % 2 ^ 32 = len
    rw [hg.len, FrameAddress.toNat_ofNat_lt (by omega)]
    omega

/-- The ghosts after the pop beside its results are the cut's. -/
theorem gC_pop {E : Env} {d : MachineData} {j : Nat} (h44 : j ≠ 44) (h45 : j ≠ 45)
    (h46 : j ≠ 46) : gC [] [] resPop E d j = E.vars j := by
  have e44 : (44 == j) = false := beq_false_of_ne fun h ↦ h44 h.symm
  have e45 : (45 == j) = false := beq_false_of_ne fun h ↦ h45 h.symm
  have e46 : (46 == j) = false := beq_false_of_ne fun h ↦ h46 h.symm
  simp only [gC, List.find?_nil, resPop, List.find?_cons, e44, e45, e46]
  rfl

theorem Gh.pop {g : Nat → BitVec 64} (hg : Gh c r sp base len g) {B : Cut2}
    {d d' : MachineData} : Gh c r sp base len (gC [] [] resPop (B.envAt k g d) d') := by
  have hne : ∀ j ∈ ghK, j ≠ 44 ∧ j ≠ 45 ∧ j ≠ 46 := by decide
  exact hg.of_eq fun j hj ↦ gC_pop (hne j hj).1 (hne j hj).2.1 (hne j hj).2.2

omit [Host] in
/-- `WordE` where memory reads the same. -/
theorem wordE_of_agree {d d' : DataMem} {a : BitVec 64} {v : E} (h : WordE d a v)
    (he : ∀ q < 24, d'.get? (a + BitVec.ofNat 64 q) = d.get? (a + BitVec.ofNat 64 q)) :
    WordE d' a v := by
  have e : ∀ o i : Nat, a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) :=
    fun o i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨h0, h8, h16⟩ := h
  refine ⟨h0.of_agree fun i hi ↦ he i (by omega), h8.of_agree fun i hi ↦ ?_,
    h16.of_agree fun i hi ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]; exact he _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]; exact he _ (by omega)

omit [Host] in
/-- `StreamAt` where its 40 bytes read the same. -/
theorem streamAt_of_agree {d d' : DataMem} {a : BitVec 64} {e : BitVec 64 × Nat} {s : Stream}
    (h : StreamAt d a e s)
    (he : ∀ q < 40, d'.get? (a + BitVec.ofNat 64 q) = d.get? (a + BitVec.ofNat 64 q)) :
    StreamAt d' a e s := by
  have ag : ∀ {o n v : Nat}, o + n ≤ 40 → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he _ (by omega)
  exact ⟨ag (o := 16) (by decide) h.entries, ag (o := 24) (by decide) h.len, h.present, h.size,
    ag (o := 32) (by decide) h.next⟩

/-- **The pop's call, succeeding**: the model's pop of `vs` leaving `st'`; `Stream::pop`
(`Pop.pop_spec`'s contract) returns at `popRet` with `POk`. -/
theorem pop_ok (hpop : NativeRustcX64.Spec (Kraken.label! ProverX64V3Clmul.Execute.StreamPop.entryLabel)
      Pop.PopPre Pop.PopPost) (hps : Pop.popFrame + 8 ≤ c.S) (H : WitnessPre c rd r sp es)
    (hh : HintAt c.m0.dmem c.q base len) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH chk (PC c r sp base len) g st)
    {vs : List E} {st' : Array Stream} (hmod : popStream r.streams c.sid len = .ok (vs, st'))
    (hm : Match (chk.envAt k g st.data) wChk.S1 st1.data)
    (hpc : Stop.Ok (chk.envAt k g st.data) k st1 (.call popLabel 915)) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k c.m0 8 (Out c) NoH popRet (POk c rd r sp es base len)
        (gC [] [] resPop (chk.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  obtain ⟨⟨hg, -, -⟩, hrun⟩ := hA.p
  obtain ⟨hr1, hk, hw, hP, hrdi, hrsi, hrdx, hdf1⟩ := call_setup H hh hA hm
  obtain ⟨hsid, ents, hents, hn, hvs, hlen, rfl⟩ := popStream_ok hmod
  have hPre := popPre_of hps H hP hr1 hk hw hrdi hrsi hsid hents hn (by rw [hvs, hlen, hrdx])
  obtain ⟨hrd1, -, -, hnext, hentry⟩ := pop_words H hw hrsi hsid
  obtain ⟨hd, hhdr, -, hrdE, hnwP, hvals⟩ := H.entries c.sid hsid ents hents _ hn
  rw [hvs] at hhdr hvals hnwP
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hPF : Pop.popFrame = 296 := rfl
  have hnwB : NoWrap (blk sp c.sid) 40 := H.block.noWrap
  have hreg := regions_gh (k := k) (B := chk) rfl hg (d := st.data)
  -- The result's 24 bytes: in the frame.
  have hFo := frame_sub H.toHFrame (j := 2320) (n := 24) (by decide) (by decide) (by decide)
  rw [show 2320 - 8 = 2312 from rfl] at hFo
  obtain ⟨hnwO, hO, inO⟩ := hFo
  -- The callee's stack: the handler's callees' window.
  have hstk : (stackBelow st1.data Pop.popFrame).toNat = c.R.toNat - 304 := by
    unfold stackBelow
    rw [hr1, KeccakGkr.toNat_sub_of_le (by rw [hR8, hPF]; omega), hR8, hPF]; omega
  have hnwS : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    unfold NoWrap; rw [H.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega
  have stkW : ∀ p, InRange (stackBelow st1.data Pop.popFrame) Pop.popFrame p →
      scratchRet c.m0 (c.S + 8) p := fun p hp ↦ by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hstk, hPF]; omega), hstk,
      hPF] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS, H.rsp, KeccakGkr.toNat_sub_of_le (by omega)]
    rw [hPF] at hps
    omega
  have stkB : ∀ p, InRange (stackBelow st1.data Pop.popFrame) Pop.popFrame p → c.below p :=
    fun p hp ↦ by
      have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
        rw [KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
      unfold HCtx.below
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hstk, hPF]; omega), hstk,
        hPF] at hp
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2]
      rw [hPF] at hps
      omega
  refine Eventually.bind (hA.callS (Stp := AtStop) (B := popRet) (σ := []) (res := [])
    (resM := resPop) (p := 4) (cp := []) (H' := NoH) (P' := POk c rd r sp es base len)
    (Rc := RcIns (chk.envAt k g st.data) c) hm hpc
    (fun m hPm ↦ (hpop m hPm).mono fun _ h ↦ .inl h) hPre rfl ok_pop.1 ?_)
    fun st2 h2 ↦ .done _ h2
  intro st2 hQ
  obtain ⟨hQok, hQptr, hQlen, hQnext, hQsame, hQsv, hQdf⟩ := hQ
  rw [hrdi] at hQok hQptr hQlen hQsame
  rw [hrsi] at hQnext hQsame
  rw [hentry] at hQptr hQlen
  rw [hnext] at hQnext
  -- What the call changes: its stack, the result, the cursor.
  have hX : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InRange (stackBelow st1.data Pop.popFrame) Pop.popFrame a ∨
        InRange (c.R + 2312#64) 24 a ∨ nextBytes sp c.sid a := fun a hne ↦ by
    by_contra hn
    exact hne (hQsame a hn)
  -- The step from the entry.
  have hk2 : Kept c.m0.dmem st2.data.dmem := hk.trans hQsv.2
  have hw2 : SameOutside c.m0.dmem st2.data.dmem (fun p ↦
      InRange (frameReg c.R).1 (frameReg c.R).2 p ∨ scratchRet c.m0 (c.S + 8) p ∨
        nextBytes sp c.sid p) := fun p hp ↦ by
    have h1 : st2.data.dmem.get? p = st1.data.dmem.get? p := by
      by_contra hne
      rcases hX p hne with h | h | h
      · exact hp (.inr (.inl (stkW p h)))
      · exact hp (.inl (inO p h))
      · exact hp (.inr (.inr h))
    exact h1.trans (hw p fun h ↦ hp (.inl h))
  have hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ nextBytes sp c.sid p) c.σ c.h c.s c.tb c.m0 st2.data :=
    SegStep.of_writes H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1 H.on.held.live hk2 hw2
      (fun p hp ↦ by
        rcases hp with h | h | h
        · exact .inr (.inl (.inr h))
        · exact .inr (.inl (.inl h))
        · exact .inr (.inr h))
      (fun p hp ↦ by
        rcases hp with h | h | h
        · exact (frame_byte H.toHFrame h).2.1
        · exact H.on.rt.2.2.2.1 p h
        · exact H.block.notOwned p ⟨_, List.mem_singleton_self _, next_blk H h⟩)
      (fun l hl i hi hp ↦ by
        rcases hp with h | h | h
        · exact H.frame.got l hl i hi h
        · exact H.on.rt.2.2.2.2.2 l hl i hi h
        · exact H.block.got l hl i hi (next_blk H h))
      (H.on.held.agree hk2 fun p hp ↦ hw2 p fun hx ↦ by
        rcases hx with h | h | h
        · exact foot_not_frame H.on.held H.frame hp h
        · exact (SegOn.foot H.on hp).2.1 h
        · exact H.block.not_foot H.toHFrame hp (next_blk H h))
      rfl
  -- The shared reads are kept.
  have hkeepRd : ∀ p, rd p → st2.data.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦ by
    obtain ⟨ho, hmp, hseg, htb, hW⟩ := H.rdOk p hp
    refine hs.keeps_entry hmp ho hseg htb fun h ↦ h.elim hW fun hn ↦ ?_
    obtain ⟨i, hi, rfl⟩ := byte_of (next_blk H hn)
    exact H.block.rd i hi hp
  -- The stream's bytes below its cursor are kept.
  have hkeepB : ∀ q < 32, st2.data.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) =
      c.m0.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) := fun q hq ↦ by
    obtain ⟨hmp, ho, hseg, htb, hW⟩ := H.block.keep H.toHFrame q (by omega)
    refine hs.keeps_entry hmp ho hseg htb fun h ↦ h.elim hW fun hn ↦ ?_
    have e : (blk sp c.sid + 32#64).toNat = (blk sp c.sid).toNat + 32 :=
      toNat_add_of_lt (by unfold NoWrap at hnwB; omega)
    have e' : (blk sp c.sid + BitVec.ofNat 64 q).toNat = (blk sp c.sid).toNat + q :=
      toNat_add_of_lt (by unfold NoWrap at hnwB; omega)
    unfold nextBytes at hn
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwB; rw [e]; omega), e,
      e'] at hn
    omega
  -- Another stream's bytes are kept.
  have hkeepO : ∀ i < r.streams.size, i ≠ c.sid → ∀ q < 40,
      st2.data.dmem.get? (sp + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 q) =
        c.m0.dmem.get? (sp + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 q) := fun i hi hne q hq ↦ by
    have B := H.others i hi hne
    obtain ⟨hmp, ho, hseg, htb, hW⟩ := B.keep H.toHFrame q hq
    refine hs.keeps_entry hmp ho hseg htb fun h ↦ h.elim hW fun hn ↦ ?_
    have hspw := H.spNoWrap
    unfold NoWrap at hspw
    have eA : ∀ j, j < 40 * r.streams.size → (sp + BitVec.ofNat 64 j).toNat = sp.toNat + j :=
      fun j hj ↦ toNat_add_of_lt (by omega)
    have e1 : (sp + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 q).toNat = sp.toNat + 40 * i + q := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]; omega
    have e2 : (sp + BitVec.ofNat 64 (40 * c.sid) + 32#64).toNat = sp.toNat + 40 * c.sid + 32 := by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, eA _ (by omega)]; omega
    unfold nextBytes at hn
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e1, e2] at hn
    rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega
  -- The cursor: one more.
  have hnextLt : r.streams[c.sid].next + 1 < 2 ^ 64 := by
    have h1 := FrameAddress.wordAt_lt (H.streams.stream c.sid hsid).len
    have h2 := (H.streams.stream c.sid hsid).size ents hents
    simp at h1; omega
  rw [Nat.mod_eq_of_lt hnextLt] at hQnext
  -- The entry's header words at the call.
  have hagE : ∀ o, o < 24 → st1.data.dmem.get? ((es c.sid).1 + BitVec.ofNat 64 (24 *
      r.streams[c.sid].next) + BitVec.ofNat 64 o) = c.m0.dmem.get? ((es c.sid).1 + BitVec.ofNat 64 (24 *
      r.streams[c.sid].next) + BitVec.ofNat 64 o) := fun o ho ↦ hrd1 _ (hrdE o ho)
  have hptrE : wordOf st1.data.dmem ((es c.sid).1 + BitVec.ofNat 64 (24 * r.streams[c.sid].next) +
      8#64) 8 = hd.ptr.toNat :=
    (hhdr.2.1.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]; exact hagE _ (by omega)).2
  have hlenE : wordOf st1.data.dmem ((es c.sid).1 + BitVec.ofNat 64 (24 * r.streams[c.sid].next) +
      16#64) 8 = vs.length :=
    (hhdr.2.2.1.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add]; exact hagE _ (by omega)).2
  rw [hptrE] at hQptr
  rw [hlenE] at hQlen
  have e2320 : c.R + 2312#64 + 8#64 = c.R + 2320#64 := by rw [BitVec.add_assoc]; rfl
  have e2328 : c.R + 2312#64 + 16#64 = c.R + 2328#64 := by rw [BitVec.add_assoc]; rfl
  rw [e2320] at hQptr
  rw [e2328] at hQlen
  -- The call's effect at `popRet`.
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (chk.envAt k g st.data) climPop a ∨ Out c a ∨ Unm c.m0 a := fun a hne ↦ by
    rcases hX a hne with h | h | h
    · exact .inr (.inl (.inr (.inl (stkB a h))))
    · rw [ProverX64V3Clmul.Runtime.inRange_iff hnwO, hO] at h
      refine .inl ⟨(0, 2320, 2392), by simp [climPop], c.R - 8#64, frameBytes + 8,
        by rw [hreg]; rfl, ?_, ?_⟩ <;> dsimp only <;> rw [hR8] <;> omega
    · have e : (blk sp c.sid + 32#64).toNat = (blk sp c.sid).toNat + 32 :=
        toNat_add_of_lt (by unfold NoWrap at hnwB; omega)
      unfold nextBytes at h
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwB; rw [e]; omega),
        e] at h
      refine .inl ⟨(3, 32, 40), by simp [climPop], blk sp c.sid, 40, by rw [hreg]; rfl, ?_, ?_⟩ <;>
        dsimp only <;> omega
  -- The streams after the pop.
  have hst2 : ∀ i (hi : i < (r.streams.set! c.sid
      { r.streams[c.sid] with next := r.streams[c.sid].next + 1 }).size),
      StreamAt st2.data.dmem (sp + BitVec.ofNat 64 (40 * i)) (es i) (r.streams.set! c.sid
        { r.streams[c.sid] with next := r.streams[c.sid].next + 1 })[i] := by
    intro i hi
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hi
    by_cases hie : i = c.sid
    · subst hie
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
      have hSA := H.streams.stream _ hsid
      have ag : ∀ {o n v : Nat}, o + n ≤ 32 →
          WordAt c.m0.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v →
          WordAt st2.data.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v := fun hon hw ↦
        hw.of_agree fun j hj ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkeepB _ (by omega)
      exact ⟨ag (o := 16) (by decide) hSA.entries, ag (o := 24) (by decide) hSA.len, hSA.present,
        hSA.size, hQnext⟩
    · simp only [Array.set!_eq_setIfInBounds,
        Array.getElem_setIfInBounds_ne hi (Ne.symm hie)]
      exact streamAt_of_agree (H.streams.stream i hi) (hkeepO i hi hie)
  exact ⟨⟨rc_frame hA rfl (rs_mapped H rfl hg) chg, fun a h ↦ h.out,
      fun _ _ _ hb _ hi ↦ RcIns.apart hb hi, hQsv.2, hQsv.1⟩, (fun _ h ↦ by cases h),
    fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a ha ↦ .inl (covered_all (gC_gok [] [] resPop _ _) ok_pop.2.2.1 (ha.elim id False.elim)),
    hg.pop, hQdf.trans hdf1, hrun, vs, _, hmod, hd.ptr, hQok, hQptr, hQlen, hnwP,
    fun j hj ↦ ⟨wordE_of_agree (hvals j hj).1 fun q hq ↦ hkeepRd _ ((hvals j hj).2 q hq),
      (hvals j hj).2⟩, hst2, c.σ, c.h, c.tb, hs⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
