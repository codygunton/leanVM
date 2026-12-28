module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Err
public import ProverX64V3Clmul.Execute.Pop
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s witness hints (x86-64): `Stream::pop`, its success

Over a `PopCode` (`WitnessStack`'s at 904, `WitnessHeap`'s at 626), from its `chk` with `PC`
(the pop's ghosts `GhP`, the machine stepped from the entry to `s0`, the handler's writes):

- `popStream_ok`: the model's pop of the stream: its entry, of `len` values, the cursor one more;
- `SegStep.foot_src`, `StreamBlockOk.not_foot_step`: a step's footprint was the entry's, the
  runtime's or not data memory, so a stream's 40 bytes are none of it;
- `step_same`: the step from the entry to a machine with its memory;
- `chk_at`: `WitnessStack`'s entry to its `chk` (904) with `PC`, the machine as at the entry;
- `popPre_of`: `Pop.PopPre` at the call, from `WitnessPre` (the stream's 40 bytes `StreamBlockOk`,
  its entry a `Vec` on the shared reads);
- `pop_ok`: the pop succeeding in the model, the call (`Pop.pop_spec`'s contract) returns at
  `popRet` with `POk`: the result `Ok` of the entry's values, the streams `st` in memory, the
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
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **At a pop's `chk`**: the pop's ghosts, the run `b + len` within `MAX_CELLS`; the machine
stepped from the entry to `s0`, writing what the handler writes. -/
def PC [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (b len : Nat) (s0 : SegMem GPow)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhP c r sp b len g ∧ d.df = false ∧ b + len ≤ maxCells ∧
    ∃ σ0 h0 tb0, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ0 h0
      s0 tb0 c.m0 d

/-- **After the pop, succeeding**: the ghosts, the direction flag, the run within `MAX_CELLS`; the
model's pop of `vs` leaving the streams `st`; the result `Ok` (its first 4 bytes `-1`) at
`ro(%rsp)` of the values at `ptr`, `vs.length` of them, each a word of the shared reads `rd`; the
streams `st` in memory; the machine stepped from the entry to `s0` writing also the stream's
cursor. -/
def POk [Kraken.Labels] (c : HCtx) (rd : BitVec 64 → Prop) (r : Run) (sp : BitVec 64)
    (es : Nat → BitVec 64 × Nat) (b len ro : Nat) (s0 : SegMem GPow) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  GhP c r sp b len g ∧ d.df = false ∧ b + len ≤ maxCells ∧
    ∃ vs st, popStream r.streams c.sid len = .ok (vs, st) ∧ ∃ ptr : BitVec 64,
      WordAt d.dmem (c.R + BitVec.ofNat 64 ro) 4 (2 ^ 32 - 1) ∧
      WordAt d.dmem (c.R + BitVec.ofNat 64 (ro + 8)) 8 ptr.toNat ∧
      WordAt d.dmem (c.R + BitVec.ofNat 64 (ro + 16)) 8 vs.length ∧ NoWrap ptr (24 * vs.length) ∧
      (∀ j (hj : j < vs.length), WordE d.dmem (ptr + BitVec.ofNat 64 (24 * j)) vs[j] ∧
        ∀ q < 24, rd (ptr + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 q)) ∧
      (∀ i (hi : i < st.size), StreamAt d.dmem (sp + BitVec.ofNat 64 (40 * i)) (es i) st[i]) ∧
      ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
        (fun p ↦ c.W p ∨ nextBytes sp c.sid p) σ' h' s0 tb' c.m0 d

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len b : Nat} {s0 : SegMem GPow}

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
theorem next_blk (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) {p : BitVec 64}
    (hp : nextBytes sp c.sid p) :
    InRange (blk sp c.sid) 40 p :=
  inRange_of_off (o := 32) (k := 8) (H.block hsid).noWrap (by decide) hp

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

omit [Host] in
/-- **A step's footprint was the start's**, the runtime's or not data memory: its tables' new
blocks and `TABLE`'s were handed out, its empty groups old ones. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegStep.foot_src [Kraken.Labels] {rt : Runtime}
    {S : Nat} {σ σ' : RtState} {sa : BitVec 64} {h h' : SegHdrs} {s s' : SegMem GPow}
    {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m') {p : BitVec 64}
    (hp : Foot sa h' s' pg pgt ga n gh tb' p) :
    Foot sa h s pg pgt ga n gh tb p ∨ σ.own p ∨ (m.dmem.get? p).isNone := by
  have hhd : ∀ {b : Region}, Handed S σ σ' (InRegions h.blocks) m m' b.1 b.2 →
      InRange b.1 b.2 p → Foot sa h s pg pgt ga n gh tb p ∨ σ.own p ∨ (m.dmem.get? p).isNone :=
    fun hd hin ↦ by
      rcases (handed_byte hd hin).1 with h1 | h1 | ⟨x, hx, hpx⟩
      · exact .inr (.inl h1)
      · exact .inr (.inr h1)
      · exact .inl (.inl ⟨x, mem_segRegions hx, hpx⟩)
  rcases hp with ⟨x, hx, hin⟩ | (ht | ⟨y, hy, x, hx, hin⟩) | ⟨e, he, hin⟩
  · have hx' : x ∈ h'.blocks ∨ x ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
      simp only [segRegions, List.mem_cons, List.mem_append, hs.g] at hx ⊢
      tauto
    rcases hx' with hx' | hx'
    · rcases hs.handed x hx' with hb | hd
      · exact .inl (.inl ⟨x, mem_segRegions hb, hin⟩)
      · exact hhd hd hin
    · exact .inl (.inl ⟨x, hx', hin⟩)
  · exact .inl (.inr (.inl (.inl ht)))
  · by_cases hts : tb.isSome
    · have e : tb' = tb := hs.table hts
      exact .inl (.inr (.inl (.inr ⟨y, e ▸ hy, x, hx, hin⟩)))
    · have hnew : x ∈ tableNew tb tb' := by
        rw [Option.not_isSome_iff_eq_none.1 hts, hy]; exact hx
      exact hhd (hs.tableHanded x hnew) hin
  · exact .inl (.inr (.inr ⟨e, hs.empty e he, hin⟩))

/-- **A stream's 40 bytes are none of a step's footprint**, the step from the handler's
entry. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.StreamBlockOk.not_foot_step (H : HFrame c)
    {a : BitVec 64} (B : StreamBlockOk c rd a) {W : BitVec 64 → Prop} {σ' : RtState}
    {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb'
      c.m0 m) {p : BitVec 64} (hp : Foot c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb' p)
    (hq : InRange a 40 p) : False := by
  rcases hs.foot_src hp with h | h | h
  · exact B.not_foot H h hq
  · exact B.notOwned p ⟨_, List.mem_singleton_self _, hq⟩ h
  · obtain ⟨i, hi, rfl⟩ := byte_of hq
    exact KeccakGkr.not_isNone_of_isSome (B.mapped i hi) h

/-! ## The step from the entry -/

/-- **The entry's machine stepped to `d`**, its memory the entry's. -/
theorem step_same (H : HFrame c) {W : BitVec 64 → Prop} {d : MachineData}
    (he : ∀ p, d.dmem.get? p = c.m0.dmem.get? p) :
    SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W c.σ c.h c.s c.tb
      c.m0 d :=
  SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1
    H.on.held.live (fun p hp ↦ by rw [he]; exact hp) (fun p _ ↦ he p) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h)
    (H.on.held.agree (fun p hp ↦ by rw [he]; exact hp) fun p _ ↦ he p) rfl (fun _ h ↦ h.elim)

/-- A frame byte is none of the runtime's after a step from the handler's entry. -/
theorem frame_not_own0 (H : HFrame c) {W : BitVec 64 → Prop} {σ0 : RtState} {h0 : SegHdrs}
    {s1 : SegMem GPow} {tb0 : Option GPowHdr} {d : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ0 h0 s1 tb0
      c.m0 d) {p : BitVec 64} (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) :
    ¬ σ0.own p := fun ho ↦ by
  obtain ⟨hmp, hno, hnb⟩ := frame_byte H hp
  rcases hs.own ho with h | h | h
  · exact hno h
  · exact KeccakGkr.not_isNone_of_isSome hmp h
  · exact hnb h

/-! ## `b + len ≤ MAX_CELLS` -/

/-- **From `WitnessStack`'s entry to `chk`**, `b + len ≤ MAX_CELLS`: the run's base `b = fp +
base` as ghost 47, the machine as at the entry. -/
theorem chk_at (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len)
    {st' : MachineState} (hm : Match (entry.envAt k (gE c r sp base len) c.m0) wEntry.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 904))
    (hc : (SBool.cmp .ult .W64 runSym (.lit 268435457)).eval
      (entry.envAt k (gE c r sp base len) c.m0) = true) :
    At2 k c.m0 8 (Out c) NoH chk (PC c r sp (c.fp + base) len c.s)
      (gOf [(47, bSym)] (entry.envAt k (gE c r sp base len) c.m0)) st' := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (base := base) (len := len) H.toHandlerPre
  obtain ⟨hfp, hb, hl⟩ := nums H hh
  rw [runLt_eval hg.fp hg.bs hg.len hfp hb hl] at hc
  have hsame : ∀ q, st'.data.dmem.get? q = c.m0.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim ok_entryChk.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
  have h47 : gOf [(47, bSym)] (entry.envAt k (gE c r sp base len) c.m0) 47 =
      BitVec.ofNat 64 (c.fp + base) := by
    show bSym.eval (entry.envAt k (gE c r sp base len) c.m0) = _
    exact bSym_eval hg.fp hg.bs hfp hb
  have hg' : GhP c r sp (c.fp + base) len
      (gOf [(47, bSym)] (entry.envAt k (gE c r sp base len) c.m0)) :=
    (hg.over (σ := [(47, bSym)]) (by decide)).toP h47
  refine hA.next (B := chk) (σ := [(47, bSym)]) (p := 3) (lim := []) hm hpc ok_entryChk.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun a ha ↦ .inl (covered_all (σ := [(47, bSym)]) (ex := []) (fun _ _ ↦ rfl) ok_entryChk.2
      (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
    ⟨hg', hm.df.trans H.on.df, of_decide_eq_true hc,
      c.σ, c.h, c.tb, step_same H.toHFrame hsame⟩

/-! ## The call -/

/-- **What the call reads at `m1`**: the stream's words and the entry's (the shared reads `rd`),
as at the entry. -/
theorem pop_words (H : WitnessPre c rd r sp es) {m1 : MachineData}
    (hag : ∀ p, rd p ∨ InRange (blk sp c.sid) 40 p → m1.dmem.get? p = c.m0.dmem.get? p)
    (hrsi : reg m1 .rsi = blk sp c.sid) (hsid : c.sid < r.streams.size) :
    (∀ p, rd p → m1.dmem.get? p = c.m0.dmem.get? p) ∧
      (∀ {o n v : Nat}, o + n ≤ 40 → WordAt c.m0.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v →
        WordAt m1.dmem (blk sp c.sid + BitVec.ofNat 64 o) n v) ∧
      Pop.entriesOf m1 = (es c.sid).1 ∧ Pop.nextOf m1 = r.streams[c.sid].next ∧
      Pop.entryOf m1 = (es c.sid).1 + BitVec.ofNat 64 (24 * r.streams[c.sid].next) := by
  have hSA := H.streams.stream c.sid hsid
  have hagB : ∀ i < 40, m1.dmem.get? (blk sp c.sid + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (blk sp c.sid + BitVec.ofNat 64 i) := fun i hi ↦
    hag _ (.inr (inRange_off0 hi))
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
  exact ⟨fun p hp ↦ hag p (.inl hp), agB, hent, hnext,
    by unfold Pop.entryOf; rw [hent, hnext]⟩

/-- **`Stream::pop`'s precondition at the call**: the stream's and the shared reads' bytes as at
the entry, `out` at `ro(%rsp)`, the stream `sid` in RSI, its entry `ents[next]` of the length in
EDX. -/
theorem popPre_of (hps : Pop.popFrame + 8 ≤ c.S) (H : WitnessPre c rd r sp es) {ro : Nat}
    (hro : 296 ≤ ro ∧ ro + 112 ≤ 2808) {m1 : MachineData} {σ0 : RtState} {h0 : SegHdrs}
    {s1 : SegMem GPow} {tb0 : Option GPowHdr}
    (hP : SegCallPre c.rt c.S σ0 c.sa h0 s1 c.pg c.pgt c.ga c.n c.gh tb0 m1)
    (hr1 : rspOf m1 = c.R - 8#64) (hk : Kept c.m0.dmem m1.dmem)
    (hag : ∀ p, rd p ∨ InRange (blk sp c.sid) 40 p → m1.dmem.get? p = c.m0.dmem.get? p)
    (hrdi : reg m1 .rdi = c.R + BitVec.ofNat 64 ro) (hrsi : reg m1 .rsi = blk sp c.sid)
    (hsid : c.sid < r.streams.size) {ents : Array (List E)}
    (hents : r.streams[c.sid].entries = some ents) (hn : r.streams[c.sid].next < ents.size)
    (hlen : ents[r.streams[c.sid].next].length = (reg m1 .rdx).toNat % 2 ^ 32) :
    Pop.PopPre m1 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hPF : Pop.popFrame = 296 := rfl
  rw [hPF] at hps
  have hB := H.block hsid
  have hnwB : NoWrap (blk sp c.sid) 40 := hB.noWrap
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  have hSA := H.streams.stream c.sid hsid
  obtain ⟨hd, hhdr, hnwE, hrdE, -, -⟩ := H.entries c.sid hsid ents hents _ hn
  set a := (es c.sid).1 + BitVec.ofNat 64 (24 * r.streams[c.sid].next) with ha
  obtain ⟨hrd1, agB, hent, hnext, hentry⟩ := pop_words H hag hrsi hsid
  have hrdOk : ∀ p, rd p → m1.dmem.get? p = c.m0.dmem.get? p ∧ (c.m0.dmem.get? p).isSome ∧
      ¬ c.W p := fun p hp ↦ ⟨hrd1 p hp, (H.rdOk p hp).2.1, (H.rdOk p hp).2.2.2.2⟩
  have agE : ∀ {o n v : Nat}, o + n ≤ 24 → WordAt c.m0.dmem (a + BitVec.ofNat 64 o) n v →
      WordAt m1.dmem (a + BitVec.ofNat 64 o) n v := fun hon h ↦ h.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hrdOk _ (hrdE _ (by omega))).1
  have w24 := agB (o := 24) (by decide) hSA.len
  have hlenW := agE (o := 16) (by decide) hhdr.2.2.1
  -- The numbers: `out` at `R + ro`, the callee's frame `R - 304`.
  have hFo := frame_sub H.toHFrame (j := ro + 8) (n := 24) (by omega)
    (by show ro + 8 + 24 ≤ 2808; omega) (by decide)
  rw [show ro + 8 - 8 = ro by omega] at hFo
  obtain ⟨hnwO, hO, inO⟩ := hFo
  have hout : (reg m1 .rdi).toNat = c.R.toNat - 8 + (ro + 8) := by rw [hrdi]; exact hO
  have hstk : (stackBelow m1 Pop.popFrame).toNat = c.R.toNat - 304 := by
    unfold stackBelow
    rw [hr1, KeccakGkr.toNat_sub_of_le (by rw [hR8, hPF]; omega), hR8, hPF]; omega
  have hnwStk : NoWrap (stackBelow m1 Pop.popFrame) (Pop.popFrame + 8) := by
    unfold NoWrap; rw [hstk, hPF]; omega
  have hFr : (frameReg c.R).1.toNat = c.R.toNat - 8 := hR8
  have hap := hB.stack
  have hapF := hB.frame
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
    rw [hrsi]; exact fun i hi ↦ hk _ (hB.mapped i hi)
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
        exact hB.rd i hi (hrdE' _ hq)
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

/-- **The call's setup**, from a pop's `chk` (the machine stepped from the entry) to the call of
`Stream::pop` (`ChkPop`): RSP `R` at `chk`, `R - 8` at the call; the walk writes the frame only;
the callee's `SegCallPre`, its arguments (`out` at `ro(%rsp)`, the stream, `len`); the shared
reads and the stream's bytes as at the entry. -/
theorem call_setup (H : WitnessPre c rd r sp es) (Q : PopCode) (hl : len < 2 ^ 32)
    (hsid : c.sid < r.streams.size)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH Q.chk (PC c r sp b len s0) g st) {σ0 : RtState}
    {h0 : SegHdrs} {tb0 : Option GPowHdr}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ0 h0 s0 tb0
      c.m0 st.data)
    {S : SState} (hm : Match (Q.chk.envAt k g st.data) S st1.data) (hL : ChkPop Q.toPopAt S) :
    rspOf st.data = c.R ∧ rspOf st1.data = c.R - 8#64 ∧ Kept st.data.dmem st1.data.dmem ∧
      SameOutside st.data.dmem st1.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) ∧
      Kept c.m0.dmem st1.data.dmem ∧
      SegCallPre c.rt c.S σ0 c.sa h0 s0 c.pg c.pgt c.ga c.n c.gh tb0 st1.data ∧
      reg st1.data .rdi = c.R + BitVec.ofNat 64 Q.ro ∧ reg st1.data .rsi = blk sp c.sid ∧
      (reg st1.data .rdx).toNat % 2 ^ 32 = len ∧ st1.data.df = false ∧
      ∀ p, rd p ∨ InRange (blk sp c.sid) 40 p → st1.data.dmem.get? p = c.m0.dmem.get? p := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  obtain ⟨-, hlim, -, hrsp, hrdi, hrsi, hrdx⟩ := hL
  obtain ⟨b0, -, -⟩ := base_gh (k := k) (B := Q.chk) rfl hg.toGhR (d := st.data)
  have hr0 : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ (show Q.chk.S.reg .rsp = some (.ptr 0 8) from rfl)]
    show (Q.chk.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [b0]
    exact BitVec.sub_add_cancel _ _
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (Q.chk.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0]; exact BitVec.add_zero _
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hw : SameOutside st.data.dmem st1.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    fun p hp ↦ hm.sameOutside_within hA.wf hlim p fun hq ↦
      hp (lim_frame H rfl hg.toGhR (by decide) p hq)
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have O := H.on.of_step hs (hr0.trans H.rsp.symm) hdf fun _ h ↦ W_ro H.toHFrame h
  have F := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  refine ⟨hr0, hr1, hk, hw, hA.kept.trans hk, SegOn.call O F hr0 H.align hr1 hdf1 hk hw, ?_, ?_,
    ?_, hdf1, fun p hp ↦ ?_⟩
  · show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (Q.chk.envAt k g st.data).base 0 + BitVec.ofInt 64 ((Q.ro + 8 : Nat) : Int) = _
    rw [b0, BitVec.ofInt_natCast, FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel]
  · show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    exact streamSym_eval hg.sp hg.sid
  · have hr : reg st1.data .rdx =
        (Sym.un (.bytes 0 4) .W64 (.var 36)).eval (Q.chk.envAt k g st.data) :=
      hm.regs .rdx _ hrdx
    rw [hr]
    simp only [Sym.eval, UnOp.apply]
    unfold Sym.bytesOf
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    show (g 36).toNat % 2 ^ (8 * 4) % 2 ^ 64 % 2 ^ 32 = len
    rw [hg.len, FrameAddress.toNat_ofNat_lt (by omega)]
    omega
  · rcases hp with hp | hp
    · obtain ⟨ho, hmp, hseg, htb, hW⟩ := H.rdOk p hp
      rw [hw p fun h ↦ hW (.inr h)]
      exact hs.keeps_entry hmp ho hseg htb hW
    · obtain ⟨i, hi, rfl⟩ := byte_of hp
      obtain ⟨hmp, ho, hseg, htb, hW⟩ := (H.block hsid).keep H.toHFrame i hi
      rw [hw _ fun h ↦ hW (.inr h)]
      exact hs.keeps_entry hmp ho hseg htb hW

/-- The ghosts after the pop beside its results are the cut's. -/
theorem gC_pop {ro : Nat} {E : Env} {d : MachineData} {j : Nat} (h44 : j ≠ 44) (h45 : j ≠ 45)
    (h46 : j ≠ 46) : gC [] [] (resPopAt ro) E d j = E.vars j := by
  have e44 : (44 == j) = false := beq_false_of_ne fun h ↦ h44 h.symm
  have e45 : (45 == j) = false := beq_false_of_ne fun h ↦ h45 h.symm
  have e46 : (46 == j) = false := beq_false_of_ne fun h ↦ h46 h.symm
  simp only [gC, List.find?_nil, resPopAt, List.find?_cons, e44, e45, e46]
  rfl

theorem GhP.pop {ro : Nat} {g : Nat → BitVec 64} (hg : GhP c r sp b len g) {B : Cut2}
    {d d' : MachineData} : GhP c r sp b len (gC [] [] (resPopAt ro) (B.envAt k g d) d') := by
  have hne : ∀ j ∈ ghPK, j ≠ 44 ∧ j ≠ 45 ∧ j ≠ 46 := by decide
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

/-- **What a call changed that is outside a cut's regions**: the callees' outer memory or
unmapped at the entry, and in none of the regions of `E` (`FrameAddress.RcIns`'s). -/
@[expose] def RcOut [Kraken.Labels] (E : Env) (c : HCtx) (a : BitVec 64) : Prop :=
  (Out c a ∨ Unm c.m0 a) ∧
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, b + BitVec.ofNat 64 i ≠ a

/-- **A call's memory effect at the cut after it**, the call also writing `N` (the cut's new
regions): as `FrameAddress.rc_frame`, a byte the call changed is in its ranges `clim`, `RcOut`'s
or `N`'s. -/
theorem rc_frameN {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k c.m0 8 (Out c) Hh B P g st) (hborn : B.born = [])
    (hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome) {d1 d2 : MachineData}
    {clim : List (Nat × Nat × Nat)} {N : BitVec 64 → Prop}
    (chg : ∀ a, d2.dmem.get? a ≠ d1.dmem.get? a →
      InLim (B.envAt k g st.data) clim a ∨ Out c a ∨ Unm c.m0 a ∨ N a) :
    SameOutside d1.dmem d2.dmem
      (fun a ↦ InLim (B.envAt k g st.data) clim a ∨ RcOut (B.envAt k g st.data) c a ∨ N a) := by
  intro a ha
  by_contra hne
  have hOU : Out c a ∨ Unm c.m0 a := by
    rcases chg a hne with h | h | h | h
    · exact absurd (.inl h) ha
    · exact .inl h
    · exact .inr h
    · exact absurd (.inr (.inr h)) ha
  by_cases hr : ∃ (r : Nat) (b : BitVec 64) (n : Nat),
      (B.envAt k g st.data).regions[r]? = some (b, n) ∧ ∃ i < n, b + BitVec.ofNat 64 i = a
  · obtain ⟨r, b, n, hb, i, hi, rfl⟩ := hr
    have hnot := hA.outer r b n hb (fun h ↦ by rw [hborn] at h; cases h) i hi
    have hmap := hmap0 r b n hb i hi
    rcases hOU with h | h
    · exact hnot h
    · exact KeccakGkr.not_isNone_of_isSome hmap h
  · exact ha (.inr (.inl ⟨hOU, fun r b n hb i hi he ↦ hr ⟨r, b, n, hb, i, hi, he⟩⟩))

/-- **The popped stream's 40 bytes, a region new at the pop's return** (`Fresh2` of a cut over
`rsH`, from its region 3): data memory, not wrapping, apart from the frame, the segment and the
hint, none of the callees' outer memory. -/
theorem fresh_blk (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) {B : Cut2}
    (hrs : B.rs = rsH) (hborn : B.born = []) {g' : Nat → BitVec 64}
    (hg : GhR c sp g') {d : MachineData} (hk : Kept c.m0.dmem d.dmem) :
    Fresh2 c.m0 d (Out c) B g' 3 := by
  have hB := H.block hsid
  have hreg : B.regions g' = [(c.R - 8#64, 2808), (c.sa, 272), (c.q, 16), (blk sp c.sid, 40)] := by
    rw [Cut.regions, hrs]
    simp only [rsH, rsH3, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hg.fb,
      hg.sa, hg.q, hg.bk]
  intro j hj b n hb
  rw [hreg] at hb
  have hj4 : j < 4 := (List.getElem?_eq_some_iff.mp hb).1
  obtain rfl : j = 3 := by omega
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi ↦ hk _ (hB.mapped i hi), hB.noWrap, fun j2 b2 n2 hne hb2 _ ↦ ?_,
    fun _ ↦ out_blk H hsid, fun h ↦ by rw [hborn] at h; cases h⟩
  rw [hreg] at hb2
  have hj2 : j2 < 4 := (List.getElem?_eq_some_iff.mp hb2).1
  interval_cases j2 <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
  · exact hB.frame
  · exact hB.seg _ List.mem_cons_self
  · exact (FrameAddress.apart_shrink hB.hint.symm (n := hintBytes) (n' := 16) (by decide)).symm
  · exact absurd rfl hne

/-- **The pop's call, succeeding**: the model's pop of `vs` leaving `st'`; `Stream::pop`
(`Pop.pop_spec`'s contract) returns at `popRet` with `POk`. -/
theorem pop_ok (hp : WOn ρ k c rd sp) (hpop : PopE ρ) (hps : Pop.popFrame + 8 ≤ c.S) (H : WitnessPre c rd r sp es)
    (Q : PopCode) (ho : s0.seg.own = c.s.seg.own) (hl : len < 2 ^ 32) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 8 (Out c) NoH Q.chk (PC c r sp b len s0) g st)
    {vs : List E} {st' : Array Stream} (hmod : popStream r.streams c.sid len = .ok (vs, st'))
    {S : SState} (hm : Match (Q.chk.envAt k g st.data) S st1.data) (hL : ChkPop Q.toPopAt S)
    (hpc : Stop.Ok (Q.chk.envAt k g st.data) k st1 (.call popLabel Q.pr)) :
    Eventually ρ.tr (fun st2 ↦
      At2 k c.m0 8 (Out c) NoH Q.popRet (POk c rd r sp es b len Q.ro s0)
        (gC [] [] (resPopAt Q.ro) (Q.chk.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  obtain ⟨hg, hdf, hrun, σ0, h0, tb0, hsB⟩ := hA.p
  have hok := hL.1
  have hcov := hL.2.2.1
  obtain ⟨hsid, ents, hents, hn, hvs, hlen, rfl⟩ := popStream_ok hmod
  obtain ⟨hr0, hr1, hk1, hw1, hk01, hP, hrdi, hrsi, hrdx, hdf1, hag⟩ :=
    call_setup H Q hl hsid hA hsB hm hL
  have hro := Q.roOk
  have hB := H.block hsid
  have hPre := popPre_of hps H Q.roOk hP hr1 hk01 hag hrdi hrsi hsid hents hn
    (by rw [hvs, hlen, hrdx])
  obtain ⟨hrd1, -, -, hnext, hentry⟩ := pop_words H hag hrsi hsid
  obtain ⟨hd, hhdr, -, hrdE, hnwP, hvals⟩ := H.entries c.sid hsid ents hents _ hn
  rw [hvs] at hhdr hvals hnwP
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hPF : Pop.popFrame = 296 := rfl
  have hnwB : NoWrap (blk sp c.sid) 40 := hB.noWrap
  have hreg := regions_gh3 (k := k) (B := Q.chk) rfl hg.toGhR (d := st.data)
  -- The result's 24 bytes: in the frame.
  have hFo := frame_sub H.toHFrame (j := Q.ro + 8) (n := 24) (by omega)
    (by show Q.ro + 8 + 24 ≤ 2808; omega) (by decide)
  rw [show Q.ro + 8 - 8 = Q.ro by omega] at hFo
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
  have hOn : PopOn ρ st1.data :=
    ⟨fun q hq ↦ hp.hin.onStk hr1 q (scratchRet_mono (by omega) hP.rt.1.1 hP.rt.1.2.1 hq),
      fun q hq ↦ hp.ok.stk _ q (hp.hin.frame q (inO q (hrdi ▸ hq))), fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := byte_of (hrsi ▸ hq)
        exact hp.has_step H hsid hsB hP.rt.2.1 hP.rt.2.2.1 hP.held.table i hi, fun q hq ↦ by
        rw [hentry] at hq
        obtain ⟨i, hi, rfl⟩ := byte_of hq
        exact hp.shared _ _ (hrdE i hi)⟩
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := Q.popRet) (σ := []) (res := [])
    (resM := resPopAt Q.ro) (p := 3) (cp := []) (H' := NoH)
    (P' := POk c rd r sp es b len Q.ro s0)
    (Rc := RcOut (Q.chk.envAt k g st.data) c) hm hpc
    (fun m hPm ↦ (hpop m hPm).monoR fun _ h ↦ .inl h) ⟨hPre, hOn⟩ rfl hok ?_)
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
        InRange (c.R + BitVec.ofNat 64 Q.ro) 24 a ∨ nextBytes sp c.sid a := fun a hne ↦ by
    by_contra hn
    exact hne (hQsame a hn)
  -- The step from `chk`: the walk's return slot and the call's writes.
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hQsv.2
  have hw2 : SameOutside st.data.dmem st2.data.dmem (fun p ↦
      InRange (frameReg c.R).1 (frameReg c.R).2 p ∨ scratchRet c.m0 (c.S + 8) p ∨
        nextBytes sp c.sid p) := fun p hp ↦ by
    have h1 : st2.data.dmem.get? p = st1.data.dmem.get? p := by
      by_contra hne
      rcases hX p hne with h | h | h
      · exact hp (.inr (.inl (stkW p h)))
      · exact hp (.inl (inO p h))
      · exact hp (.inr (.inr h))
    exact h1.trans (hw1 p fun h ↦ hp (.inl h))
  have O := H.on.of_step hsB (hr0.trans H.rsp.symm) hdf fun _ h ↦ W_ro H.toHFrame h
  have F := (FrameOk.of_step H.on H.frame H.lookupsOff hsB).1
  have hscr : scratchRet st.data (c.S + 8) = scratchRet c.m0 (c.S + 8) := by
    funext p; unfold scratchRet; rw [hr0, H.rsp]
  have hs2 : SegStep c.rt (c.S + 8) σ0 c.sa h0 s0 c.pg c.pgt c.ga c.n c.gh tb0
      (fun p ↦ c.W p ∨ nextBytes sp c.sid p) σ0 h0 s0 tb0 st.data st2.data :=
    SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 O.held.live hk2 hw2
      (fun p hp ↦ by
        rcases hp with h | h | h
        · exact .inr (.inl (.inr h))
        · exact .inr (.inl (.inl h))
        · exact .inr (.inr h))
      (fun p hp ↦ by
        rcases hp with h | h | h
        · exact frame_not_own0 H.toHFrame hsB h
        · exact O.rt.2.2.2.1 p (by rw [hscr]; exact h)
        · obtain ⟨i, hi, rfl⟩ := byte_of (next_blk H hsid h)
          obtain ⟨hmp, ho', hseg, -, -⟩ := hB.keep H.toHFrame i hi
          exact hsB.not_own_entry hmp ho' hseg)
      (fun l hl i hi hp ↦ by
        rcases hp with h | h | h
        · exact H.frame.got l hl i hi h
        · exact O.rt.2.2.2.2.2 l hl i hi (by rw [hscr]; exact h)
        · exact hB.got l hl i hi (next_blk H hsid h))
      (O.held.agree hk2 fun p hp ↦ hw2 p fun hx ↦ by
        rcases hx with h | h | h
        · exact foot_not_frame O.held F hp h
        · exact (SegOn.foot O hp).2.1 (by rw [hscr]; exact h)
        · exact hB.not_foot_step H.toHFrame hsB hp (next_blk H hsid h))
      rfl
      (fun p hp ↦ by
        rcases hp with h | h | h
        · exact mapped_byte F.mapped h
        · exact mapped_byte O.rt.1.2.2 (show scratchRet st.data (c.S + 8) p by rw [hscr]; exact h)
        · obtain ⟨i, hi, rfl⟩ := byte_of (next_blk H hsid h)
          obtain ⟨hmp, -, -, -, -⟩ := hB.keep H.toHFrame i hi
          exact hA.kept _ hmp)
  have hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ nextBytes sp c.sid p) σ0 h0 s0 tb0 c.m0 st2.data :=
    (SegStep.trans H.on.rt.2.2.1 H.on.held.live hsB hs2 ho fun p h1 h2 ↦
      absurd (by rw [hscr]; exact h1) h2).mono fun p hp ↦ hp.elim .inl id
  -- The shared reads are kept.
  have hkeepRd : ∀ p, rd p → st2.data.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦ by
    obtain ⟨ho, hmp, hseg, htb, hW⟩ := H.rdOk p hp
    refine hs.keeps_entry hmp ho hseg htb fun h ↦ h.elim hW fun hn ↦ ?_
    obtain ⟨i, hi, rfl⟩ := byte_of (next_blk H hsid hn)
    exact hB.rd i hi hp
  -- The stream's bytes below its cursor are kept.
  have hkeepB : ∀ q < 32, st2.data.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) =
      c.m0.dmem.get? (blk sp c.sid + BitVec.ofNat 64 q) := fun q hq ↦ by
    obtain ⟨hmp, ho, hseg, htb, hW⟩ := hB.keep H.toHFrame q (by omega)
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
  have e8 : c.R + BitVec.ofNat 64 Q.ro + 8#64 = c.R + BitVec.ofNat 64 (Q.ro + 8) := by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have e16 : c.R + BitVec.ofNat 64 Q.ro + 16#64 = c.R + BitVec.ofNat 64 (Q.ro + 16) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add]
  rw [e8] at hQptr
  rw [e16] at hQlen
  -- The call's effect at `popRet`: the cursor in its new region 3, the stream's 40 bytes.
  have hgp := hg.pop (k := k) (ro := Q.ro) (B := Q.chk) (d := st.data) (d' := st2.data)
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (Q.chk.envAt k g st.data) (climPopAt Q.ro) a ∨ Out c a ∨ Unm c.m0 a ∨
        NewIn Q.popRet (gC [] [] (resPopAt Q.ro) (Q.chk.envAt k g st.data) st2.data) 3 a :=
      fun a hne ↦ by
    rcases hX a hne with h | h | h
    · exact .inr (.inl (.inr (.inl (stkB a h))))
    · rw [ProverX64V3Clmul.Runtime.inRange_iff hnwO, hO] at h
      refine .inl ⟨(0, Q.ro + 8, Q.ro + 80), by simp [climPopAt], c.R - 8#64, frameBytes + 8,
        by rw [hreg]; rfl, ?_, ?_⟩ <;> dsimp only <;> rw [hR8] <;> omega
    · have e : (blk sp c.sid + 32#64).toNat = (blk sp c.sid).toNat + 32 :=
        toNat_add_of_lt (by unfold NoWrap at hnwB; omega)
      unfold nextBytes at h
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwB; rw [e]; omega),
        e] at h
      refine .inr (.inr (.inr ⟨3, blk sp c.sid, 40, le_rfl, ?_, by omega, by omega⟩))
      rw [Cut.regions_get]
      simp only [PopAt.popRet, mkCutD, rsH3, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, hgp.bk]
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
  exact ⟨⟨rc_frameN hA rfl (rs_mapped H rfl (Or.inl rfl) hg.toGhR) chg, fun a h ↦ h.1,
      fun _ _ _ hb _ hi h ↦ h.2 _ _ _ hb _ hi rfl, hQsv.2, hQsv.1⟩, (fun _ h ↦ by cases h),
    fresh_blk H hsid rfl rfl hgp.toGhR (hk01.trans hQsv.2), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a ha ↦ .inl (covered_all (gC_gok [] [] (resPopAt Q.ro) _ _) hcov (ha.elim id False.elim)),
    hgp, hQdf.trans hdf1, hrun, vs, _, hmod, hd.ptr, hQok, hQptr, hQlen, hnwP,
    fun j hj ↦ ⟨wordE_of_agree (hvals j hj).1 fun q hq ↦ hkeepRd _ ((hvals j hj).2 q hq),
      (hvals j hj).2⟩, hst2, σ0, h0, tb0, hs⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
