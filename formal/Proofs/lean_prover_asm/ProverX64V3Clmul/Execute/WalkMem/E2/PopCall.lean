module

public import ProverX64V3Clmul.Execute.WalkMem.StreamNext
public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.Words
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
public import ProverX64V3Clmul.Execute.Pop
public import ProverX64V3Clmul.Execute.PopFail.Contract

/-!
# `walk::<Mem>`'s call of `Stream::pop` (x86-64)

`WitnessStack` and `WitnessHeap` pop their stream's next entry: `Stream::pop(out, stream, len)`
with `out` a frame slot (`2416(%rsp)`, `2488(%rsp)`) and `stream` the taken stream `sid` (`hs.ptr + 40 sid`).
On its success path (`Pop.pop_spec`) the call writes its own stack, `out`'s 24 bytes and the
stream's cursor (its word at `32`, in the taken streams' block).

- `restoreAt`: memory with `n` bytes from `a` restored to another's. The call's effect with the
  cursor restored is a call on the `Mem` that leaves it (`MemCallPost.of_keep`); the cursor's write
  is then `On.of_run`'s.
- `popPre_of`: `Pop.PopPre` at the call, from the loop's state, the stream's entry (`entries_vec`)
  and its length.
- `pop_call`: from a walk's leaf at the call, the loop at the return with the stream's cursor one
  more (`LS.withStream`), `out` the entry's pointer and length, the entry's values kept.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE mapped_byte popLabel)
open ProverX64V3Clmul.Execute.SegRun (StreamAt)
open ProverX64V3Clmul.Runtime (StackOk.mono LiveApart.of_kept GotSlots.of_sameOutside)
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee (apart_of_bytes)
open ProverAsm.Model.Execute (Stream)
open ProverX64V3Clmul.Hints (TableMem)
open LeanVM.Parameters (E)

@[expose] public section

/-! ## Memory with bytes restored -/

theorem if_pos_eq' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem if_neg_eq' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- **`d'` with the `n` bytes from `a` restored to `d`'s.** -/
def restoreAt (d d' : DataMem) (a : BitVec 64) : Nat → DataMem
  | 0 => d'
  | n + 1 => (restoreAt d d' a n).alter (a + BitVec.ofNat 64 n) fun _ ↦ d.get? (a + BitVec.ofNat 64 n)

theorem restoreAt_get (d d' : DataMem) (a p : BitVec 64) :
    ∀ n, n < 2 ^ 64 →
      (restoreAt d d' a n).get? p = if (p - a).toNat < n then d.get? p else d'.get? p
  | 0, _ => by simp [restoreAt]
  | n + 1, hn => by
    have ih := restoreAt_get d d' a p n (by omega)
    rw [restoreAt, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_alter,
      ← Std.ExtHashMap.get?_eq_getElem?, ih]
    by_cases h : a + BitVec.ofNat 64 n = p
    · subst h
      simp [Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega)]
    · have hne : (p - a).toNat ≠ n := fun e ↦ h (by rw [← e]; exact add_sub_toNat' a p)
      have e1 : (p - a).toNat < n + 1 ↔ (p - a).toNat < n := by omega
      simp only [beq_iff_eq, h, ↓reduceIte, e1]

theorem restoreAt_in {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hp : InRange a n p) : (restoreAt d d' a n).get? p = d.get? p := by
  rw [restoreAt_get _ _ _ _ n hn]; exact if_pos_eq' hp

theorem restoreAt_out {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hp : ¬ InRange a n p) : (restoreAt d d' a n).get? p = d'.get? p := by
  rw [restoreAt_get _ _ _ _ n hn]; exact if_neg_eq' hp

/-- **A word kept where the plan's reads are**: its 24 bytes among them. -/
theorem wordE_of_reads {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {v : E}
    (hr : ∀ q < 24, R (a + BitVec.ofNat 64 q)) (hag : ∀ p, R p → d'.get? p = d.get? p)
    (hw : WordE d a v) : WordE d' a v := by
  have e : ∀ o i : Nat, a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) :=
    fun o i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨h0, h8, h16⟩ := hw
  refine ⟨h0.of_agree fun i hi ↦ hag _ (hr i (by omega)), h8.of_agree fun i hi ↦ ?_,
    h16.of_agree fun i hi ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]; exact hag _ (hr _ (by omega))
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]; exact hag _ (hr _ (by omega))

/-! ## The call -/

section
variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **The taken stream `sid`'s block**: stream `sid` (`sid < size`) is in the taken streams' one
block, `(hs.ptr, 40 cap)`, live, data memory, not wrapping. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.streamBlock {d : DataMem} (H : Held c s d) {sid : Nat}
    (hi : sid < s.r.streams.size) :
    (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.hs.block 40 ∧ sid < s.hs.cap.toNat ∧
      s.hs.ptr.toNat + 40 * s.hs.cap.toNat ≤ 2 ^ 64 := by
  have hcap : sid < s.hs.cap.toNat := lt_of_lt_of_le hi H.taken.1
  have hcap0 : s.hs.cap ≠ 0 := fun h0 ↦ by simp [h0] at hcap
  have hblk : (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.hs.block 40 := by
    simp only [VecHdr.block, hcap0, ↓reduceIte, List.mem_singleton]
  exact ⟨hblk, hcap, H.disj.1 _ (List.mem_append_right _ (LS.mem_blocks.2.1 hblk))⟩

/-- **A frame byte is none of `TABLE`'s memory.** -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.frame_not_table {d : DataMem} (H : Held c s d) {p : BitVec 64}
    (hp : InRange c.frameReg.1 c.frameReg.2 p) : ¬ TableMem s.tb p := by
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hnwF : NoWrap c.frameReg.1 c.frameReg.2 := H.disj.1 _ hfrR
  obtain ⟨hT, hTb⟩ := H.offTable _ hfrR
  rintro (hq | ⟨hb', htb, x, hxm, hq⟩)
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF H.table.2.1 hT hp hq
  · have ht := H.table.2.2.2.2
    rw [htb] at ht
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF
      (ht.2.2.2.2.1.1 x (List.mem_cons_of_mem _ hxm)) (hTb hb' htb x hxm) hp hq

/-- **`Stream::pop`'s precondition at the call** (RSP `R - 8`), the loop at `s` (`Held`, the
callee's `MemCallPre`): `out` the frame slot `oo`, the stream `sid` in RSI, its next entry `e` of
the length in EDX; its stack within the callees'. -/
theorem popPre_of {m m1 : MachineData} (h : On c s L m) (hrsp : rspOf m1 = c.R - 8#64)
    (H1 : Held c s m1.dmem) (P : MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb m1)
    (hPS : Pop.popFrame ≤ c.S) {oo : Nat} (hoF : oo + 8 + 24 ≤ frameBytes)
    (hrdi : reg m1 .rdi = c.slot oo) {sid : Nat}
    (hrsi : reg m1 .rsi = s.hs.ptr + BitVec.ofNat 64 (40 * sid)) {st : Stream}
    (hst : s.r.streams[sid]? = some st) {es : Array (List E)} (hes : st.entries = some es)
    {e : List E} (he : es[st.next]? = some e) (hlen : e.length = (reg m1 .rdx).toNat % 2 ^ 32) :
    Pop.PopPre m1 := by
  obtain ⟨hS, hRtop⟩ := h.stackN
  have hnwF := h.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hPF : Pop.popFrame = 296 := rfl
  obtain ⟨hi, hsti⟩ := Array.getElem?_eq_some_iff.mp hst
  obtain ⟨hblk, hcap, hnwB⟩ := H1.streamBlock hi
  obtain ⟨hSA, hEn, -⟩ := H1.taken.2.1 sid hi
  rw [hsti] at hSA hEn
  obtain ⟨hj, hej⟩ := Array.getElem?_eq_some_iff.mp he
  have hV := c.K.entries_vec _ _ _ _ hEn hes st.next hj
  rw [hej] at hV
  obtain ⟨hd, hhdr, hnwE, hrdE, -, -⟩ := hV
  have hent : Pop.entriesOf m1 = (s.ent sid).1 := by
    unfold Pop.entriesOf
    rw [hrsi, hSA.entries.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnext : Pop.nextOf m1 = st.next := by unfold Pop.nextOf; rw [hrsi]; exact hSA.next.2
  have hentry : Pop.entryOf m1 = (s.ent sid).1 + BitVec.ofNat 64 (24 * st.next) := by
    unfold Pop.entryOf; rw [hent, hnext]
  -- The numbers: `out` at `R + oo`, the callee's frame `R - 304`, the stream in its block.
  have hout : (reg m1 .rdi).toNat = c.R.toNat + oo := by
    rw [hrdi, slot_toNat hnwF (o := oo) (by omega), hR8]; omega
  have hstk : (stackBelow m1 Pop.popFrame).toNat = c.R.toNat - 304 := by
    unfold stackBelow
    rw [hrsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8, hPF]; omega
  have hself : (reg m1 .rsi).toNat = s.hs.ptr.toNat + 40 * sid := by
    rw [hrsi]; exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have hnwS : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 16) := by
    unfold NoWrap; rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS]; omega
  have hSN : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS
  -- The block is apart from the frame and the callees' stack.
  have hbF : Apart c.frameReg.1 c.frameReg.2 s.hs.ptr (40 * s.hs.cap.toNat) := by
    have hd := H1.disj.2
    rw [regions_cons] at hd
    exact (List.pairwise_cons.mp hd).1 _ (List.mem_append_right _ (LS.mem_blocks.2.1 hblk))
  have hbS := H1.stack.1 _ (List.mem_append_left _ (LS.mem_blocks.2.1 hblk))
  simp only [Ctx.frameReg] at hbF
  unfold Apart at hbF hbS
  rw [hR8] at hbF
  rw [hSN] at hbS
  dsimp only at hbF hbS
  have hPS' : 296 ≤ c.S := hPF ▸ hPS
  have hWF : walkFrame = 2688 := rfl
  -- The entry's bytes are the plan's reads: in no region, off the callees' stack.
  have hrdE' : ∀ p, InRange (Pop.entryOf m1) 24 p → c.K.reads p := fun p hp ↦ by
    rw [hentry] at hp; exact of_byte hrdE hp
  have hEntOff : ∀ p, InRange (Pop.entryOf m1) 24 p →
      ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 16) p ∧ ¬ InRegions (s.regions c) p :=
    fun p hp ↦ ⟨(H1.readsOk p (hrdE' p hp)).2.2.2, fun hr ↦ H1.reads p hr (hrdE' p hp)⟩
  have hnwE' : NoWrap (Pop.entryOf m1) 24 := by rw [hentry]; exact hnwE
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hbR : (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.regions c :=
    List.mem_append_right _ (LS.mem_blocks.2.1 hblk)
  have hnwOut : NoWrap (reg m1 .rdi) 24 := by unfold NoWrap; rw [hout]; omega
  have hnwSelf : NoWrap (reg m1 .rsi) 40 := by unfold NoWrap; rw [hself]; omega
  have hnwStk : NoWrap (stackBelow m1 Pop.popFrame) (Pop.popFrame + 8) := by
    unfold NoWrap; rw [hstk, hPF]; omega
  -- A byte of `out` is the frame's; a byte of the stream the block's.
  have outF : ∀ p, InRange (reg m1 .rdi) 24 p → InRange c.frameReg.1 c.frameReg.2 p := fun p hp ↦ by
    rw [hrdi] at hp; exact c.slot_in_frame (o := oo) hoF hp
  have selfB : ∀ p, InRange (reg m1 .rsi) 40 p → InRange s.hs.ptr (40 * s.hs.cap.toNat) p :=
    fun p hp ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwSelf, hself] at hp
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwB]; omega
  refine ⟨StackOk.mono P.rt.1 hPS, fun j hj ↦ (H1.frame_mapped (outF _ (Hints.inRange_off0 hj))).1,
    hnwOut, fun j hj ↦ mapped_byte (H1.live _ (LS.mem_blocks.2.1 hblk)).2.1
      (selfB _ (Hints.inRange_off0 hj)), hnwSelf,
    fun j hj ↦ (H1.readsOk _ (hrdE' _ (Hints.inRange_off0 hj))).2.1, hnwE', ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold Apart; rw [hout, hstk, hPF]; omega
  · unfold Apart; rw [hself, hstk, hPF]; omega
  · unfold Apart; rw [hout, hself]; omega
  · refine apart_of_bytes hnwE' hnwStk (by decide) (by rw [hPF]; decide) fun p hp hq ↦
      (hEntOff p hp).1 ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwStk, hstk, hPF] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS, hSN]; omega
  · exact apart_of_bytes hnwOut hnwE' (by decide) (by decide) fun p hp hq ↦
      (hEntOff p hq).2 ⟨_, hfrR, outF p hp⟩
  · exact apart_of_bytes hnwSelf hnwE' (by decide) (by decide) fun p hp hq ↦
      (hEntOff p hq).2 ⟨_, hbR, selfB p hp⟩
  · rw [hent]
    intro h0
    have hp := hSA.present
    rw [hes, h0] at hp
    simp at hp
  · rw [hnext, hrsi, hSA.len.2, ← hSA.size es hes]; exact hj
  · rw [hentry, hhdr.2.2.1.2, hlen]

/-- **`Stream::pop` called from the loop**: from a walk's leaf at its call (RSP `R - 8`, writes
`lim` the handler's spills), `out` the frame slot `oo`, the taken stream `sid` in RSI, its next
entry `e` of EDX's length; `pop_spec` and its stack within the callees'. The machine reaches a stop
or the return, the loop at a state `s'` with `s`'s `Mem` and the stream's cursor one more, a step
from `m`, the locals kept, the frame above `R` but `out` as at the call; `out` holds `Ok` of the
entry's buffer (its values the plan's reads) and length. -/
theorem pop_call (hpop : Spec (Kraken.Labels.label! popLabel) Pop.PopPre Pop.PopPost)
    (hPS : Pop.popFrame ≤ c.S) {m : MachineData} (h : On c s L m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    {st1 : MachineState} (hm1 : Match (c.env m ex ro ret) S st1.data)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) {hl : Bool} (hok : frameFree hl ro lim = true) {i : Nat}
    (hpc : Stop.Ok (c.env m ex ro ret) k st1 (.call popLabel i))
    {oo : Nat} (hoF : oo + 8 + 24 ≤ frameBytes)
    (hoo : frameFree hl [] [(0, oo + 8, oo + 8 + 24)] = true) (hrdi : reg st1.data .rdi = c.slot oo)
    {sid : Nat}
    (hrsi : reg st1.data .rsi = s.hs.ptr + BitVec.ofNat 64 (40 * sid)) {st : Stream}
    (hst : s.r.streams[sid]? = some st) {es : Array (List E)} (hes : st.entries = some es)
    {e : List E} (he : es[st.next]? = some e)
    (hlen : e.length = (reg st1.data .rdx).toNat % 2 ^ 32) {R : MachineState → Prop}
    (hstop : ∀ st, AllocAbort st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → ∀ s' : LS,
      On c s' L st2.data → Step c s s' [] m st2.data → s'.mem = s.mem →
      s'.r = (s.withStream sid { st with next := st.next + 1 }).r →
      s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk → s'.hs = s.hs →
      KeepsLocals c hl m st2.data → SavedRegs st1.data st2.data →
      (∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot oo) 24 p →
        st2.data.dmem.get? p = st1.data.dmem.get? p) →
      WordAt st2.data.dmem (c.slot oo) 4 (2 ^ 32 - 1) →
      WordAt st2.data.dmem (c.slot oo + 16#64) 8 e.length →
      (∃ hd : VecHdr, WordAt st2.data.dmem (c.slot oo + 8#64) 8 hd.ptr.toNat ∧
        NoWrap hd.ptr (24 * e.length) ∧ ∀ v (hv : v < e.length),
          WordE st2.data.dmem (hd.ptr + BitVec.ofNat 64 (24 * v)) e[v] ∧
          ∀ q < 24, c.K.reads (hd.ptr + BitVec.ofNat 64 (24 * v) + BitVec.ofNat 64 q)) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hnwF := h.frame_noWrap
  obtain ⟨hS, hRtop⟩ := h.stackN
  have hF : frameBytes = 2696 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    have := eval_ptr hb0 0
    simpa using this
  have hdf : st1.data.df = false := hm1.df.trans h.df
  obtain ⟨hk, hs, hW, hkeep⟩ := h.leafW hwf hm1 hw hok
  have P := h.memCallPre hrsp hdf hk hs fun p hp ↦ ⟨(hW p hp).1, (hW p hp).2.1⟩
  have H1 : Held c s st1.data.dmem := h.held.of_agree hk fun p hp ↦ hs p fun hw ↦ (hW p hw).2.1 hp
  have hPre := popPre_of h hrsp H1 P hPS hoF hrdi hrsi hst hes he hlen
  -- The stream, its block, its cursor; the entry.
  obtain ⟨hi, hsti⟩ := Array.getElem?_eq_some_iff.mp hst
  obtain ⟨hblk, hcap, hnwB⟩ := H1.streamBlock hi
  obtain ⟨hSA, hEn, -⟩ := H1.taken.2.1 sid hi
  rw [hsti] at hSA hEn
  obtain ⟨hj, hej⟩ := Array.getElem?_eq_some_iff.mp he
  have hV := c.K.entries_vec _ _ _ _ hEn hes st.next hj
  rw [hej] at hV
  obtain ⟨hd, hhdr, -, -, hnwP, hvals⟩ := hV
  have hnext : Pop.nextOf st1.data = st.next := by
    unfold Pop.nextOf; rw [hrsi]; exact hSA.next.2
  have hentry : Pop.entryOf st1.data = (s.ent sid).1 + BitVec.ofNat 64 (24 * st.next) := by
    unfold Pop.entryOf Pop.entriesOf
    rw [hnext, hrsi, hSA.entries.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  set cur := s.hs.ptr + BitVec.ofNat 64 (40 * sid) + 32#64 with hcur
  have curB : ∀ p, InRange cur 8 p → InRange s.hs.ptr (40 * s.hs.cap.toNat) p := fun p hp ↦ by
    have e3 : cur.toNat = s.hs.ptr.toNat + 40 * sid + 32 := by
      rw [hcur, cursor_eq, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega),
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e3] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwB]; omega
  have hbB : (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.blocks := LS.mem_blocks.2.1 hblk
  -- The result's bytes: the frame's, off what `Held` reads and the locals.
  have outOk : ∀ p, InRange (c.slot oo) 24 p → (InRange (c.R - 8#64) frameBytes p ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∧ ¬ (slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) := by
    intro p hp
    have hok' := h.spills_ok (ex := []) (ro := []) (ret := 0) (lim := [(0, oo + 8, oo + 8 + 24)]) (hl := hl)
      hoo p (limW_of_slot rfl hnwF (o := oo) (n := 24) hoF (by decide) hp)
    exact ⟨⟨c.slot_in_frame hoF hp, hok'.1.2⟩, hok'.2⟩
  refine call_leafS (env := c.env m ex ro ret) (Stp := AllocAbort) hpc (fun m0 hP ↦ (hpop m0 hP).mono fun _ h ↦ .inl h)
    hPre (fun st2 hpc2 hrsp2 hQ ↦ ?_) hstop
  obtain ⟨hQok, hQptr, hQlen, hQnext, hQsame, hQsv, hQdf⟩ := hQ
  rw [hrdi] at hQok hQptr hQlen hQsame
  rw [hrsi] at hQnext hQsame
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  -- **The ghost**: the return's memory with the cursor restored.
  set g : DataMem := restoreAt st1.data.dmem st2.data.dmem cur 8 with hg
  have hgc : ∀ p, InRange cur 8 p → g.get? p = st1.data.dmem.get? p := fun p hp ↦
    restoreAt_in (by decide) hp
  have hgo : ∀ p, ¬ InRange cur 8 p → g.get? p = st2.data.dmem.get? p := fun p hp ↦
    restoreAt_out (by decide) hp
  set m'' : MachineData := { st2.data with dmem := g } with hm''
  -- Pop's stack is the call's scratch.
  have hPF : Pop.popFrame = 296 := rfl
  have stkScr : ∀ p, InRange (stackBelow st1.data Pop.popFrame) Pop.popFrame p →
      scratch st1.data c.S p := fun p hp ↦ by
    unfold stackBelow at hp; unfold scratch
    have e1 : (rspOf st1.data - BitVec.ofNat 64 Pop.popFrame).toNat = c.R.toNat - 8 - 296 := by
      rw [hrsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8, hPF]
    have e2 : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
      rw [hrsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, hPF] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2]; omega
  have hsame'' : SameOutside st1.data.dmem g (fun p ↦ scratch st1.data c.S p ∨
      InRange (c.slot oo) 24 p) := fun p hp ↦ by
    by_cases hc : InRange cur 8 p
    · exact hgc p hc
    · rw [hgo p hc]
      exact hQsame p fun h' ↦ by
        rcases h' with h' | h' | h'
        · exact hp (.inl (stkScr p h'))
        · exact hp (.inr h')
        · exact hc h'
  have hk'' : Kept st1.data.dmem g := fun p hp ↦ by
    by_cases hc : InRange cur 8 p
    · rw [hgc p hc]; exact hp
    · rw [hgo p hc]; exact hQsv.2 p hp
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  -- `out`'s bytes: the frame's, off the `Mem`'s footprint and `TABLE`'s memory.
  have outFoot : ∀ p, InRange (c.slot oo) 24 p → ¬ memFoot c.ma s.hm s.mem p ∧ ¬ TableMem s.tb p := by
    intro p hp
    have hf := (outOk p hp).1.1
    refine ⟨?_, H1.frame_not_table hf⟩
    rintro (⟨r, hr, hpr⟩ | ⟨h0, hpc⟩)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact not_inRange_of_apart
          (h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide)
            rfl rfl) hnwF (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])) hf hpr
      · exact H1.frame_not_block hf ⟨r, LS.mem_blocks.1 hr, hpr⟩
    · have hmask : WordAt st1.data.dmem (c.ma + 704#64) 8 0 := by
        have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hm := H1.mem.mem.links.hdr.mask
        rwa [e, h0] at hm
      have hE := H1.empty.1 _ H1.mem.mem.links.hdr.ptr hmask
      exact not_inRange_of_apart (hE.2.2.2.2 _ hfrR) hE.1 hnwF hpc hf
  obtain ⟨-, hinv, hla, hsc, hgs, hgot⟩ := P.rt
  have scrRet : ∀ p, scratch st1.data c.S p → scratchRet st1.data c.S p := fun p hp ↦ by
    unfold scratch scratchRet at *; exact inRange_mono (by omega) hp
  have hF'' : ProverX64V3Clmul.KeccakGkr.Frame c.rt s.σ s.σ (scratch st1.data c.S)
      (InRange (c.slot oo) 24) st1.data m'' := by
    refine ⟨fun p _ hp ↦ hk'' p hp, c.rt.inv_frame _ _ _ hinv fun p ho ↦ hsame'' p fun h' ↦ ?_,
      LiveApart.of_kept hla hk'', fun p hp ↦ hsame'' p fun h' ↦ hp ?_, fun p hp ↦ .inl hp,
      GotSlots.of_sameOutside hgs hsame'' fun l hl j hj h' ↦ ?_, rfl, rfl⟩
    · rcases h' with h' | h'
      · exact hsc p (scrRet p h') ho
      · exact (H1.frame_mapped (outOk p h').1.1).2 ho
    · rcases h' with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
    · rcases h' with h' | h'
      · exact hgot l hl j hj (scrRet _ h')
      · exact H1.got c.frameReg hfrR l hl j hj (outOk _ h').1.1
  have hsv'' : SavedOff s.σ.own st1.data m'' := ⟨hQsv.1, fun p _ hp ↦ hk'' p hp⟩
  have hpost : MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb s.mem (InRange (c.slot oo) 24) []
      (fun _ _ ↦ True) st1.data m'' :=
    MemCallPost.of_keep P outFoot hF'' hsv'' (hQdf.trans hdf)
      (fun p ⟨r, hr, hp⟩ ↦ by
        rw [List.mem_singleton.mp hr] at hp; exact (H1.frame_mapped (outOk p hp).1.1).2)
      (fun b ↦ by simp) (fun b hb ↦ absurd hb List.not_mem_nil) trivial
  obtain ⟨σ', hm', tb', hon'', hstep'', -, hfr''⟩ := h.of_memCall hrsp hk hs (fun p hp ↦ hW p hp)
    hpost (fun p hp ↦ (outOk p hp).1) hrsp2' babyBlocksPos
  set s'' : LS := { s with σ := σ', mem := s.mem, hm := hm', tb := tb' } with hs''
  -- **The cursor's write**, from `m''` to the return.
  have hcurG : ∀ p, ¬ InRange cur 8 p → st2.data.dmem.get? p = g.get? p := fun p hp ↦
    (hgo p hp).symm
  have hnextLt : st.next + 1 < 2 ^ 64 := by
    have h1 := lt_of_wordAt hSA.len
    have h2 : st.next < (s.ent sid).2 := by rw [← hSA.size es hes]; exact hj
    simp at h1; omega
  have hnext2 : WordAt st2.data.dmem cur 8 (st.next + 1) := by
    have := hQnext
    rw [hnext, Nat.mod_eq_of_lt hnextLt] at this
    exact this
  have hk2 : Kept g st2.data.dmem := fun p hp ↦ by
    by_cases hc : InRange cur 8 p
    · obtain ⟨j, hj, rfl⟩ := inRange_byte hc
      exact hnext2.1 j hj
    · rw [hcurG p hc]; exact hp
  have hT := TakenAt.of_next (s := s'') (d' := st2.data.dmem) hon''.held (i := sid) (st := st) hst
    (k := st.next + 1) (fun p hp _ ↦ hcurG p hp) hnext2
  set s' : LS := s''.withStream sid { st with next := st.next + 1 } with hs'
  have hbR'' : InRange cur 8 = fun p ↦ InRange cur 8 p := rfl
  have hon2 : On c s' L st2.data := by
    refine hon''.of_run (m' := st2.data) hrsp2' (hQdf.trans hdf) hk2 (b := (s.hs.ptr, 40 * s.hs.cap.toNat))
      hblk (W := InRange cur 8) (fun p hp ↦ (hcurG p hp)) (fun p hp ↦ .inr (curB p hp)) rfl rfl
      (by simp) hT
  have hstep2 : Step c s'' s' [] m'' st2.data :=
    Step.of_run hon'' hk2 (fun p hp ↦ hcurG p hp) (fun p hp ↦ ⟨(s.hs.ptr, 40 * s.hs.cap.toNat),
      List.mem_append_right _ ((LS.mem_blocks (s := s'')).2.1 hblk), curB p hp⟩) _
  have hstep : Step c s s' [] m st2.data := Step.trans h hon'' hstep'' hstep2
  -- What the call kept: the locals and the frame above `R` but `out`.
  have frameKeep : ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot oo) 24 p →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp hno ↦ by
    have hf := frame_of_walk hnwF hp
    have hnc : ¬ InRange cur 8 p := fun hc ↦ H1.frame_not_block hf ⟨_, hbB, curB p hc⟩
    rw [hcurG p hnc]; exact hfr'' p hp hno
  have kl : KeepsLocals c hl m st2.data := fun p hp ↦
    (frameKeep p (E3.local_above hnwF hp) fun ho ↦ (outOk p ho).2 hp).trans (hkeep p hp)
  -- The result's words.
  have hlenE : wordOf st1.data.dmem (Pop.entryOf st1.data + 16#64) 8 = e.length := by
    rw [hentry]; exact hhdr.2.2.1.2
  have hptrE : wordOf st1.data.dmem (Pop.entryOf st1.data + 8#64) 8 = hd.ptr.toNat := by
    rw [hentry]; exact hhdr.2.1.2
  rw [hlenE] at hQlen
  rw [hptrE] at hQptr
  have hrd1 : ∀ p, c.K.reads p → st1.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hs p fun hw ↦ (hW p hw).2.1
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))
  have hrd2 : ∀ p, c.K.reads p → st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp ↦
    (hstep.reads_kept h hon2 hp).trans (hrd1 p hp).symm
  refine cont st2 hpc2 s' hon2 hstep rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl kl ⟨hQsv.1, fun _ h ↦ (h trivial).elim⟩ frameKeep hQok hQlen
    ⟨hd, hQptr, hnwP, fun v hv ↦ ⟨wordE_of_reads (hvals v hv).2 hrd2 (hvals v hv).1,
      (hvals v hv).2⟩⟩

end

end

end ProverX64V3Clmul.Execute.WalkMem.E2
