module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts4
public import ProverX64V3Clmul.Execute.ExecOnce.DispBack
public import ProverX64V3Clmul.Pool.PlanJob.Head
import ProverAsm.Runtime.DispatchRt

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch, its drain set discharged

`ExecOnce.eo_disp` at `tlsC` (244) takes the drain set: `drain`'s contract on `Plan::new`'s job
(`hdrain`, `hpreD`), the trampoline's (`htr`, `hpreI`), `hempty`, the output's bytes off the call's
stack and the shared bytes (`hBf`), the futex wake (`hwake`). `eo_disp_plan` discharges it with

- the closure's environment `eoPlan` (the frame's words at `tlsC`), its lists `eoLists` (the hint
  map's events, `planNew`'s lists), the output's bytes the tasks' slots, the facts `PlanVal`;
- `drain`'s contract from `PlanDrainSpec`, the trampoline's from `PlanClaimSpec` (`plan_tramp`), both
  preconditions from the head's facts (`planHead_tls`, `PlanHead`);
- the futex wake from the runtime's contracts (`futexWake_of_contracts`).

`eo_slots_heap` and `eo_rtOwn` give `eo_backW`'s `EoBfHeap` and `EoRtOwn`.

The hypotheses `eo_disp_plan` names, each open:

- `PlanDrainSpec`: see `Pool.PlanJob.Val`. Producer: `Pool.PlanJob.plan_drain`, from `PlanClaimSpec` and
  `Pool.DrainKeepsClaims` (the clause the pool's contract lacks, open);
- `PlanClaimSpec`: the closure's contract. Producer: `ExecOnce.PlanJob.Closure`;
- `EoHints`: the hints at the entry. Producer: `ExecuteOncePre`'s program,
  by `ProgramLaws.HintMapIn` (its hint map's `Vec`s; no lemma yet);
- `EoPlanRo`: the closure's constants at the entry. Producer: the image (`ExecOnceStatics`);
- `EoPlanOff`: the dispatch's shared bytes not heap at the entry, the hints' and the constants' bytes
  off them, the GOT slots and the scratches' cells, the cells areas of the entry off the bytes the
  dispatch writes. Producer: `ExecuteOncePre`'s `ProveState` and `EnvApart`, with `EoPoolSite`;
- the kit's facts at the head (`HeadInv`) for the runtime state `σc` the function's blocks are live in
  (`Fr.RtNow`, as `P231.rt` gives it): `EoPoolSiteRt`, `EoPoolSite` at that state.
-/

namespace ProverX64V3Clmul.Pool.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint)
open ProverAsm.Model.Execute (RHint listsPerTask)
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoI)

@[expose] public section

/-- The dispatch's tasks: one per `1024` events. -/
abbrev eoTasks (hs : List (Nat × List RHint)) : Nat := (hs.length + 1023) / 1024

/-- **The closure's environment at `tlsC`** (`ExecOnce.Cuts3`), over `h` events: the captures in the
frame, the slots at ghost 48, the events at ghost 34. -/
def eoPlan (c : Call) (g : Nat → BitVec 64) (h : Nat) : PlanEnv where
  env := c.fr.base + 600#64
  cap := c.fr.base + 216#64
  outp := c.fr.base + 88#64
  slots := g 48
  lp := c.fr.base + 472#64
  vec := c.fr.base + 152#64
  lists := g 34
  n := h

/-- **The closure's lists**: `planNew`'s, one per event. -/
def eoLists (nc : Nat) (hs : List (Nat × List RHint)) : List (List RHint × Nat) :=
  (hmFold nc hs hs.length).2.1

/-- **The hints at the entry**: event `i`'s hints at `hp i`, the pointer of the `i`-th bucket's `Vec`,
not null; their 40 bytes each and their names' bytes areas of the entry; each hint's tag and stream
name, the name shorter than `2 ^ 63` bytes; fewer than `2 ^ 32` in all. OPEN hypothesis of
`eo_disp_plan`. Producer: `ExecuteOncePre`'s program, by `ProgramLaws.HintMapIn`; the count by
`ValidInput`. -/
structure EoHints [Kraken.Labels] (c : Call) (nc : Nat) (hs : List (Nat × List RHint))
    (ctrl : BitVec 64) (N : Nat) (hp : Nat → BitVec 64) : Prop where
  ptr : ∀ i < hs.length, WordAt c.m0.dmem (bucketAt c ctrl N i + 16#64) 8 (hp i).toNat
  nz : ∀ i < hs.length, hp i ≠ 0#64
  noWrap : ∀ i (hi : i < (eoLists nc hs).length), NoWrap (hp i) (40 * (eoLists nc hs)[i].1.length)
  area : ∀ i (hi : i < (eoLists nc hs).length), 0 < (eoLists nc hs)[i].1.length →
    c.fr.Area (hp i) (40 * (eoLists nc hs)[i].1.length)
  hint : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length),
    WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j)) 4 (hintTag (eoLists nc hs)[i].1[j]) ∧
      HintNameAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j)) (eoLists nc hs)[i].1[j]
  names : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length), ∀ s,
    (eoLists nc hs)[i].1[j].streamName = some s → ∀ p : BitVec 64,
      WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat →
        0 < s.utf8ByteSize → c.fr.Area p s.utf8ByteSize
  nameLt : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length), ∀ s,
    (eoLists nc hs)[i].1[j].streamName = some s → s.utf8ByteSize < 2 ^ 63
  count : ((eoLists nc hs).flatMap (·.1)).length < 2 ^ 32

/-- **The closure's constants at the entry**, areas pairwise apart. OPEN hypothesis of
`eo_disp_plan`. Producer: the image. -/
structure EoPlanRo [Kraken.Labels] (c : Call) : Prop where
  consts : PlanConsts c.m0.dmem
  disj : Disjoint planConstRegions
  area : ∀ r ∈ planConstRegions, c.fr.Area r.1 r.2

/-- **The job's memory off the dispatch's**, `d` the head's: the shared bytes not heap at the entry;
the hints' and the constants' bytes none of them, of a GOT slot's or a scratch cell's; `.LCPI475_0`'s none of
them; the cells areas of the entry, off the bytes the dispatch writes. OPEN hypothesis of `eo_disp_plan`. Producer:
`ExecuteOncePre`'s `ProveState` and `EnvApart`. -/
structure EoPlanOff [Kraken.Labels] (c : Call) (X : DispPool) (lines : Nat → BitVec 64 × Nat)
    (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (d : DataMem) : Prop where
  heap : ∀ q, X.Shared lines d q → ¬ c.fr.Heapish q
  ro : ∀ q, HintReads c.m0.dmem ls hp q ∨ InRegions planConstRegions q →
    ¬ X.Shared lines d q ∧ GotApart q 1 ∧
      ∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q
  lcpi : ∀ i < 16, ¬ X.Shared lines d (addrOf lcpi0 + BitVec.ofNat 64 i)
  cells : ∀ i < X.T, c.fr.Area (scratchCell (X.tbs i) X.off) scratchCellBytes ∧
    ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q → ¬ X.Fixed d q

/-- **The kit's facts at the dispatch's head for the function's runtime state**: at `tlsC`, for the
state `σc` in which the function's blocks are live, the kit's `HeadInv` and the job's memory off the
dispatch's for some lines. `ExecOnce.EoPoolSite` names some state; the job needs this one. OPEN
hypothesis. Producer: as `EoPoolSite`'s. -/
def EoPoolSiteRt [Host] (k : Nat) (c : Call) (X : DispPool) (nc : Nat)
    (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat) (tb : BitVec 64)
    (hp : Nat → BitVec 64) : Prop :=
  ∀ g st σc bl, AtC k c tlsC (PTls c nc hs ctrl N tb) g st →
    c.fr.RtNow σc (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl) st.data →
      ∃ lines, HeadInv eoK (eoCtx c X) σc lines st.data ∧
        EoPlanOff c X lines (eoLists nc hs) hp st.data.dmem

end

public section

/-- **The futex wake's contract** (`eo_disp`'s `hwake`) is one of the runtime's. -/
theorem futexWake_of_contracts [Host] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : Contracts rt S tb cell off) : FutexWakeSpec S :=
  h.2.2.2.2.2.2.2.2.2.1

/-- A word at `a'` whose bytes are another's at `a`. -/
theorem wordAt_move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

/-- The entry's stack ends below `2^64`: `s` bytes for the callees and a frame of `f` below RSP `r`. -/
private theorem stk_fits {r s f : Nat} (h1 : s + f ≤ r) (h2 : r + 8 ≤ 2 ^ 64) :
    r - (s + f) + (s + f + 8) ≤ 2 ^ 64 := by
  omega

section
variable [Kraken.Labels] {c : Call} {X : DispPool} {q : BitVec 64}

/-- The kit's stack is the call's. -/
theorem eo_stk (he : Entry c) (hS : 8 ≤ c.S) (h : eoK.Stk (eoCtx c X) q) :
    scratchRet c.m0 (c.S + frameSize) q := by
  have hF : frameSize = 2896 := rfl
  have h' : InRange (c.fr.base - BitVec.ofNat 64 c.S) (c.S - 8 + 2912) q := h
  rw [he.ok.base_sub] at h'
  unfold scratchRet
  unfold InRange at h' ⊢
  change (q - (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize))).toNat < _ at h'
  omega

/-- A byte of an area is off the call's stack. -/
theorem area_stk (he : Entry c) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n) (hq : InRange a n q) :
    ¬ scratchRet c.m0 (c.S + frameSize) q := by
  intro hs
  obtain ⟨h1, h2, h3, -⟩ := he.ok.rsp_toNat
  refine not_inRange_both ha.2.2.1 ?_ ha.2.1 hs hq
  unfold NoWrap
  rw [h3]
  exact stk_fits h1 h2

/-- A byte of an area is not heap at the entry. -/
theorem area_heapish (he : Entry c) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n)
    (hq : InRange a n q) : ¬ c.fr.Heapish q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  exact fun h ↦ Fr.heapish_not_clean h (he.ok.clean_of_area ha) hi rfl

/-- **The hints' bytes lie in areas of the entry.** -/
theorem hintReads_area {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}
    {hp : Nat → BitVec 64} (hH : EoHints c nc hs ctrl N hp)
    (h : HintReads c.m0.dmem (eoLists nc hs) hp q) : ∃ a n, c.fr.Area a n ∧ InRange a n q := by
  rcases h with ⟨i, hi, h⟩ | ⟨i, hi, j, hj, a, len, h1, h2, h3, h4⟩
  · refine ⟨_, _, hH.area i hi (Nat.pos_of_ne_zero fun h0 ↦ ?_), h⟩
    rw [h0] at h
    exact absurd h (Nat.not_lt_zero _)
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
    obtain ⟨p, hp0, hp8, -, -⟩ := (hH.hint i hi j hj).2 s hs
    have e8 : hp i + BitVec.ofNat 64 (40 * j) + 24#64 + 8#64 =
        hp i + BitVec.ofNat 64 (40 * j) + 32#64 := add_add_ofNat _ 24 8
    rw [e8] at hp8
    have ha : a = p.toNat := h1.2.symm.trans hp0.2
    have hl : len = s.utf8ByteSize := h2.2.symm.trans hp8.2
    rw [ha, hl, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h4
    exact ⟨_, _, hH.names i hi j hj s hs p hp0 (Nat.lt_of_le_of_lt (Nat.zero_le _) h4), h4⟩

end

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat} {tb : BitVec 64} {X : DispPool} {g : Nat → BitVec 64} {st : MachineState}
  {σc : RtState} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {hp : Nat → BitVec 64}
  {q : BitVec 64}

/-! ## The frame -/

/-- **The kit's frame past its slots** is off the bytes the dispatch writes. -/
theorem eo_frame_free (hI : HeadInv eoK (eoCtx c X) σc lines st.data) {x : Nat} (hx : 56 ≤ x)
    (hx' : x < 2912) : ¬ DispW eoK (eoCtx c X) st.data ((eoCtx c X).base + BitVec.ofNat 64 x) := by
  have hf := hI.fr
  have htop : (eoCtx c X).base.toNat + 2912 ≤ 2 ^ 64 := hf.top
  have hS : eoK.Stk (eoCtx c X) ((eoCtx c X).base + BitVec.ofNat 64 x) := hf.frame_stack hx'
  have hq : ((eoCtx c X).base + BitVec.ofNat 64 x).toNat = (eoCtx c X).base.toNat + x :=
    hf.base_add hx'
  have hall : ∀ s ∈ eoK.slots, s.1 + s.2.1 ≤ 56 := by decide
  rintro (hit | h16 | ⟨s, hs, hin⟩ | ⟨hT, hpm⟩ | hlo)
  · exact hI.stackX _ hS (shared_it hit)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h16
    omega
  · have hsl := hall s hs
    have hb1 : ((eoCtx c X).base + BitVec.ofNat 64 s.1).toNat = (eoCtx c X).base.toNat + s.1 :=
      hf.base_add (by show s.1 < 2912; omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb1]; omega), hb1] at hin
    omega
  · exact hI.stackX _ hS (.inl (.inl ⟨hT, hpm⟩))
  · have := (hf.out_stack hlo).2
    omega

/-- **A frame word at `tlsC`.** -/
theorem tls_word (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) {o : Nat} {v : Sym}
    (hw : (⟨0, o, 8, v⟩ : Write) ∈ tlsC.words) :
    WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (v.eval (tlsC.envAt k g st.data)).toNat := by
  have hb0 : (tlsC.envAt k g st.data).base 0 = c.fr.base :=
    Env.base_eq (region0 (B := tlsC) (more := []) rfl hA)
  refine wordAt_of_digits (by
    have := (v.eval (tlsC.envAt k g st.data)).isLt; simpa using this) fun i hi ↦ ?_
  have h := hA.m.known ⟨0, o, 8, v⟩ hw i hi
  change st.data.dmem.get? ((tlsC.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + i)) =
    some (Sym.byteOf (v.eval (tlsC.envAt k g st.data)) i) at h
  rw [hb0, ← add_add_ofNat] at h
  rw [h, ProverX64V3Clmul.Hints.byteOf_eq']

/-- **The words of the closure's environment** are the frame's at `tlsC`. -/
theorem eoPlan_words (he2 : Entry2 c nc hs ctrl N)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    ∀ w ∈ (eoPlan c g hs.length).words, ∃ o, 48 ≤ o ∧ o + 8 ≤ 2896 ∧
      w.1 = c.fr.base + BitVec.ofNat 64 o ∧ WordAt st.data.dmem w.1 8 w.2 := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hl := he2.hLt
  have hb0 : (tlsC.envAt k g st.data).base 0 = c.fr.base :=
    Env.base_eq (region0 (B := tlsC) (more := []) rfl hA)
  have hptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (tlsC.envAt k g st.data) =
      c.fr.base + BitVec.ofNat 64 o := fun o ↦ by
    show (tlsC.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
  have hn : (g 45).toNat = hs.length := by
    rw [hP.g45, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e8 : c.fr.base + 216#64 + 8#64 = c.fr.base + BitVec.ofNat 64 224 := add_add_ofNat _ 216 8
  have e160 : c.fr.base + 152#64 + 8#64 = c.fr.base + BitVec.ofNat 64 160 := add_add_ofNat _ 152 8
  have e168 : c.fr.base + 152#64 + 16#64 = c.fr.base + BitVec.ofNat 64 168 := add_add_ofNat _ 152 16
  -- a word at `o` holding the address of the frame's `o'`
  have hwp : ∀ o o' : Nat, (⟨0, o, 8, .ptr 0 (o' : Int)⟩ : Write) ∈ tlsC.words →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (c.fr.base + BitVec.ofNat 64 o').toNat :=
    fun o o' hw ↦ by
      have := tls_word hA hw
      rwa [hptr] at this
  intro w hw
  simp only [PlanEnv.words, eoPlan, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨600, by decide, by decide, rfl, hwp 600 216 (by simp [tlsC, tlsWords])⟩
  · exact ⟨216, by decide, by decide, rfl, hwp 216 88 (by simp [tlsC, tlsWords])⟩
  · exact ⟨88, by decide, by decide, rfl, tls_word hA (v := .var 48) (by simp [tlsC, tlsWords])⟩
  · refine ⟨224, by decide, by decide, e8, ?_⟩
    rw [e8]
    exact hwp 224 472 (by simp [tlsC, tlsWords])
  · exact ⟨472, by decide, by decide, rfl, hwp 472 152 (by simp [tlsC, tlsWords])⟩
  · refine ⟨160, by decide, by decide, e160, ?_⟩
    rw [e160]
    exact tls_word hA (v := .var 34) (by simp [tlsC, tlsWords])
  · refine ⟨168, by decide, by decide, e168, ?_⟩
    rw [e168, ← hn]
    exact tls_word hA (v := .var 45) (by simp [tlsC, tlsWords])

/-! ## The function's blocks -/

omit [Host] in
theorem eo_slot0 (c : Call) (g : Nat → BitVec 64) (h : Nat) : (eoPlan c g h).slot 0 = g 48 :=
  BitVec.add_zero (g 48)

omit [Host] in
/-- The chunks' block, with a task. -/
theorem mem_chBlk {n : Nat} (hn : n ≠ 0) {L L' : List Region} :
    (g 48, 56 * n) ∈ chBlk n g ++ L ++ L' := by
  simp [chBlk, hn]

omit [Host] in
/-- The events' block, with an event. -/
theorem mem_evBlk {h : Nat} (hh : h ≠ 0) {L L' : List Region} :
    (g 34, 32 * h) ∈ L ++ evBlk h g ++ L' := by
  simp [evBlk, hh]

omit [Host] in
/-- **A slot's byte** is one of the chunks' block. -/
theorem eo_slot_block (h : (eoPlan c g hs.length).Slots 0 (eoTasks hs) q) {L L' : List Region} :
    (g 48, 56 * eoTasks hs) ∈ chBlk (eoTasks hs) g ++ L ++ L' ∧ InRange (g 48) (56 * eoTasks hs) q := by
  have h' : InRange ((eoPlan c g hs.length).slot 0) (56 * eoTasks hs) q := h
  rw [eo_slot0] at h'
  refine ⟨mem_chBlk fun h0 ↦ ?_, h'⟩
  rw [h0] at h'
  exact absurd h' (Nat.not_lt_zero _)

/-- **The output's bytes are heap at the entry** (`eo_backW`'s `EoBfHeap`). -/
theorem eo_slots_heap (hrt : c.fr.RtNow σc (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl) st.data) :
    EoBfHeap c ((eoPlan c g hs.length).Slots 0 (eoTasks hs)) := fun q hq ↦ by
  obtain ⟨hb, hin⟩ := eo_slot_block hq
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
  exact hrt.heapish hb i hi

omit [Host] in
/-- **The runtime's memory at the head is heap at the entry** (`eo_backW`'s `EoRtOwn`). -/
theorem eo_rtOwn [Kraken.Labels] {bl : List Region} {d : MachineData} (hrt : c.fr.RtNow σc bl d) :
    EoRtOwn c σc := hrt.own

/-- **A byte of one of the function's blocks** is none of the runtime's, off the kit's stack, the
shared bytes, the GOT slots and the scratches' cells. -/
theorem block_off (he : Entry c) (hS : 8 ≤ c.S) {L : List Region} {ls : List (List RHint × Nat)}
    (hrt : c.fr.RtNow σc L st.data) (hoff : EoPlanOff c X lines ls hp st.data.dmem) {b : Region}
    (hb : b ∈ L) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ σc.own q ∧ ¬ eoK.Stk (eoCtx c X) q ∧ ¬ X.Shared lines st.data.dmem q ∧ GotApart q 1 ∧
      ∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  have hh := hrt.heapish hb i hi
  have hs := hrt.safe hb hi
  refine ⟨hs.1, fun h ↦ he.ok.not_scratchRet_of_heapish hh (eo_stk he hS h),
    fun h ↦ hoff.heap _ h hh, fun l hl j hj hin ↦ hs.2 ⟨l, hl, j, hj, ?_⟩,
    fun j hj hin ↦ area_heapish he (hoff.cells j hj).1 hin hh⟩
  unfold InRange at hin
  bv_omega

/-! ## The head -/

/-- **What the job needs at the dispatch's head**, from `tlsC`. -/
theorem planHead_tls (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (hI : HeadInv eoK (eoCtx c X) σc lines st.data)
    (hrt : c.fr.RtNow σc (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl) st.data)
    (hH : EoHints c nc hs ctrl N hp) (hro : EoPlanRo c)
    (hoff : EoPlanOff c X lines (eoLists nc hs) hp st.data.dmem) :
    PlanHead eoK (eoCtx c X) σc lines (HintNames c.m0.dmem (eoLists nc hs) hp) (eoPlan c g hs.length)
      (eoLists nc hs) hp (eoTasks hs) st.data := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hl := he2.hLt
  have hS : 8 ≤ c.S := hI.fr.S8
  have hlen : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  have hla := hrt.at'.2.1
  -- areas: as at the entry, off the kit's stack, none of the runtime's
  have hsame : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → ∀ i < n,
      st.data.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun ha _ hi ↦ area_same he (more := []) rfl rfl hA ha hi
  have hsameQ : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, c.fr.Area a n → InRange a n q →
      st.data.dmem.get? q = c.m0.dmem.get? q := fun ha hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact hsame ha i hi
  have hown : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, c.fr.Area a n → InRange a n q →
      ¬ σc.own q := fun ha hq h ↦ area_heapish he ha hq (hrt.own _ h)
  -- the hints read at the head are those at the entry
  have hhp : ∀ i (hi : i < (eoLists nc hs).length) q, InRange (hp i)
      (40 * (eoLists nc hs)[i].1.length) q → st.data.dmem.get? q = c.m0.dmem.get? q :=
    fun i hi q hq ↦ hsameQ (hH.area i hi (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _))) hq
  have hnm : ∀ q, HintNames st.data.dmem (eoLists nc hs) hp q →
      HintNames c.m0.dmem (eoLists nc hs) hp q := fun q hq ↦ hq.of_agree hhp
  have hrd : ∀ q, HintReads st.data.dmem (eoLists nc hs) hp q →
      HintReads c.m0.dmem (eoLists nc hs) hp q := fun q hq ↦ hq.imp_right (hnm q)
  have hroA : ∀ q, HintReads c.m0.dmem (eoLists nc hs) hp q ∨ InRegions planConstRegions q →
      ∃ a n, c.fr.Area a n ∧ InRange a n q := by
    rintro q (hq | ⟨r, hr, hq⟩)
    · exact hintReads_area hH hq
    · exact ⟨_, _, hro.area r hr, hq⟩
  have hroOff : ∀ q, HintReads c.m0.dmem (eoLists nc hs) hp q ∨ InRegions planConstRegions q →
      ¬ σc.own q ∧ ¬ eoK.Stk (eoCtx c X) q ∧ ¬ X.Shared lines st.data.dmem q ∧ GotApart q 1 ∧
        ∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q := fun q hq ↦ by
    obtain ⟨a, n, ha, hin⟩ := hroA q hq
    exact ⟨hown ha hin, fun h ↦ area_stk he ha hin (eo_stk he hS h), hoff.ro q hq⟩
  -- the lists' bytes are the events' block's
  have hev : ∀ q, InRange (g 34) (32 * hs.length) q →
      (g 34, 32 * hs.length) ∈ chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl := fun q hq ↦
    mem_evBlk fun h0 ↦ by
      rw [h0] at hq
      exact absurd hq (Nat.not_lt_zero _)
  refine ⟨by unfold eoTasks; omega, ?_, fun w hw ↦ ?_, ⟨hlen.symm, ?_, ?_, fun i hi ↦ ?_⟩, hH.count,
    planConsts_of_agree hro.consts fun q hq ↦ ?_, hro.disj, ?_, ?_, hnm, ?_, ?_, fun i hi q hq ↦
      ⟨fun h ↦ area_stk he (hoff.cells i hi).1 hq (eo_stk he hS h), (hoff.cells i hi).2 q hq⟩⟩
  · show (hs.length + 1023) / 1024 ≤ (hs.length + 2 ^ 10 - 1) / 2 ^ 10
    omega
  · -- the captures' words
    obtain ⟨o, h1, h2, h3, h4⟩ := eoPlan_words he2 hA w hw
    have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
    have hbn : c.fr.base = (eoCtx c X).base + BitVec.ofNat 64 8 :=
      (BitVec.sub_add_cancel _ _).symm
    refine ⟨h4, ?_, fun i hi ↦ ?_⟩
    · unfold NoWrap at hfn ⊢
      change c.fr.base.toNat + 2904 ≤ _ at hfn
      rw [h3, toNat_add_ofNat _ _ (by omega)]
      omega
    · have e1 : w.1 + BitVec.ofNat 64 i = (eoCtx c X).base + BitVec.ofNat 64 (8 + o + i) := by
        rw [h3, hbn, add_add_ofNat, add_add_ofNat, Nat.add_assoc 8 o i]
      rw [e1]
      exact ⟨DispKit.inRange_of_lt _ (by show 8 + o + i < 2912; omega),
        eo_frame_free hI (by omega) (by omega)⟩
  · -- the lists do not wrap around
    by_cases h0 : hs.length = 0
    · show NoWrap (g 34) (32 * hs.length)
      unfold NoWrap
      have := (g 34).isLt
      omega
    · exact (hla.2.2 _ ((hrt.live _).2 (.inl (mem_evBlk h0)))).2.1
  · -- the lists' pointer is not null
    by_cases h0 : hs.length = 0
    · rcases hP.cap with ⟨-, h34, -⟩ | ⟨hne, -⟩
      · show g 34 ≠ 0#64
        rw [h34]
        decide
      · exact absurd (List.length_eq_zero_iff.mp h0) hne
    · exact (hla.2.2 _ ((hrt.live _).2 (.inl (mem_evBlk h0)))).2.2.1
  · -- list `i`
    have hi' : i < hs.length := hlen ▸ hi
    have hli : (eoLists nc hs)[i].1.length = hs[i].2.length := by
      have h := hmFold_get (nc := nc) (hs := hs) (Nat.le_refl _) hi'
      have h2 := (List.getElem?_eq_some_iff.mp h).2
      exact congrArg (fun x : List RHint × Nat ↦ x.1.length) h2
    obtain ⟨hb, -⟩ := hP.ev i hi'
    refine ⟨wordAt_move (hH.ptr i hi') fun j hj ↦ ?_, hH.nz i hi', ?_, hH.noWrap i hi,
      fun j hj ↦ ?_⟩
    · show st.data.dmem.get? (g 34 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) = _
      rw [add_add_ofNat, hb j (by omega), add_add_ofNat]
    · rw [hli]
      refine wordAt_move (he2.bkt i hi').2.2.2.2.2 fun j hj ↦ ?_
      show st.data.dmem.get? (g 34 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 8 +
        BitVec.ofNat 64 j) = _
      rw [add_add_ofNat (g 34), add_add_ofNat, Nat.add_assoc, hb (8 + j) (by omega), add_add_ofNat,
        ← Nat.add_assoc]
      rfl
    · obtain ⟨ht, hnm⟩ := hH.hint i hi j hj
      have hby : ∀ o < 40, st.data.dmem.get? (hp i + BitVec.ofNat 64 (40 * j + o)) =
          c.m0.dmem.get? (hp i + BitVec.ofNat 64 (40 * j + o)) := fun o ho ↦
        hsame (hH.area i hi (by omega)) _ (by omega)
      refine ⟨ht.of_agree fun x hx ↦ ?_, fun s hs' ↦ ?_⟩
      · rw [add_add_ofNat]
        exact hby x (by omega)
      · obtain ⟨p, hp0, hp8, hbs, hnw⟩ := hnm s hs'
        refine ⟨p, hp0.of_agree fun x hx ↦ ?_, hp8.of_agree fun x hx ↦ ?_,
          ProverX64V3Clmul.Runtime.BytesAt.of_same hbs fun x hx ↦
            hsame (hH.names i hi j hj s hs' p hp0 (by rw [← utf8_length]; omega)) x
              (by rw [← utf8_length]; exact hx), hnw⟩
        · rw [add_add_ofNat _ (40 * j) 24, add_add_ofNat, Nat.add_assoc]
          exact hby (24 + x) (by omega)
        · rw [add_add_ofNat _ (40 * j) 24, add_add_ofNat _ (40 * j + 24) 8, add_add_ofNat,
            Nat.add_assoc (40 * j + 24), Nat.add_assoc (40 * j)]
          exact hby (24 + (8 + x)) (by omega)
  · -- the constants
    obtain ⟨r, hr, hq⟩ := hq
    exact hsameQ (hro.area r hr) hq
  · -- the slots
    rw [eo_slot0]
    by_cases h0 : eoTasks hs = 0
    · rw [h0]
      refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_, fun l _ i _ h ↦
        absurd h (Nat.not_lt_zero _)⟩
      unfold NoWrap
      have := (g 48).isLt
      omega
    · have hb := (hrt.live _).2 (.inl (mem_chBlk (g := g) (L := evBlk hs.length g) (L' := bl) h0))
      exact ⟨(hla.2.2 _ hb).1, (hla.2.2 _ hb).2.1, hrt.at'.2.2.2.1 _ hb⟩
  · -- what the closure reads is data memory
    intro q hq
    rcases planReads_iff.1 hq with hq | hq
    · exact hrt.mapped (hev q hq) hq
    · obtain ⟨a, n, ha, hin⟩ := hintReads_area hH (hrd q hq)
      exact hA.kept q (ha.1.isSome_of_inRange hin)
  · rintro q (hq | hq | hq)
    · obtain ⟨hb, hin⟩ := eo_slot_block hq
      exact block_off he hS hrt hoff hb hin
    · rcases planReads_iff.1 hq with hq | hq
      · exact block_off he hS hrt hoff (hev q hq) hq
      · exact hroOff q (.inl (hrd q hq))
    · exact hroOff q (.inr hq)
  · intro q hq
    obtain ⟨hb, hin⟩ := eo_slot_block (L := evBlk hs.length g) (L' := bl) hq
    have hheap := eo_slots_heap hrt q hq
    refine ⟨?_, fun h ↦ ?_⟩
    · intro h
      rcases planReads_iff.1 h with h | h
      · refine live_not_both hla ((hrt.live _).2 (.inl hb)) ((hrt.live _).2 (.inl (hev q h)))
          (fun e ↦ ?_) hin h
        have e2 : 56 * eoTasks hs = 32 * hs.length := congrArg Prod.snd e
        have h0 : 0 < hs.length := Nat.pos_of_ne_zero fun h0 ↦ by
          have h' : InRange (g 34) (32 * hs.length) q := h
          rw [h0] at h'
          exact absurd h' (Nat.not_lt_zero _)
        unfold eoTasks at e2
        omega
      · obtain ⟨a, n, ha, hin'⟩ := hintReads_area hH (hrd q h)
        exact area_heapish he ha hin' hheap
    · obtain ⟨a, n, ha, hin'⟩ := hroA q (.inr h)
      exact area_heapish he ha hin' hheap

/-! ## The dispatch -/

omit [Host] in
/-- The closure's environment is the kit's job's. -/
theorem eoPlan_env (c : Call) (X : DispPool) (g : Nat → BitVec 64) (h : Nat) :
    eoK.e (eoCtx c X) = (eoPlan c g h).env := by
  show c.fr.base - 8#64 + 608#64 = c.fr.base + 600#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- **`Plan::new`'s dispatch from `tlsC`** (`ExecOnce.eo_disp` with its drain set discharged): a stop,
or the dispatch's end (381) with every task's slot its part (`PlanVal`), the parts' blocks handed out;
under the claims' contract (`hcl`), `drain`'s (`hdr`, open) and the runtime's (`hC`). -/
theorem eo_disp_plan (hpl : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hit : TlsIt X tb) {Sd Si Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S)
    (hSw : Sw + 8 ≤ c.S) {tb0 cell0 : BitVec 64} {off0 : Nat} (hC : Contracts c.rt Sw tb0 cell0 off0)
    (hcl : PlanClaimSpec c.rt Si) (hdr : PlanDrainSpec c.rt Sd X.T X.tbs X.off X.cell)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (hrt : c.fr.RtNow σc (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl) st.data)
    (hI : HeadInv eoK (eoCtx c X) σc lines st.data) (hH : EoHints c nc hs ctrl N hp)
    (hro : EoPlanRo c) (hoff : EoPlanOff c X lines (eoLists nc hs) hp st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ σ' lines',
      AtDoneK eoK k (eoCtx c X) σc lines ((eoPlan c g hs.length).Slots 0 (eoTasks hs))
        (PlanVal (HintNames c.m0.dmem (eoLists nc hs) hp) (eoPlan c g hs.length) (eoLists nc hs)
          (eoTasks hs)) st.data σ' lines' st') st := by
  have hh := planHead_tls he he2 hA hI hrt hH hro hoff
  have henv := eoPlan_env c X g hs.length
  refine eo_disp hpl he2 hit hSd hSi hSw (futexWake_of_contracts hC)
    (PreD := fun σ lines m ↦ PlanDrainIn c.rt Sd X.T X.tbs X.off X.cell (HintNames c.m0.dmem (eoLists nc hs) hp)
      (eoPlan c g hs.length) (eoLists nc hs) hp (eoTasks hs) σ lines m)
    (PreI := fun σ lines m ↦ PlanMem c.rt Si X.T X.tbs X.off (HintNames c.m0.dmem (eoLists nc hs) hp)
      (eoPlan c g hs.length) (eoLists nc hs) hp (eoTasks hs) σ lines m) hA hI
    (fun q hq ↦ ⟨(hh.off q (.inl hq)).2.1, (hh.off q (.inl hq)).2.2.1⟩)
    (hdr σc lines _ (eoPlan c g hs.length) (eoLists nc hs) hp (eoTasks hs) X.w0
      (eoK.job (eoCtx c X) (eoTasks hs)) henv rfl rfl)
    (fun st' hD ↦ hh.drainIn hI hSd hD) (plan_tramp hcl σc lines henv)
    (fun st' hT ↦ hh.mem hI hT.keep hT.rsp hSi) fun h0 ↦ ?_
  have h0' : eoTasks hs = 0 := h0
  rw [h0']
  exact planVal_empty _

/-- **`Plan::new`'s dispatch from `tlsC`**, the kit's facts there from `EoPoolSiteRt`: as
`eo_disp_plan`, with what `eo_backW` takes of the runtime's state and the output's bytes. -/
theorem eo_disp_site (hpl : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hit : TlsIt X tb) {Sd Si Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S)
    (hSw : Sw + 8 ≤ c.S) {tb0 cell0 : BitVec 64} {off0 : Nat} (hC : Contracts c.rt Sw tb0 cell0 off0)
    (hcl : PlanClaimSpec c.rt Si) (hdr : PlanDrainSpec c.rt Sd X.T X.tbs X.off X.cell)
    (hH : EoHints c nc hs ctrl N hp) (hro : EoPlanRo c)
    (hsite : EoPoolSiteRt k c X nc hs ctrl N tb hp)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    ∃ σc lines bl, TabBlk nc g bl ∧
      c.fr.RtNow σc (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl) st.data ∧
      HeadInv eoK (eoCtx c X) σc lines st.data ∧ EoRtOwn c σc ∧
      EoBfHeap c ((eoPlan c g hs.length).Slots 0 (eoTasks hs)) ∧
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ σ' lines',
        AtDoneK eoK k (eoCtx c X) σc lines ((eoPlan c g hs.length).Slots 0 (eoTasks hs))
          (PlanVal (HintNames c.m0.dmem (eoLists nc hs) hp) (eoPlan c g hs.length) (eoLists nc hs)
          (eoTasks hs)) st.data σ' lines' st') st := by
  obtain ⟨σc, bl, hrt, hT⟩ := (show PTls c nc hs ctrl N tb g st.data from hA.p).rt
  obtain ⟨lines, hI, hoff⟩ := hsite g st σc bl hA hrt
  exact ⟨σc, lines, bl, hT, hrt, hI, eo_rtOwn hrt, eo_slots_heap hrt,
    eo_disp_plan hpl he he2 hit hSd hSi hSw hC hcl hdr hA hrt hI hH hro hoff⟩

#guard_axioms eo_disp_site

end

end ProverX64V3Clmul.Pool.PlanJob
