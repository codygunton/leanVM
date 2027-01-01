module

public import ProverX64V3Clmul.Execute.ExecOnce.PostKit
public import ProverX64V3Clmul.Execute.ExecOnce.Steps1
public import ProverX64V3Clmul.Execute.ExecOnce.Walks8
public import ProverX64V3Clmul.Execute.Ends.Basic
public import Elf.X64.Sym.Cfg.RtPost
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the drops after the run, one step

After `segments::run` or `walk::<Mem>` the function gives back the blocks they returned, one `free` or drop
glue at a time. Those blocks may lie in memory the entry held: the run may free the `Vec<Lanes>`' buffer of
the entry and hand its bytes out again. So the cuts here take a set `X` of such bytes: their outer memory is the
frame's (`Fr.Out`) or `X`, what the C library may have unmapped is the runtime's or `X`'s (`relX`), and the runtime's
memory and the blocks are heap at the entry or `X` (`RtX`). A set `R` of data bytes at the entry the drops read
besides (the static empty group of an empty links' table) stays as it is.

- `XOff`: `X` is off the call's stack, the result and the `Vec`, `R` data memory off the stack, `X` and the heap;
- `RtX`: the runtime with the function's blocks `bl` and the others `Lr`;
- `PG`: a cut's facts: DF clear, the runtime, the ghosts below 233 as `g0`, the bytes of `K` and of the blocks `bl` as in
  `d1`; `PX`: with `K` the bytes the function still needs among the drops (`KeptB`: its frame above the return address of a
  call, the result, the `Vec`, `R`);
- `edge_X`, `call_X`: a leaf to the next cut, and a call that gives back the blocks `fb` of `fb ++ bl'`, with new ghosts from
  233 on and a window (region 12) into a block (`fresh_X`); `drop_edge`, `drop_call`: without them.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr inRange_addr)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)

@[expose] public section

/-- What the function may have released once the run has returned: the runtime's memory at the entry, and `X`. -/
abbrev relX (c : Call) (X : BitVec 64 → Prop) : Option (BitVec 64 → Prop) := rtRel fun a ↦ c.fr.σ.own a ∨ X a

/-- At cut `B` with facts `P`, ghosts `g`, the outer memory `Fr.Out` or `X`. -/
abbrev AtX [Host] (k : Nat) (c : Call) (X : BitVec 64 → Prop) (B : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize (fun a ↦ c.fr.Out a ∨ X a) (heap c) B P g st (relX c X)

/-- The set `X` is off the call's stack, the result and the `Vec`; each byte of `R` is data memory at the
entry, off the call's stack and the result, neither heap nor of `X`. -/
structure XOff (c : Call) (X R : BitVec 64 → Prop) : Prop where
  stack : ∀ a, X a → ¬scratchRet c.m0 (c.S + frameSize) a
  res : ∀ a, X a → ¬InRange c.res 296 a
  vec : ∀ a, X a → ¬InRange c.vec 24 a
  read : ∀ a, R a → (c.m0.dmem.get? a).isSome ∧ ¬scratchRet c.m0 (c.S + frameSize) a ∧
    ¬(c.fr.Heapish a ∨ X a)
  readRes : ∀ a, R a → ¬InRange c.res 296 a

/-- **What is beside the function's blocks after the run**: the runtime `rt`, whose invariant may say more than that of the walk before, and the
other live blocks `bl`. -/
structure Others where
  rt : Runtime
  bl : List Region

/-- **The runtime at `σ'` in `d`**: its memory heap at the entry or `X`, its live blocks the function's `bl` and
the others `Lr`, each of `bl` once, made of bytes heap at the entry or `X`; the hole left alone, the threads the same. -/
structure RtX [Kraken.Labels] (c : Call) (X : BitVec 64 → Prop) (Lr : Others) (σ' : RtState)
    (bl : List Region) (d : MachineData) : Prop where
  at' : RtAt Lr.rt σ' d.dmem
  own : ∀ p, σ'.own p → c.fr.Heapish p ∨ X p
  live : ∀ b, b ∈ σ'.live ↔ b ∈ bl ∨ b ∈ Lr.bl
  sep : ∀ b ∈ bl, b ∉ Lr.bl
  nodup : bl.Nodup
  src : ∀ b ∈ bl, ∀ i < b.2, c.fr.Heapish (b.1 + BitVec.ofNat 64 i) ∨ X (b.1 + BitVec.ofNat 64 i)
  hole : HoleKept c.m0 d
  threads : SameThreads c.σ σ'

/-- **The bytes the function still needs**: its frame above a call's return address, the result, the
`Vec`, those of `R`. -/
def KeptB (c : Call) (R : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  InRange (c.fr.base + BitVec.ofNat 64 8) frameSize a ∨ InRange c.res 296 a ∨ InRange c.vec 24 a ∨ R a

/-- **A cut's facts after the run**: the blocks `bl` the function has, the ghosts below 233 as `g0`, the bytes of `K` and
of `bl` as in `d1`. -/
structure PG [Kraken.Labels] (c : Call) (X : BitVec 64 → Prop) (Lr : Others) (K : BitVec 64 → Prop)
    (g0 : Nat → BitVec 64) (d1 : MachineData) (bl : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : ∃ σ', RtX c X Lr σ' bl d
  ghosts : ∀ j < 233, g j = g0 j
  same : ∀ a, K a ∨ InRegions bl a → d.dmem.get? a = d1.dmem.get? a

/-- **A cut's facts** among the drops: `bl` the blocks still to give back. -/
abbrev PX [Kraken.Labels] (c : Call) (X R : BitVec 64 → Prop) (Lr : Others) (g0 : Nat → BitVec 64)
    (d1 : MachineData) (bl : List Region) : (Nat → BitVec 64) → MachineData → Prop :=
  PG c X Lr (KeptB c R) g0 d1 bl

/-- **A cut after the run**: `rs2`'s regions, then `more` (windows, born), `rs2`'s labels, the return's dirty ranges, the
frame's alignment among the bounds. -/
structure CutX (A : Cut2) (more : List (Nat × Nat)) : Prop where
  rs : A.rs = rs2 ++ more
  labels : A.labels = labels2
  born : ∀ r ∈ A.born, 12 ≤ r
  dirty : A.dirty = retD
  bounds : ∀ q ∈ frameAl, q ∈ A.bounds

/-- A cut the drops leave from: `rs2`'s regions and labels, no region born, the return's dirty ranges. -/
structure DropA (A : Cut2) : Prop where
  rs : A.rs = rs2
  labels : A.labels = labels2
  born : A.born = []
  dirty : A.dirty = retD
  bounds : A.bounds = frameAl

/-- A cut the drops reach: the regions `baseRs` first, at most `p`, the return's dirty ranges, no alias, and
the frame's alignment facts or none. -/
structure DropB (B : Cut2) (p : Nat) : Prop where
  rs : ∃ more, B.rs = baseRs ++ more
  len : B.rs.length ≤ p
  dirty : B.dirty = retD
  aliases : B.aliases = []
  bounds : B.bounds = [] ∨ B.bounds = frameAl ∧ B.rs = rs2

theorem DropA.cutX {A : Cut2} (h : DropA A) : CutX A [] :=
  ⟨by rw [h.rs, List.append_nil], h.labels, fun r hr ↦ (List.not_mem_nil (h.born ▸ hr)).elim, h.dirty,
    fun q hq ↦ by rw [h.bounds]; exact hq⟩

end

public section

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {bl : List Region}

/-! ## The bytes -/

/-- A byte heap at the entry or of `X` is off the call's stack. -/
theorem src_off_stack (he : Entry c) (hX : XOff c X R) {a : BitVec 64} (h : c.fr.Heapish a ∨ X a) :
    ¬scratchRet c.m0 (c.S + frameSize) a :=
  h.elim (fun h ↦ he.ok.not_scratchRet_of_heapish h) (hX.stack a)

/-- A byte of a call's return address below the frame is on the call's stack. -/
theorem slot_scratch (he : Entry c) {a : BitVec 64} (h : InRange c.fr.base 8 a) :
    scratchRet c.m0 (c.S + frameSize) a := by
  refine he.ok.frame_scratch ?_
  show InRange c.fr.base (frameSize + 8) a
  unfold InRange at h ⊢
  omega

/-- An area's byte is off a call's return address. -/
theorem area_off_slot (he : Entry c) {b : BitVec 64} {n i : Nat} (ha : c.fr.Area b n) (hi : i < n) :
    ¬InRange c.fr.base 8 (b + BitVec.ofNat 64 i) := fun hin ↦ by
  refine Apart.not_inRange (Apart.symm' (he.ok.area_frame ha)) (he.ok.clean_of_area ha).1
    he.ok.frame_clean.1 hi ?_
  show InRange c.fr.base (frameSize + 8) _
  unfold InRange at hin ⊢
  omega

/-- **A byte still needed** is data memory at the entry, no outer memory, off a call's return address, and
neither heap at the entry nor of `X`. -/
theorem keptB_facts (he : Entry c) (hX : XOff c X R) {a : BitVec 64} (h : KeptB c R a) :
    (c.m0.dmem.get? a).isSome ∧ ¬c.fr.Out a ∧ ¬InRange c.fr.base 8 a ∧ ¬(c.fr.Heapish a ∨ X a) := by
  have hfc : c.fr.Clean c.fr.base (frameSize + 8) := he.ok.frame_clean
  rcases h with h | h | h | h
  · obtain ⟨i, hi, rfl⟩ := inRange_addr h
    have hin : InRange c.fr.base (frameSize + 8) (c.fr.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Hints.inRange_off (show 8 + i < frameSize + 8 by omega)
    have hst := he.ok.frame_scratch hin
    rw [addr_add] at hst ⊢
    have hlt : 8 + i < frameSize + 8 := by omega
    refine ⟨hfc.2.1 _ hlt, hfc.2.2 _ hlt, fun hs ↦ ?_, fun hs ↦ hs.elim
      (fun hs ↦ Fr.heapish_not_clean hs hfc hlt rfl) fun hs ↦ hX.stack _ hs hst⟩
    have hfn := hfc.1
    have hF : frameSize = 2896 := rfl
    unfold NoWrap at hfn
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hs
    omega
  · obtain ⟨i, hi, rfl⟩ := inRange_addr h
    have hc := he.ok.clean_of_area he.res
    exact ⟨hc.2.1 i hi, hc.2.2 i hi, area_off_slot he he.res hi, fun hs ↦ hs.elim
      (fun hs ↦ Fr.heapish_not_clean hs hc hi rfl) fun hs ↦ hX.res _ hs h⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_addr h
    have hc := he.ok.clean_of_area he.vec
    exact ⟨hc.2.1 i hi, hc.2.2 i hi, area_off_slot he he.vec hi, fun hs ↦ hs.elim
      (fun hs ↦ Fr.heapish_not_clean hs hc hi rfl) fun hs ↦ hX.vec _ hs h⟩
  · obtain ⟨hm, hs, hn⟩ := hX.read a h
    refine ⟨hm, fun ho ↦ ?_, fun h8 ↦ hs (slot_scratch he h8), hn⟩
    rcases ho with ho | ho
    · exact hn (.inl (.inl ho))
    · refine hs ?_
      unfold InRange at ho
      unfold scratchRet InRange
      exact Nat.lt_of_lt_of_le ho (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-! ## The cuts -/

/-- **Every region of a cut past the run, but a window, is clean.** -/
theorem AtX.clean (he : Entry c) (hl : EoLabs c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs2 ++ more)
    (hlb : B.labels = labels2)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X B P g st) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr12 : r < 12) (hr : (B.envAt k g st.data).regions[r]? = some (b, n)) : c.fr.Clean b n := by
  have hb := Env.base_eq hr
  have hlab : ∀ (l : Label) (j : Nat), labels2.lookup l = some j →
      (B.envAt k g st.data).base j = (Kraken.label! l).toBitVec :=
    fun l j h ↦ hA.m.labels _ _ (by show B.labels.lookup _ = _; rw [hlb]; exact h)
  have hreg : (B.envAt k g st.data).regions[r]? = (rs2.map fun p ↦ (g p.1, p.2))[r]? := by
    show (B.regions g)[r]? = _
    rw [Cut.regions, hrs, List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hr12)]
  rw [hreg] at hr
  simp only [rs2, baseRs, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hr
  have hfx := hA.fixed
  match r, hr12, hr, hb with
  | 0, _, hr, _ =>
    cases hr; rw [show g 17 = c.fr.base from hfx.base_eq.trans rfl]; exact he.ok.frame_clean
  | 1, _, hr, _ => cases hr; rw [hfx.regs .rdi]; exact he.ok.clean_of_area he.res
  | 2, _, hr, _ => cases hr; rw [hfx.regs .rsi]; exact he.ok.clean_of_area he.prog
  | 3, _, hr, _ => cases hr; rw [hfx.regs .r8]; exact he.ok.clean_of_area he.pub
  | 4, _, hr, _ => cases hr; rw [hfx.regs .r9]; exact he.ok.clean_of_area he.vec
  | 5, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "malloc") 5 (by decide)]; exact he.ok.got_clean (by decide)
  | 6, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "calloc") 6 (by decide)]; exact he.ok.got_clean (by decide)
  | 7, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "free") 7 (by decide)]; exact he.ok.got_clean (by decide)
  | 8, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "memcpy") 8 (by decide)]; exact he.ok.got_clean (by decide)
  | 9, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "bcmp") 9 (by decide)]; exact he.ok.got_clean (by decide)
  | 10, _, hr, hb => cases hr; rw [← hb, hlab anon15 10 (by decide)]; exact he.ok.clean_of_area hl.table
  | 11, _, hr, hb => cases hr; rw [← hb, hlab lcpi0 11 (by decide)]; exact he.ok.clean_of_area hl.lcpi
  | _ + 12, h, _, _ => exact absurd h (by omega)

/-- **A region's byte is neither heap at the entry, nor of `X`, nor outer memory.** -/
theorem AtX.safe (he : Entry c) (hl : EoLabs c) {A : Cut2} {more : List (Nat × Nat)} (hT : CutX A more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A P g st) {r : Nat} {b : BitVec 64} {n : Nat} (hr12 : r < 12)
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬(c.fr.Heapish (b + BitVec.ofNat 64 i) ∨ X (b + BitVec.ofNat 64 i)) ∧
      ¬c.fr.Out (b + BitVec.ofNat 64 i) := by
  have hn : r ∉ A.born := fun h ↦ absurd (hT.born r h) (by omega)
  have ho := hA.outer r b n hr hn i hi
  have hcl := hA.clean he hl hT.rs hT.labels hr12 hr
  exact ⟨fun h ↦ h.elim (fun h ↦ Fr.heapish_not_clean h hcl hi rfl) fun h ↦ ho (.inr h),
    fun h ↦ ho (.inl h)⟩

/-- **A write range of a cut lies in the return's dirty ranges** of another, over the same ghosts. -/
theorem lim_ret {A B : Cut2} {mA mB : List (Nat × Nat)} (hA : A.rs = baseRs ++ mA)
    (hB : B.rs = baseRs ++ mB) {g g' : Nat → BitVec 64} (hg : ∀ q ∈ baseRs, g' q.1 = g q.1) {d d' : MachineData} {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ retD.any fun r ↦ r.1 == q.1 && decide (r.2.1 ≤ q.2.1) &&
      decide (q.2.2 ≤ r.2.2)) = true) {a : BitVec 64} (h : InLim (A.envAt k g d) L a) :
    InLim (B.envAt k g' d') retD a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨r, hr, ⟨e, h3⟩, h4⟩ := hq'
  have hlt : r.1 < baseRs.length := by
    simp only [retD, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  refine ⟨r, hr, b, sz, ?_, by omega, by omega⟩
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [← e, Cut.regions_get, hA, List.getElem?_append_left hlt] at hb'
  show (B.regions g')[r.1]? = _
  rw [Cut.regions_get, hB, List.getElem?_append_left hlt, ← hb', List.getElem?_eq_getElem hlt]
  simp only [Option.map_some, hg _ (List.getElem_mem hlt)]

/-- The bytes a drop's leaf writes: a return address below the frame. -/
theorem lim_slot (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (h17 : g 17 = c.fr.base) {d : MachineData} {a : BitVec 64}
    (h : InLim (A.envAt k g d) [(0, 0, 8)] a) : InRange c.fr.base 8 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq, h17] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  unfold NoWrap at hfn
  rw [inRange_iff (by omega)]
  dsimp only at h1 h2
  omega

/-! ## The runtime -/

omit [Host] in
/-- What is no data memory after the run and a drop was heap at the entry or `X`. -/
theorem src_of_none {d : DataMem} (hk : KeptRel (relX c X) c.m0.dmem d) {a : BitVec 64} (h : (d.get? a).isNone) :
    c.fr.Heapish a ∨ X a := by
  rcases hk.isNoneRt h with (h | h) | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

/-- The function's stack stays data memory. -/
theorem stack_mapped (he : Entry c) (hX : XOff c X R) {d : DataMem} (hk : KeptRel (relX c X) c.m0.dmem d)
    {a : BitVec 64} (h : scratchRet c.m0 (c.S + frameSize) a) : (d.get? a).isSome :=
  hk.getRt (fun ho ↦ ho.elim (he.ok.2.2.2.1 a h) fun hx ↦ hX.stack a hx h) (he.ok.1.2.2.isSome_of_inRange h)

/-- A block's byte is off a call's return address. -/
theorem RtX.off_slot (he : Entry c) (hX : XOff c X R) {σ' : RtState} {d : MachineData}
    (hrt : RtX c X Lr σ' bl d) {a : BitVec 64} (h : InRegions bl a) : ¬InRange c.fr.base 8 a := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := inRange_addr hin
  exact fun hs ↦ src_off_stack he hX (hrt.src b hb i hi) (slot_scratch he hs)

/-- **The runtime after a leaf** that writes the function's stack and the result only. -/
theorem RtX.leaf (he : Entry c) (hX : XOff c X R) {σ' : RtState} {d d' : MachineData}
    (hrt : RtX c X Lr σ' bl d) (hk0 : KeptRel (relX c X) c.m0.dmem d.dmem) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → scratchRet c.m0 (c.S + frameSize) a ∨ InRange c.res 296 a) : RtX c X Lr σ' bl d' := by
  have h0 : Fr.RtNow ⟨Lr.rt, c.S, frameSize, σ', d⟩ σ' [] d :=
    ⟨hrt.at', fun _ h ↦ .inl h, fun _ ↦ ⟨.inr, fun h ↦ h.resolve_left List.not_mem_nil⟩,
      (fun _ h ↦ nomatch h), HoleKept.refl _, ⟨rfl, rfl⟩⟩
  have h1 := h0.keep hs hk (fun a ha ↦ ?_) fun a ha ↦ (hW a ha).elim (stack_mapped he hX hk0) fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr h
    have hc := he.ok.clean_of_area he.res
    exact hk0.getRt (fun ho ↦ ho.elim (fun ho ↦ hc.2.2 i hi (.inl ho)) fun hx ↦ hX.res _ hx h) (hc.2.1 i hi)
  · exact { at' := h1.at', own := hrt.own, live := hrt.live, sep := hrt.sep, nodup := hrt.nodup,
            src := hrt.src, hole := hrt.hole.trans h1.hole, threads := hrt.threads }
  · rcases hW a ha with hsc | h
    · refine ⟨fun ho ↦ src_off_stack he hX (hrt.own a ho) hsc, fun ⟨l, hl, i, hi, e⟩ ↦
        he.ok.2.2.2.2.2 l hl i hi ?_⟩
      rw [← e]
      exact hsc
    · obtain ⟨j, hj, rfl⟩ := inRange_addr h
      have hc := he.ok.clean_of_area he.res
      refine ⟨fun ho ↦ (hrt.own _ ho).elim (fun h' ↦ Fr.heapish_not_clean h' hc hj rfl) fun hx ↦ hX.res _ hx h,
        fun ⟨l, hl, i, hi, e⟩ ↦ he.resGot l hl i hi ?_⟩
      rw [← e]
      exact h

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem RtX.pre (he : Entry c) (hX : XOff c X R) {σ' : RtState} {d : MachineData}
    (hrt : RtX c X Lr σ' bl d) (hd : rspOf d = c.fr.base) (hk : KeptRel (relX c X) c.m0.dmem d.dmem) :
    RtPre Lr.rt c.S σ' d := by
  obtain ⟨h1, h2, h4, -⟩ := stack_facts he
  have hsb : c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) :=
    he.ok.base_sub
  refine ⟨⟨?_, ?_, fun i hi ↦ ?_⟩, hrt.at'.1, hrt.at'.2.1,
    fun p hp ho ↦ src_off_stack he hX (hrt.own p ho) (he.ok.scratch_sub hd hp), hrt.at'.2.2,
    fun l hl i hi h ↦ he.ok.2.2.2.2.2 l hl i hi (he.ok.scratch_sub hd h)⟩
  · rw [hd, h4]; omega
  · rw [hd, h4]; omega
  · rw [hd, hsb]
    exact stack_mapped he hX hk (ProverX64V3Clmul.Execute.SegWalk.inRange_of_lt _ (show i < c.S + frameSize + 8 by omega))

/-- A byte of a list of the function's blocks: heap at the entry or `X`. -/
theorem RtX.src_of {σ' : RtState} {d : MachineData} (hrt : RtX c X Lr σ' bl d) {fb : List Region}
    (hfb : ∀ b ∈ fb, b ∈ bl) {a : BitVec 64} (h : InBlocks fb a) : c.fr.Heapish a ∨ X a := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := inRange_addr hin
  exact hrt.src b (hfb b hb) i hi

/-- **After a call that gives back the blocks `fb`**: the runtime with the rest. -/
theorem RtX.gave {fb bl' : List Region} {σ' σ'' : RtState} {d1 d2 : MachineData}
    (hrt : RtX c X Lr σ' (fb ++ bl') d1) (hk : KeptRel (relX c X) c.m0.dmem d1.dmem)
    (hpost : RtPostRel Lr.rt c.S σ' σ'' (InBlocks fb) (InBlocks fb) d1 d2) (hlive : σ''.live = eraseAll fb σ'.live)
    (hh : HoleKept d1 d2) : RtX c X Lr σ'' bl' d2 := by
  have hin : ∀ b ∈ fb ++ bl', b ∈ σ'.live := fun b hb ↦ (hrt.live b).mpr (.inl hb)
  have hdj := List.disjoint_of_nodup_append hrt.nodup
  have hsep : ∀ b ∈ fb, b ∉ Lr.bl := fun b hb ↦ hrt.sep b (List.mem_append_left _ hb)
  refine
    { at' := hpost.rtAt
      own := fun q hq ↦ ?_
      live := fun b ↦ ?_
      sep := fun b hb ↦ hrt.sep b (List.mem_append_right _ hb)
      nodup := hrt.nodup.of_append_right
      src := fun b hb ↦ hrt.src b (List.mem_append_right _ hb)
      hole := hrt.hole.trans hh
      threads := hrt.threads.trans hpost.threads }
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact src_of_none hk h
    · exact hrt.src_of (fun b hb ↦ List.mem_append_left _ hb) h
  · rw [hlive, ProverX64V3Clmul.Execute.Ends.mem_eraseAll_iff hrt.at'.2.1.2.1
      fun x hx ↦ (hrt.at'.2.1.2.2 x (hin x (List.mem_append_left _ hx))).2.2.2.2.1, hrt.live,
      List.mem_append]
    constructor
    · rintro ⟨(h | h) | h, hn⟩
      · exact absurd h hn
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl (.inr h), fun hf ↦ hdj hf h⟩
      · exact ⟨.inr h, fun hf ↦ hsep b hf h⟩

/-- **The bytes still needed are off such a call's footprint**: `KeptB`'s and the other blocks'. -/
theorem RtX.gave_off (he : Entry c) (hX : XOff c X R) {fb bl' : List Region} {σ' : RtState}
    {d1 : MachineData} (hrt : RtX c X Lr σ' (fb ++ bl') d1) (hd : rspOf d1 = c.fr.base)
    (hk : KeptRel (relX c X) c.m0.dmem d1.dmem) {a : BitVec 64} (ha : KeptB c R a ∨ InRegions bl' a) :
    ¬(σ'.own a ∨ scratch d1 c.S a ∨ InBlocks fb a ∨ (d1.dmem.get? a).isNone) := fun h ↦ by
  rcases ha with ha | ⟨b, hb, hin⟩
  · obtain ⟨hmap, ho, -, hns⟩ := keptB_facts he hX ha
    rcases h with h | h | h | h
    · exact hns (hrt.own _ h)
    · exact ho (he.ok.scratch_out hd h)
    · exact hns (hrt.src_of (fun b hb ↦ List.mem_append_left _ hb) h)
    · exact hns (src_of_none hk h)
  · have hbl : b ∈ σ'.live := (hrt.live b).mpr (.inl (List.mem_append_right _ hb))
    obtain ⟨hmap, hnw, -⟩ := hrt.at'.2.1.2.2 b hbl
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    rcases h with h | h | ⟨b', hb', h⟩ | h
    · exact hrt.at'.2.1.1 b hbl i hi h
    · exact src_off_stack he hX (hrt.src b (List.mem_append_right _ hb) i hi)
        (he.ok.scratch_sub hd (scratchRet_of_scratch' h))
    · have hbl' : b' ∈ σ'.live := (hrt.live b').mpr (.inl (List.mem_append_left _ hb'))
      have hne : b ≠ b' := by
        rintro rfl
        exact List.disjoint_of_nodup_append hrt.nodup hb' hb
      exact Apart.not_inRange (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hrt.at'.2.1.2.1 hbl hbl' hne)
        hnw (hrt.at'.2.1.2.2 b' hbl').2.1 hi h
    · have hm := hmap i hi
      rw [Option.isNone_iff_eq_none.mp h] at hm
      exact absurd hm (by decide)

/-! ## The steps -/

/-- A list of new ghosts leaves those below 233. -/
theorem new_ghosts {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (233 ≤ q.1)) = true) (E : Env) {j : Nat}
    (hj : j < 233) : gOf σ E j = E.vars j :=
  gOf_below (fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)) hj

omit [Host] in
/-- The regions' ghosts lie below 233. -/
theorem rs2_lt : ∀ q ∈ rs2, q.1 < 233 := by decide

/-- **The facts after a leaf** that writes the frame and the result off `K`. -/
theorem PG.leaf (he : Entry c) (hX : XOff c X R) {K : BitVec 64 → Prop} {g0 g g' : Nat → BitVec 64} {d1 : MachineData}
    {A : Cut2} {st : MachineState} (hA : AtX k c X A (PG c X Lr K g0 d1 bl) g st) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {L : List (Nat × Nat × Nat)} (hW : writesWithin S L = true)
    (hL : ∀ a, InLim (A.envAt k g st.data) L a →
      (scratchRet c.m0 (c.S + frameSize) a ∨ InRange c.res 296 a) ∧ ¬K a)
    (hg : ∀ j < 233, g' j = g j) : PG c X Lr K g0 d1 bl g' d' := by
  have hP : PG c X Lr K g0 d1 bl g st.data := hA.p
  obtain ⟨σ', hrt⟩ := hP.rt
  have hs := hm.sameOutside_within hA.wf hW
  refine ⟨hm.df.trans hP.df, ⟨σ', hrt.leaf he hX hA.kept (hm.kept_ro hA.wf) hs fun a h ↦ (hL a h).1⟩,
    fun j hj ↦ (hg j hj).trans (hP.ghosts j hj), fun a ha ↦ (hs a fun h ↦ ?_).trans (hP.same a ha)⟩
  obtain ⟨h1, h2⟩ := hL a h
  rcases ha with ha | ⟨b, hb, hin⟩
  · exact h2 ha
  · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    have hsrc := hrt.src b hb i hi
    rcases h1 with h1 | h1
    · exact src_off_stack he hX hsrc h1
    · obtain ⟨j, hj, e⟩ := inRange_addr h1
      rcases hsrc with h' | h'
      · exact Fr.heapish_not_clean h' (he.ok.clean_of_area he.res) hj e
      · exact hX.res _ h' h1

/-- **A window into a block of the function's**, region 12, is fresh. -/
theorem fresh_X (he : Entry c) (hl : EoLabs c) {A B : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} (hA : AtX k c X A P g st)
    {w n : Nat} (hrsB : B.rs = rs2 ++ [(w, n)]) (hborn : B.born = [12]) (hg : ∀ j < 233, g' j = g j) (hn : 0 < n)
    {σ' : RtState} {d : MachineData} (hrt : RtX c X Lr σ' bl d) {Y : Region} (hY : Y ∈ bl) (hnw : NoWrap (g' w) n)
    (hin : ∀ i < n, InRange Y.1 Y.2 (g' w + BitVec.ofNat 64 i)) :
    Fresh2 c.m0 d (fun a ↦ c.fr.Out a ∨ X a) B g' 12 := by
  have hlen : ∀ r b sz, (B.regions g')[r]? = some (b, sz) → r < 13 := fun r b sz h ↦ by
    by_contra hc
    rw [Cut.regions_get, hrsB, List.getElem?_eq_none (show 13 ≤ r by omega)] at h
    cases h
  have hpos : ∀ q ∈ rs2, 0 < q.2 := by decide
  have hsrc : ∀ i < n, c.fr.Heapish (g' w + BitVec.ofNat 64 i) ∨ X (g' w + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain ⟨j, hj, e⟩ := inRange_addr (hin i hi)
    rw [e]
    exact hrt.src Y hY j hj
  intro r hr b sz hb
  obtain rfl : r = 12 := by have := hlen r b sz hb; omega
  have hb' : some (g' w, n) = some (b, sz) := by
    rw [← hb, Cut.regions_get, hrsB]
    rfl
  rw [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨fun i hi ↦ ?_, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_,
    fun h ↦ absurd (by rw [hborn]; exact List.mem_singleton_self _) h, fun _ i hi ↦ ?_⟩
  · exact (hrt.at'.2.1.2.2 Y ((hrt.live Y).mpr (.inl hY))).1.isSome_of_inRange (hin i hi)
  · have hr2 : r2 < rs2.length := by
      have := hlen r2 b2 n2 hb2
      show r2 < 12
      omega
    rw [Cut.regions_get, hrsB, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2] at hb2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
    rw [hg _ (rs2_lt _ (List.getElem_mem hr2))] at hb2
    have hA2 : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := by
      show (A.regions g)[r2]? = _
      rw [Cut.regions_get, hT.rs, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2]
      simp only [Option.map_some, hb2.1, hb2.2]
    refine apart_of_bytes hn (hb2.2 ▸ hpos _ (List.getElem_mem hr2)) fun i hi h ↦ ?_
    obtain ⟨j, hj, e⟩ := inRange_addr h
    have := (hA.safe he hl hT hr2 hA2 hi).1
    rw [e] at this
    exact this (hsrc j hj)
  · rcases hsrc i hi with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr h)

/-- The bounds at the next cut: the frame's alignment, and what else it asks. -/
theorem bounds_X {A B : Cut2} {mA mB : List (Nat × Nat)} (hT : CutX A mA) (hN : B.rs = rs2 ++ mB)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A P g st) (hg : ∀ j < 233, g' j = g j) (d : MachineData) :
    ∀ q ∈ frameAl, (q.1.eval (B.envAt k g' d)).toNat < q.2 :=
  frameAl_carry (A := A) (B := B) hT.rs hN (hg 17 (by decide)) (hg 156 (by decide))
    fun q hq ↦ hA.m.bounds q.1 q.2 (hT.bounds q hq)

/-- **A leaf to the next cut**, nothing given back: writes off `K` in the frame and the result, new ghosts `σ`. -/
theorem edge_X (he : Entry c) (hX : XOff c X R) {K : BitVec 64 → Prop} {g0 : Nat → BitVec 64} {d1 : MachineData}
    {A B : Cut2} {mA mB : List (Nat × Nat)} (hT : CutX A mA) (hN : CutX B mB) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (233 ≤ q.1)) = true) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtX k c X A (PG c X Lr K g0 d1 bl) g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σ A B 12 S limE = true) {L : List (Nat × Nat × Nat)}
    (hW : writesWithin S L = true)
    (hL : ∀ a, InLim (A.envAt k g st.data) L a →
      (scratchRet c.m0 (c.S + frameSize) a ∨ InRange c.res 296 a) ∧ ¬K a)
    (hfr : ∀ σ', RtX c X Lr σ' bl st'.data →
      Fresh2 c.m0 st'.data (fun a ↦ c.fr.Out a ∨ X a) B (gOf σ (A.envAt k g st.data)) 12)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, q ∈ frameAl ∨
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    AtX k c X B (PG c X Lr K g0 d1 bl) (gOf σ (A.envAt k g st.data)) st' := by
  have hg : ∀ j < 233, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦ new_ghosts hσ _ hj
  have hP := PG.leaf (g' := gOf σ (A.envAt k g st.data)) he hX hA hm hW hL hg
  obtain ⟨σ', hrt⟩ := hP.rt
  refine At2.next (H' := heap c) hA hm hpc hok (hfr σ' hrt) hal (fun q hq ↦ ?_) (fun a ha ↦ ?_) hP
  · exact (hbd q hq).elim (bounds_X hT hN.rs hA hg st'.data q) id
  · rw [hN.dirty]
    rw [hT.dirty] at ha
    exact ha.imp_left (lim_ret (mA := [(52, 32), (156, 16)] ++ mA) (mB := [(52, 32), (156, 16)] ++ mB)
      (hT.rs.trans (List.append_assoc _ _ _)) (hN.rs.trans (List.append_assoc _ _ _))
      (fun q hq ↦ hg _ (rs2_lt q (List.mem_append_left _ hq))) (by decide))

/-- RSP at a drop's call: the frame's base. -/
theorem drop_rsp {A : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtX k c X A P g st) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') (hrsp : S.reg .rsp = some (.ptr 0 0)) :
    rspOf d' = c.fr.base := by
  rw [show rspOf d' = _ from hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [(env_bases hT.rs g st.data).1, show g 17 = c.fr.base from hA.fixed.base_eq.trans rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- What a drop's leaf writes: a return address, none of the bytes still needed. -/
theorem slot_lim (he : Entry c) (hX : XOff c X R) {A : Cut2} {mA : List (Nat × Nat)} (hT : CutX A mA)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : AtX k c X A P g st)
    (a : BitVec 64) (h : InLim (A.envAt k g st.data) [(0, 0, 8)] a) :
    (scratchRet c.m0 (c.S + frameSize) a ∨ InRange c.res 296 a) ∧ ¬KeptB c R a := by
  have h8 := lim_slot he (more := [(52, 32), (156, 16)] ++ mA) (hT.rs.trans (List.append_assoc _ _ _))
    (hA.fixed.base_eq.trans rfl) h
  exact ⟨.inl (slot_scratch he h8), fun hk ↦ (keptB_facts he hX hk).2.2.1 h8⟩

/-- **A call that gives back the blocks `fb`** of `fb ++ bl'`, to the next cut, from the facts `hP1` at the call. `hcall`: the callee's contract at the
call, from the runtime's state there; `hwin`: a window lies in a block that stays. -/
theorem call_core (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) {g0 : Nat → BitVec 64}
    {d1 : MachineData} {A B : Cut2} {mA mB : List (Nat × Nat)} (hT : CutX A mA) (hB : B.rs = baseRs ++ mB) {p : Nat}
    (hlen : B.rs.length ≤ p) (hdB : B.dirty = retD) (haB : B.aliases = []) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (233 ≤ q.1)) = true) {fb bl' : List Region} {g : Nat → BitVec 64} {st st1 : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtX k c X A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B p S limE clim [] = true)
    (hP1 : PX c X R Lr g0 d1 (fb ++ bl') (gOf σ (A.envAt k g st.data)) st1.data)
    (hclim : (retD ++ limE ++ clim).all (fun q ↦ retD.any fun r ↦ r.1 == q.1 &&
      decide (r.2.1 ≤ q.2.1) && decide (q.2.2 ≤ r.2.2)) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hbd : ∀ d2, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) d2)).toNat < q.2)
    (hwin : ∀ r b n, 12 ≤ r → (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ j < n,
      InRegions bl' (b + BitVec.ofNat 64 j))
    (hcall : ∀ σ', RtX c X Lr σ' (fb ++ bl') st1.data → RtPre Lr.rt c.S σ' st1.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        Spec (Kraken.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ m', Qc st1.data m' → m'.df = false ∧
          HoleKept st1.data m' ∧ ∃ σ'', RtPostRel Lr.rt c.S σ' σ'' (InBlocks fb) (InBlocks fb) st1.data m' ∧
            σ''.live = eraseAll fb σ'.live) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtX k c X B (PX c X R Lr g0 d1 bl') (gOf σ (A.envAt k g st.data)) st') st1 := by
  have hgn : ∀ j < 233, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦ new_ghosts hσ _ hj
  obtain ⟨σ', hrt⟩ := hP1.rt
  have hrsp1 : rspOf st1.data = c.fr.base := drop_rsp hT hA hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkm : KeptRel (relX c X) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hfb : ∀ b ∈ fb, b ∈ fb ++ bl' := fun b hb ↦ List.mem_append_left _ hb
  obtain ⟨Pc, Qc, hspec, hPc, hQ⟩ := hcall σ' hrt (hrt.pre he hX hrsp1 hkm)
  have hg : ∀ d2, gC σ [] [] (A.envAt k g st.data) d2 = gOf σ (A.envAt k g st.data) := fun _ ↦ funext fun _ ↦ rfl
  refine (At2.call (B := B) (P' := PX c X R Lr g0 d1 bl') (H' := heap c) hA hm hpc hspec hPc hi (σ := σ)
    (res := []) (resM := []) (p := p) (lim := limE) (clim := clim) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data (InBlocks fb)) hok fun st2 hq ↦ ?_).mono fun st2 h ↦ by
      rwa [hg] at h
  obtain ⟨hdf2, hh2, σ'', hpost, hlive⟩ := hQ st2.data hq
  rw [hg]
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hr j hj h ↦ ?_,
      hpost.keepFree.map_rt (f := fun R a ↦ c.fr.rtFoot σ' st1.data (InBlocks fb) a ∧ (R a ∨ Unm c.m0 a)) fun a h ↦ ?_,
      hpost.1.1⟩, (fun x hx ↦ by cases hx), fresh2_none hlen,
    (fun q hq ↦ by rw [haB] at hq; cases hq), hbd st2.data, fun a ha ↦ ?_,
    hdf2, ⟨σ'', hrt.gave hkm hpost hlive hh2⟩, hP1.ghosts,
    fun a ha ↦ (hpost.2.2.2.1 a (hrt.gave_off he hX hrsp1 hkm ha)).trans (hP1.same a (ha.imp_right
      fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_right _ hb, hin⟩))⟩
  · have hsrc : c.fr.Heapish a ∨ X a → (c.fr.Out a ∨ X a) ∨ Unm c.m0 a := fun h ↦ by
      rcases h with (h | h) | h
      · exact .inl (.inl (.inl h))
      · exact .inr h
      · exact .inl (.inr h)
    rcases h with h | h | h | h
    · exact hsrc (hrt.own a h)
    · exact .inl (.inl (he.ok.scratch_out hrsp1 h))
    · exact hsrc (hrt.src_of hfb h)
    · exact hsrc (src_of_none hkm h)
  · by_cases hr12 : r < 12
    · obtain ⟨hs, ho⟩ := hA.safe he hl hT hr12 hr hj
      rcases h with h | h | h | h
      · exact hs (hrt.own _ h)
      · exact ho (he.ok.scratch_out hrsp1 h)
      · exact hs (hrt.src_of hfb h)
      · have hmp := hk1 _ (hA.wf.mapped r b n hr j hj)
        rw [Option.isNone_iff_eq_none.mp h] at hmp
        exact absurd hmp (by decide)
    · exact hrt.gave_off he hX hrsp1 hkm (.inr (hwin r b n (by omega) hr j hj)) h
  · have hs : c.fr.Heapish a ∨ X a := h.elim (hrt.own a) (hrt.src_of hfb)
    refine ⟨h.elim .inl fun h ↦ .inr (.inr (.inl h)), ?_⟩
    rcases hs with (h | h) | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rw [hdB]
    rw [hT.dirty] at ha
    exact (ha.imp_left (lim_ret (mA := [(52, 32), (156, 16)] ++ mA) (hT.rs.trans (List.append_assoc _ _ _)) hB
      (fun q hq ↦ hgn _ (rs2_lt q (List.mem_append_left _ hq))) hclim)).imp_right .inl

/-- `call_core` from a leaf that writes a return address only. -/
theorem call_X (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) {g0 : Nat → BitVec 64}
    {d1 : MachineData} {A B : Cut2} {mA mB : List (Nat × Nat)} (hT : CutX A mA) (hB : B.rs = baseRs ++ mB) {p : Nat}
    (hlen : B.rs.length ≤ p) (hdB : B.dirty = retD) (haB : B.aliases = []) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (233 ≤ q.1)) = true) {fb bl' : List Region} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtX k c X A (PX c X R Lr g0 d1 (fb ++ bl')) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B p S limE clim [] = true) (hW : writesWithin S [(0, 0, 8)] = true)
    (hclim : (retD ++ limE ++ clim).all (fun q ↦ retD.any fun r ↦ r.1 == q.1 &&
      decide (r.2.1 ≤ q.2.1) && decide (q.2.2 ≤ r.2.2)) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hbd : ∀ d2, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) d2)).toNat < q.2)
    (hwin : ∀ r b n, 12 ≤ r → (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ j < n,
      InRegions bl' (b + BitVec.ofNat 64 j))
    (hcall : ∀ σ', RtX c X Lr σ' (fb ++ bl') st1.data → RtPre Lr.rt c.S σ' st1.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        Spec (Kraken.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ m', Qc st1.data m' → m'.df = false ∧
          HoleKept st1.data m' ∧ ∃ σ'', RtPostRel Lr.rt c.S σ' σ'' (InBlocks fb) (InBlocks fb) st1.data m' ∧
            σ''.live = eraseAll fb σ'.live) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtX k c X B (PX c X R Lr g0 d1 bl') (gOf σ (A.envAt k g st.data)) st') st1 := by
  exact call_core he hl hX hT hB hlen hdB haB hσ hA hm hpc hi hok
    (PG.leaf he hX hA hm hW (slot_lim he hX hT hA) fun j hj ↦ new_ghosts hσ _ hj) hclim hrsp hbd hwin hcall

/-! ## The drops' steps -/

/-- The facts after a leaf that writes a return address only. -/
theorem PX.leaf (he : Entry c) (hX : XOff c X R) {g0 : Nat → BitVec 64} {d1 : MachineData} {A : Cut2}
    (hT : DropA A) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A (PX c X R Lr g0 d1 bl) g st) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') (hW : writesWithin S [(0, 0, 8)] = true) :
    PX c X R Lr g0 d1 bl g d' :=
  PG.leaf he hX hA hm hW (slot_lim he hX hT.cutX hA) fun _ _ ↦ rfl

/-- The frame's alignment facts at the next cut. -/
theorem drop_bounds {A B : Cut2} {p : Nat} (hT : DropA A) (hN : DropB B p)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A P g st) (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := fun q hq ↦ by
  rcases hN.bounds with h | ⟨h, hrs⟩
  · rw [h] at hq
    cases hq
  · rw [h] at hq
    exact bounds_X (mB := []) hT.cutX (by rw [hrs, List.append_nil]) hA (fun _ _ ↦ rfl) d q hq

/-- **A leaf to the next cut**, nothing given back. -/
theorem drop_edge (he : Entry c) (hX : XOff c X R) {g0 : Nat → BitVec 64} {d1 : MachineData}
    {A B : Cut2} {p : Nat} (hT : DropA A) (hN : DropB B p) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtX k c X A (PX c X R Lr g0 d1 bl) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [] A B p S limE = true) (hW : writesWithin S [(0, 0, 8)] = true) :
    AtX k c X B (PX c X R Lr g0 d1 bl) g st' := by
  have hg : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ rfl
  obtain ⟨mB, hB⟩ := hN.rs
  have hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ limE) a ∨ heap c g a →
      InLim (B.envAt k g st'.data) B.dirty a ∨ heap c g a := fun a ha ↦ by
    rw [hN.dirty]
    rw [hT.dirty] at ha
    exact ha.imp_left (lim_ret (mA := [(52, 32), (156, 16)]) hT.rs hB (fun _ _ ↦ rfl) (by decide))
  have h := At2.next (H' := heap c) (P' := PX c X R Lr g0 d1 bl) hA hm hpc hok (fresh2_none hN.len)
    (fun q hq ↦ by rw [hN.aliases] at hq; cases hq)
    (by rw [hg]; exact drop_bounds hT hN hA st'.data) (by rw [hg]; exact hcov)
    (by rw [hg]; exact PX.leaf he hX hT hA hm hW)
  rwa [hg] at h

/-- **A call that gives back the blocks `fb`** of `fb ++ bl'`, to the next cut, no window and no new ghost. -/
theorem drop_call (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) {g0 : Nat → BitVec 64}
    {d1 : MachineData} {A B : Cut2} {p : Nat} (hT : DropA A) (hN : DropB B p) {fb bl' : List Region}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtX k c X A (PX c X R Lr g0 d1 (fb ++ bl')) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p S limE clim [] = true) (hW : writesWithin S [(0, 0, 8)] = true)
    (hclim : (retD ++ limE ++ clim).all (fun q ↦ retD.any fun r ↦ r.1 == q.1 &&
      decide (r.2.1 ≤ q.2.1) && decide (q.2.2 ≤ r.2.2)) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hcall : ∀ σ', RtX c X Lr σ' (fb ++ bl') st1.data → RtPre Lr.rt c.S σ' st1.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        Spec (Kraken.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ m', Qc st1.data m' → m'.df = false ∧
          HoleKept st1.data m' ∧ ∃ σ'', RtPostRel Lr.rt c.S σ' σ'' (InBlocks fb) (InBlocks fb) st1.data m' ∧
            σ''.live = eraseAll fb σ'.live) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X B (PX c X R Lr g0 d1 bl') g st') st1 := by
  have hg : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ rfl
  obtain ⟨mB, hB⟩ := hN.rs
  have h := call_X he hl hX hT.cutX hB hN.len hN.dirty hN.aliases (σ := []) rfl hA hm hpc hi hok hW hclim hrsp
    (by rw [hg]; exact drop_bounds hT hN hA) (fun r b n hr hb ↦ absurd hb (by
      show ¬(A.regions g)[r]? = some (b, n)
      rw [Cut.regions_get, hT.rs, List.getElem?_eq_none (show rs2.length ≤ r from hr)]
      simp)) hcall
  rwa [hg] at h

#guard_axioms edge_X
#guard_axioms drop_edge
#guard_axioms drop_call

end

end ProverX64V3Clmul.Execute.ExecOnce
