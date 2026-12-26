module

public import ProverX64V3Clmul.Execute.ExecOnce.EnvStep
public import ProverX64V3Clmul.Execute.ExecOnce.Callees
public import ProverX64V3Clmul.Execute.ExecOnce.Walks8
public import ProverX64V3Clmul.Execute.Ends.Basic
import Elf.X64.Sym.Cfg.RtPost

/-!
# `execute_once` (x86-64): the drops after the run, one step

After `segments::run` or `walk::<Mem>` the function gives back the blocks they returned, one `free` or drop
glue at a time. Those blocks may lie in memory the entry held: the run may free the `Vec<Lanes>`' buffer of
the entry and hand its bytes out again, and it writes `TABLE` and the pool's memory. So the cuts here take a set
`X` of such bytes: their outer memory is the frame's (`Fr.Out`) or `X` (`AtX`), and the runtime's memory and the
blocks are heap at the entry or `X` (`RtX`). A set `R` of data bytes at the entry the drops read besides (the static
empty group of an empty links' table) stays as it is.

- `XOff`: `X` is off the call's stack, the result and the `Vec`, `R` data memory off the stack, `X` and the heap;
- `RtX`: the runtime with the function's blocks `bl` and the others `Lr`;
- `PX`: a cut's facts: DF clear, the runtime, the ghosts `g0`, and the bytes the function still needs (`KeptB`:
  its frame above the return address of a call, the result, the `Vec`, `R`; the blocks `bl`) as in `d1`;
- `drop_edge`, `drop_call`: a leaf to the next cut, and a call that gives back the blocks `fb` of `fb ++ bl'`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr inRange_addr)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)

@[expose] public section

/-- At cut `B` with facts `P`, ghosts `g`, the outer memory `Fr.Out` or `X`. -/
abbrev AtX [Host] (k : Nat) (c : Call) (X : BitVec 64 → Prop) (B : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize (fun a ↦ c.fr.Out a ∨ X a) (heap c) B P g st

/-- The set `X` is off the call's stack, the result and the `Vec`; each byte of `R` is data memory at the
entry, off the call's stack, neither heap nor of `X`. -/
structure XOff (c : Call) (X R : BitVec 64 → Prop) : Prop where
  stack : ∀ a, X a → ¬scratchRet c.m0 (c.S + frameSize) a
  res : ∀ a, X a → ¬InRange c.res 296 a
  vec : ∀ a, X a → ¬InRange c.vec 24 a
  read : ∀ a, R a → (c.m0.dmem.get? a).isSome ∧ ¬scratchRet c.m0 (c.S + frameSize) a ∧
    ¬(c.fr.Heapish a ∨ X a)

/-- **The runtime at `σ'` in `d`**: its memory heap at the entry or `X`, its live blocks the function's `bl` and
the others `Lr`, each of `bl` once, made of bytes heap at the entry or `X`; the hole left alone. -/
structure RtX [Kraken.Labels] (c : Call) (X : BitVec 64 → Prop) (Lr : List Region) (σ' : RtState)
    (bl : List Region) (d : MachineData) : Prop where
  at' : RtAt c.rt σ' d.dmem
  own : ∀ p, σ'.own p → c.fr.Heapish p ∨ X p
  live : ∀ b, b ∈ σ'.live ↔ b ∈ bl ∨ b ∈ Lr
  sep : ∀ b ∈ bl, b ∉ Lr
  nodup : bl.Nodup
  src : ∀ b ∈ bl, ∀ i < b.2, c.fr.Heapish (b.1 + BitVec.ofNat 64 i) ∨ X (b.1 + BitVec.ofNat 64 i)
  hole : HoleKept c.m0 d

/-- **The bytes the function still needs**: its frame above a call's return address, the result, the
`Vec`, those of `R`. -/
def KeptB (c : Call) (R : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  InRange (c.fr.base + BitVec.ofNat 64 8) frameSize a ∨ InRange c.res 296 a ∨ InRange c.vec 24 a ∨ R a

/-- **A cut's facts** among the drops: the blocks `bl` still to give back, the ghosts `g0`, the bytes of
`KeptB` and of `bl` as in `d1`. -/
structure PX [Kraken.Labels] (c : Call) (X R : BitVec 64 → Prop) (Lr : List Region) (g0 : Nat → BitVec 64)
    (d1 : MachineData) (bl : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : ∃ σ', RtX c X Lr σ' bl d
  ghosts : ∀ j, g j = g0 j
  same : ∀ a, KeptB c R a ∨ InRegions bl a → d.dmem.get? a = d1.dmem.get? a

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

end

public section

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr bl : List Region}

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

/-- The outer memory's part `X` as heap part: `AtD`, for its lemmas on the regions. -/
theorem AtX.toD {B : Cut2} (hb : B.born = []) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (h : AtX k c X B P g st) : AtD k c X B P g st := by
  refine ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame.mono fun a ha ↦ ?_,
    fun r b n hr hn i hi ho ↦ h.outer r b n hr hn i hi (.inl ho), fun r hr ↦ ?_, h.p⟩
  · rcases ha with ha | ha | (ha | ha) | ha
    · exact .inl ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inl (.inr ha))
    · exact .inr (.inr (.inr ha))
  · rw [hb] at hr
    cases hr

/-- **A region's byte is neither heap at the entry, nor of `X`, nor outer memory.** -/
theorem AtX.safe (he : Entry c) (hl : EoLabs c) {A : Cut2} (hT : DropA A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A P g st) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬(c.fr.Heapish (b + BitVec.ofNat 64 i) ∨ X (b + BitVec.ofNat 64 i)) ∧
      ¬c.fr.Out (b + BitVec.ofNat 64 i) := by
  have hn : r ∉ A.born := by rw [hT.born]; exact List.not_mem_nil
  have ho := hA.outer r b n hr hn i hi
  have hcl := rs2_clean he hl hT.rs hT.labels (hA.toD hT.born) hr
  exact ⟨fun h ↦ h.elim (fun h ↦ Fr.heapish_not_clean h hcl hi rfl) fun h ↦ ho (.inr h),
    fun h ↦ ho (.inl h)⟩

/-- **A write range of a cut lies in the return's dirty ranges** of another, over the same ghosts. -/
theorem lim_ret {A B : Cut2} {mA mB : List (Nat × Nat)} (hA : A.rs = baseRs ++ mA)
    (hB : B.rs = baseRs ++ mB) {g : Nat → BitVec 64} {d d' : MachineData} {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ retD.any fun r ↦ r.1 == q.1 && decide (r.2.1 ≤ q.2.1) &&
      decide (q.2.2 ≤ r.2.2)) = true) {a : BitVec 64} (h : InLim (A.envAt k g d) L a) :
    InLim (B.envAt k g d') retD a := by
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
  show (B.regions g)[r.1]? = _
  rw [Cut.regions_get, hB, List.getElem?_append_left hlt]
  exact hb'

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

/-- A block's byte is off a call's return address. -/
theorem RtX.off_slot (he : Entry c) (hX : XOff c X R) {σ' : RtState} {d : MachineData}
    (hrt : RtX c X Lr σ' bl d) {a : BitVec 64} (h : InRegions bl a) : ¬InRange c.fr.base 8 a := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := inRange_addr hin
  exact fun hs ↦ src_off_stack he hX (hrt.src b hb i hi) (slot_scratch he hs)

/-- **The runtime after a leaf** that writes the function's stack only. -/
theorem RtX.leaf (he : Entry c) (hX : XOff c X R) {σ' : RtState} {d d' : MachineData}
    (hrt : RtX c X Lr σ' bl d) (hk0 : Kept c.m0.dmem d.dmem) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → scratchRet c.m0 (c.S + frameSize) a) : RtX c X Lr σ' bl d' := by
  have h0 : Fr.RtNow ⟨c.rt, c.S, frameSize, σ', d⟩ σ' [] d :=
    ⟨hrt.at', fun _ h ↦ .inl h, fun _ ↦ ⟨.inr, fun h ↦ h.resolve_left List.not_mem_nil⟩,
      (fun _ h ↦ nomatch h), HoleKept.refl _, rfl, rfl⟩
  have h1 := h0.keep hs hk (fun a ha ↦ ?_) fun a ha ↦ he.ok.mapped_scratchRet hk0 (hW a ha)
  · exact { at' := h1.at', own := hrt.own, live := hrt.live, sep := hrt.sep, nodup := hrt.nodup,
            src := hrt.src, hole := hrt.hole.trans h1.hole }
  · have hsc := hW a ha
    refine ⟨fun ho ↦ src_off_stack he hX (hrt.own a ho) hsc, fun ⟨l, hl, i, hi, e⟩ ↦
      he.ok.2.2.2.2.2 l hl i hi ?_⟩
    rw [← e]
    exact hsc

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem RtX.pre (he : Entry c) (hX : XOff c X R) {σ' : RtState} {d : MachineData}
    (hrt : RtX c X Lr σ' bl d) (hd : rspOf d = c.fr.base) (hk : Kept c.m0.dmem d.dmem) :
    RtPre c.rt c.S σ' d := by
  obtain ⟨h1, h2, h4, -⟩ := stack_facts he
  have hsb : c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) :=
    he.ok.base_sub
  refine ⟨⟨?_, ?_, fun i hi ↦ ?_⟩, hrt.at'.1, hrt.at'.2.1,
    fun p hp ho ↦ src_off_stack he hX (hrt.own p ho) (he.ok.scratch_sub hd hp), hrt.at'.2.2,
    fun l hl i hi h ↦ he.ok.2.2.2.2.2 l hl i hi (he.ok.scratch_sub hd h)⟩
  · rw [hd, h4]; omega
  · rw [hd, h4]; omega
  · rw [hd, hsb]
    exact hk _ (he.ok.1.2.2 i (show i < c.S + frameSize + 8 by omega))

/-- A byte of a list of the function's blocks: heap at the entry or `X`. -/
theorem RtX.src_of {σ' : RtState} {d : MachineData} (hrt : RtX c X Lr σ' bl d) {fb : List Region}
    (hfb : ∀ b ∈ fb, b ∈ bl) {a : BitVec 64} (h : InBlocks fb a) : c.fr.Heapish a ∨ X a := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := inRange_addr hin
  exact hrt.src b (hfb b hb) i hi

/-- **After a call that gives back the blocks `fb`**: the runtime with the rest. -/
theorem RtX.gave {fb bl' : List Region} {σ' σ'' : RtState} {d1 d2 : MachineData}
    (hrt : RtX c X Lr σ' (fb ++ bl') d1) (hk : Kept c.m0.dmem d1.dmem)
    (hpost : RtPost c.rt c.S σ' σ'' (InBlocks fb) d1 d2) (hlive : σ''.live = eraseAll fb σ'.live)
    (hh : HoleKept d1 d2) : RtX c X Lr σ'' bl' d2 := by
  have hin : ∀ b ∈ fb ++ bl', b ∈ σ'.live := fun b hb ↦ (hrt.live b).mpr (.inl hb)
  have hdj := List.disjoint_of_nodup_append hrt.nodup
  have hsep : ∀ b ∈ fb, b ∉ Lr := fun b hb ↦ hrt.sep b (List.mem_append_left _ hb)
  refine
    { at' := hpost.rtAt
      own := fun q hq ↦ ?_
      live := fun b ↦ ?_
      sep := fun b hb ↦ hrt.sep b (List.mem_append_right _ hb)
      nodup := hrt.nodup.of_append_right
      src := fun b hb ↦ hrt.src b (List.mem_append_right _ hb)
      hole := hrt.hole.trans hh }
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact .inl (.inr (unm_of_kept hk h))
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

/-- **The bytes still needed across such a call**: `KeptB`'s and the other blocks' are kept. -/
theorem RtX.gave_same (he : Entry c) (hX : XOff c X R) {fb bl' : List Region} {σ' σ'' : RtState}
    {d1 d2 : MachineData} (hrt : RtX c X Lr σ' (fb ++ bl') d1) (hd : rspOf d1 = c.fr.base)
    (hk : Kept c.m0.dmem d1.dmem) (hpost : RtPost c.rt c.S σ' σ'' (InBlocks fb) d1 d2) {a : BitVec 64}
    (ha : KeptB c R a ∨ InRegions bl' a) : d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.2.2.2.1 a fun h ↦ ?_
  rcases ha with ha | ⟨b, hb, hin⟩
  · obtain ⟨hmap, ho, -, hns⟩ := keptB_facts he hX ha
    rcases h with h | h | h | h
    · exact hns (hrt.own _ h)
    · exact ho (he.ok.scratch_out hd h)
    · exact hns (hrt.src_of (fun b hb ↦ List.mem_append_left _ hb) h)
    · have hm := hk _ hmap
      rw [Option.isNone_iff_eq_none.mp h] at hm
      exact absurd hm (by decide)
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

/-- The facts after a leaf that writes a return address only. -/
theorem PX.leaf (he : Entry c) (hX : XOff c X R) {g0 : Nat → BitVec 64} {d1 : MachineData} {A : Cut2}
    (hT : DropA A) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A (PX c X R Lr g0 d1 bl) g st) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') (hW : writesWithin S [(0, 0, 8)] = true) :
    PX c X R Lr g0 d1 bl g d' := by
  have hP : PX c X R Lr g0 d1 bl g st.data := hA.p
  obtain ⟨σ', hrt⟩ := hP.rt
  have hs : SameOutside st.data.dmem d'.dmem (InRange c.fr.base 8) :=
    (hm.sameOutside_within hA.wf hW).mono fun a ha ↦
      lim_slot he (more := [(52, 32), (156, 16)]) hT.rs (hA.fixed.base_eq.trans rfl) ha
  refine ⟨hm.df.trans hP.df, ⟨σ', hrt.leaf he hX hA.kept (hm.kept_ro hA.wf) hs
      fun _ h ↦ slot_scratch he h⟩, hP.ghosts,
    fun a ha ↦ (hs a ?_).trans (hP.same a ha)⟩
  exact ha.elim (fun h ↦ (keptB_facts he hX h).2.2.1) (hrt.off_slot he hX)

/-- RSP at a drop's call: the frame's base. -/
theorem drop_rsp {A : Cut2} (hT : DropA A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtX k c X A P g st) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') (hrsp : S.reg .rsp = some (.ptr 0 0)) :
    rspOf d' = c.fr.base := by
  rw [show rspOf d' = _ from hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [(env_bases (more := []) hT.rs g st.data).1, show g 17 = c.fr.base from hA.fixed.base_eq.trans rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The frame's alignment facts at the next cut. -/
theorem drop_bounds {A B : Cut2} {p : Nat} (hT : DropA A) (hN : DropB B p)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k c X A P g st) (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := fun q hq ↦ by
  rcases hN.bounds with h | ⟨h, hrs⟩
  · rw [h] at hq
    cases hq
  · rw [h] at hq
    refine frameAl_carry (A := A) (B := B) (mA := []) (mB := []) hT.rs hrs (g := g) (g' := g) rfl rfl
      (fun q hq ↦ hA.m.bounds q.1 q.2 ?_) q hq
    show q ∈ A.bounds
    rw [hT.bounds]
    exact hq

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
    exact ha.imp_left (lim_ret (mA := [(52, 32), (156, 16)]) hT.rs hB (by decide))
  have h := At2.next (H' := heap c) (P' := PX c X R Lr g0 d1 bl) hA hm hpc hok (fresh2_none hN.len)
    (fun q hq ↦ by rw [hN.aliases] at hq; cases hq)
    (by rw [hg]; exact drop_bounds hT hN hA st'.data) (by rw [hg]; exact hcov)
    (by rw [hg]; exact PX.leaf he hX hT hA hm hW)
  rwa [hg] at h

/-- **A call that gives back the blocks `fb`** of `fb ++ bl'`, to the next cut. `hcall`: the callee's
contract at the call, from the runtime's state there. -/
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
    (hcall : ∀ σ', RtX c X Lr σ' (fb ++ bl') st1.data → RtPre c.rt c.S σ' st1.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        Spec (Kraken.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ m', Qc st1.data m' → m'.df = false ∧
          HoleKept st1.data m' ∧ ∃ σ'', RtPost c.rt c.S σ' σ'' (InBlocks fb) st1.data m' ∧
            σ''.live = eraseAll fb σ'.live) :
    Eventually (step1 Host.exe) (fun st' ↦ AtX k c X B (PX c X R Lr g0 d1 bl') g st') st1 := by
  have hP1 : PX c X R Lr g0 d1 (fb ++ bl') g st1.data := PX.leaf he hX hT hA hm hW
  obtain ⟨σ', hrt⟩ := hP1.rt
  obtain ⟨mB, hB⟩ := hN.rs
  have hrsp1 : rspOf st1.data = c.fr.base := drop_rsp hT hA hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkm : Kept c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hfb : ∀ b ∈ fb, b ∈ fb ++ bl' := fun b hb ↦ List.mem_append_left _ hb
  obtain ⟨Pc, Qc, hspec, hPc, hQ⟩ := hcall σ' hrt (hrt.pre he hX hrsp1 hkm)
  have hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := fun _ ↦ funext fun _ ↦ rfl
  refine (At2.call (B := B) (P' := PX c X R Lr g0 d1 bl') (H' := heap c) hA hm hpc hspec hPc hi (σ := [])
    (res := []) (resM := []) (p := p) (lim := limE) (clim := clim) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data (InBlocks fb)) hok fun st2 hq ↦ ?_).mono fun st2 h ↦ by
      rwa [hg] at h
  obtain ⟨hdf2, hh2, σ'', hpost, hlive⟩ := hQ st2.data hq
  rw [hg]
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hr j hj h ↦ ?_,
      hpost.1.2, hpost.1.1⟩, (fun x hx ↦ by cases hx), fresh2_none hN.len,
    (fun q hq ↦ by rw [hN.aliases] at hq; cases hq), drop_bounds hT hN hA st2.data, fun a ha ↦ ?_,
    hdf2, ⟨σ'', hrt.gave hkm hpost hlive hh2⟩, hP1.ghosts,
    fun a ha ↦ (hrt.gave_same he hX hrsp1 hkm hpost ha).trans (hP1.same a (ha.imp_right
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
    · exact .inr (unm_of_kept hkm h)
  · obtain ⟨hs, ho⟩ := hA.safe he hl hT hr hj
    rcases h with h | h | h | h
    · exact hs (hrt.own _ h)
    · exact ho (he.ok.scratch_out hrsp1 h)
    · exact hs (hrt.src_of hfb h)
    · have hmp := hk1 _ (hA.wf.mapped r b n hr j hj)
      rw [Option.isNone_iff_eq_none.mp h] at hmp
      exact absurd hmp (by decide)
  · rw [hN.dirty]
    rw [hT.dirty] at ha
    exact (ha.imp_left (lim_ret (mA := [(52, 32), (156, 16)]) hT.rs hB hclim)).imp_right .inl

end

end ProverX64V3Clmul.Execute.ExecOnce
