module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.RL.Cuts

/-!
# `gkr::prove_products_with`: what `RL`'s cuts carry

- `VecLive`: a `Vec`'s block, none when its capacity is `0`, else a live block the runtime handed out
  during the call, `sz` bytes an element;
- `TreesLive`: the three trees' states' blocks (their values and their runs, on ghosts
  `1700 + 10 t + i`, `i` the index of the word's offset in `stOffs`; the groups' `Vec` on `i = 7, 8`)
  live, in each part's own facts;
- `PR`: what every cut of a round's message carries: `Base`, the `Leaves`' ghosts, `D` at ghost 26,
  `IN_TASK`'s address as at `bl` (`PBl.inTask`), ghost 41 its region (the byte the cut's word), the
  runtime at some `σ` (`RtAtM`) that keeps the entry's live blocks but those the call may free
  (`freedB`) and the scratches' lines (a dispatch may hand one back), the pool ready (`PoolNow`),
  the part's own facts; `PR.stack` across writes to the stack, `PR.rtCall` (in `RL.Step`)
  across a runtime call;
- `SplitEqLive`: the `SplitEq`'s three tables (`wSE`'s ghosts) live, from part a's `eqA` to part f's
  frees.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **A `Vec`'s block** of capacity `cap` at `ptr`, `sz` bytes an element: none when the capacity is
`0` (the pointer dangling), else live at `σ`, a block the runtime handed out during the call or one
of the `Leaves`' (`a.taken`), as `LayerAt`'s. -/
def VecLive (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (σ : RtState) (d : MachineData)
    (sz : Nat) (cap ptr : BitVec 64) : Prop :=
  cap = 0 ∨ ((ptr, sz * cap.toNat) ∈ σ.live ∧
    (NewBlk σ0 m0 σ d ptr (sz * cap.toNat) ∨ (ptr, sz * cap.toNat) ∈ a.taken))

/-- Tree `t`'s state's ghost `i`: the word at `tb t + stOffs[i]` (`i < 7`), the groups' capacity
(`i = 7`, at `tb t + 48`) and pointer (`i = 8`, at `tb t + 56`). -/
def stG (g : Nat → BitVec 64) (t i : Nat) : BitVec 64 := g (1700 + 10 * t + i)

/-- **The trees' states live**: each tree's values (24 bytes a value), runs (16 bytes a run) and
groups (1536 bytes a group). -/
def TreesLive (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∀ t : Fin 3,
    VecLive σ0 m0 a σ d 24 (stG g t 0) (stG g t 1) ∧ VecLive σ0 m0 a σ d 16 (stG g t 3) (stG g t 4) ∧
      VecLive σ0 m0 a σ d 1536 (stG g t 7) (stG g t 8)

/-- **The `SplitEq`'s tables live** (`wSE`): `lo` (capacity 1012, pointer 1002) and `hi` (1009,
1010), 24 bytes a value, and `lo` by groups (capacity `loQ`, `len / 8` of ghost 1000; pointer 1004),
192 bytes a group. -/
def SplitEqLive (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  VecLive σ0 m0 a σ d 24 (g 1012) (g 1002) ∧ VecLive σ0 m0 a σ d 24 (g 1009) (g 1010) ∧
    VecLive σ0 m0 a σ d 192 (g 1000 >>> 3) (g 1004)

/-- **At a cut of a round's message**: `Base`, the `Leaves`' ghosts, `D`, `IN_TASK`'s address (ghost
40 plus its `@DTPOFF`, and ghost 41, the cut's region 24) the dispatcher's (its byte is the cut's
word), the runtime at some `σ` (`RtAtM`: a dispatch may hand a scratch's line back to it, a `free`
take a `Leaves`' block) that keeps the entry's live blocks but those the call may free (`freedB`:
the `Leaves`' and the proof's, which a `realloc` may move) and the scratches' lines, the pool ready
with the scratches' lines now (`PoolNow`), and `X` (a part's own facts at `σ`: the trees' states
live, `TreesLive`, but where part b frees a tree's old `Vec`s before it stores the new ones). -/
structure PR [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  inTask : g 40 + (Kraken.Labels.label! E.dtp).toBitVec = sc.tbs 0 + dtpoff ∧ g 41 = sc.tbs 0 + dtpoff
  rt : ∃ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d ∧ (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolNow σ0 m0 σ T pool wp cell sc a.taken d.dmem ∧ X σ g d

/-- `PR`'s ghosts: `D`, `IN_TASK`'s address and region, the `Leaves`'. -/
def PRG (j : Nat) : Prop := j = 26 ∨ j = 40 ∨ j = 41 ∨ (420 ≤ j ∧ j < 427)

/-! ## Across writes and calls -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- `IN_TASK`'s byte is off the stack. -/
theorem inTask_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    ¬scratchRet m0 S (sc.tbs 0 + dtpoff) := by
  obtain ⟨⟨hnw, hap⟩, -, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (sc.tbs 0 + dtpoff, 1)
    (by simp)
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  intro h
  rw [scratchRet_iff hs] at h
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub_toNat hs le_rfl] at hap
  dsimp only at hnw hap h
  omega

omit [Host] in
/-- A `Vec`'s block across a change of memory that keeps mapped memory mapped. -/
theorem VecLive.kept {σ : RtState} {d d' : MachineData} {sz : Nat} {cap ptr : BitVec 64}
    (h : VecLive σ0 m0 a σ d sz cap ptr) (hk : Kept d.dmem d'.dmem) : VecLive σ0 m0 a σ d' sz cap ptr :=
  h.imp_right fun ⟨hl, hb⟩ => ⟨hl, hb.imp_left fun hb => hb.kept hk⟩

omit [Host] in
/-- The `SplitEq`'s tables across a change of ghosts that keeps 1000 to 1012 and of memory that
keeps mapped memory mapped. -/
theorem SplitEqLive.carry {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : SplitEqLive σ0 m0 a σ g d) (hg : ∀ j, 1000 ≤ j → j < 1013 → g' j = g j)
    (hk : Kept d.dmem d'.dmem) : SplitEqLive σ0 m0 a σ g' d' := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold SplitEqLive
  rw [hg 1012 (by omega) (by omega), hg 1002 (by omega) (by omega), hg 1009 (by omega) (by omega),
    hg 1010 (by omega) (by omega), hg 1000 (by omega) (by omega), hg 1004 (by omega) (by omega)]
  exact ⟨h1.kept hk, h2.kept hk, h3.kept hk⟩

omit [Host] in
/-- The trees' states across a change of ghosts that keeps 1700 to 1729 and of memory that keeps
mapped memory mapped. -/
theorem TreesLive.carry {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : TreesLive σ0 m0 a σ g d) (hg : ∀ j, 1700 ≤ j → j < 1730 → g' j = g j)
    (hk : Kept d.dmem d'.dmem) : TreesLive σ0 m0 a σ g' d' := fun t => by
  have e : ∀ i, i < 10 → stG g' t i = stG g t i := fun i hi =>
    hg _ (by have := t.isLt; omega) (by have := t.isLt; omega)
  rw [e 0 (by omega), e 1 (by omega), e 3 (by omega), e 4 (by omega), e 7 (by omega), e 8 (by omega)]
  exact ⟨(h t).1.kept hk, (h t).2.1.kept hk, (h t).2.2.kept hk⟩

/-- **`IN_TASK`'s byte** is none of the memory the runtime may change at the entry (`RtMem`) or of
the blocks the call may free (`a.taken`), of `PoolReady`'s bytes (`PoolFoot`) or of the runtime's
GOT slots. -/
theorem task_off (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    ¬(RtMem σ0 T sc.lines m0.dmem (sc.tbs 0 + dtpoff) ∨ InRegions a.taken (sc.tbs 0 + dtpoff)) ∧
      ¬PoolFoot T pool wp cell sc (sc.tbs 0 + dtpoff) ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ sc.tbs 0 + dtpoff := by
  have hin : (sc.tbs 0 + dtpoff, 1) ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++
      ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hreg := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hin
  have hself : InRange (sc.tbs 0 + dtpoff) 1 (sc.tbs 0 + dtpoff) := by unfold InRange; simp
  have hsp := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmap := (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 0 (by decide)
  rw [BitVec.add_zero] at hmap
  refine ⟨?_, fun hf => ?_, fun l hl i hi h => hreg.2.2 l hl i hi (by rw [h]; exact hself)⟩
  · rintro ((h | h | ⟨i, hi, h⟩) | ⟨r, hr, h⟩)
    · exact hreg.2.1 0 Nat.one_pos (by rw [off, BitVec.add_zero]; exact h)
    · rw [Option.isNone_iff_eq_none.mp h] at hmap
      cases hmap
    · exact hsp _ ⟨lineBlock (sc.lines i), List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, h⟩ ⟨_, List.mem_append_left _ hin, hself⟩
    · have hr' : r ∈ a.regions m0 := by simp only [ProductsArgs.regions, List.mem_append]; exact .inr hr
      have hap := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp
        hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).2.2 r hr' _ (List.mem_singleton_self _)
      exact ProverAsm.Commit.X64.not_inRange_of_apart' hap (region_ok hpre hr').1 hreg.1.1 h hself
  · rcases PoolFoot.reads (d := m0.dmem) hf with hD | ⟨i, hi, hc⟩
    · exact (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 _ hD).2.2.2
        ⟨_, List.mem_append_right _ (List.mem_append_left _ hin), hself⟩
    · exact hsp _ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, hc⟩
        ⟨_, List.mem_append_left _ hin, hself⟩

/-- **`PR` at `d'` from `PR` at `d`**: the ghosts `g'` keep `PR`'s (`PRG`), `Base` at `d'`; the
runtime at `σ` with the entry's live blocks and the pool ready at `d'`, and `X'`. -/
theorem PR.at {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, PRG j → g' j = g j) {σ : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines a.taken σ d')
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc a.taken d'.dmem) (hX : X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' := by
  refine ⟨hb, ?_, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, ?_, σ, hrt, hlive, hpool, hX⟩
  · obtain ⟨h1, h2⟩ := h.ones
    refine ⟨fun t => ?_, by rw [hg 423 (by unfold PRG; omega)]; exact h2⟩
    rw [hg (420 + t.val) (by unfold PRG; omega), hg (424 + t.val) (by unfold PRG; omega)]
    exact h1 t
  · exact ⟨by rw [hg 40 (by unfold PRG; omega)]; exact h.inTask.1,
      by rw [hg 41 (by unfold PRG; omega)]; exact h.inTask.2⟩

/-- **`PR` across writes to `R`**, which at `PR`'s `σ` (with the part's facts `X`) miss the runtime's
memory, `PoolReady`'s bytes (`PoolFoot`) and the runtime's GOT slots (`hR`); the runtime at the
same `σ`, the ghosts `PR` reads kept, `Base` at the new cut, `X` carried by `hX`. -/
theorem PR.frame {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, PRG j → g' j = g j) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d → X σ g d →
      (∀ x, R x → ¬σ.own x ∧ ¬PoolFoot T pool wp cell sc x) ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i))
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d' → X σ g d → X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' := by
  obtain ⟨σ, hrt, hlive, ⟨lines, hpr, hli⟩, hx⟩ := h.rt
  obtain ⟨hRo, hRg⟩ := hR σ hrt hx
  have hrt' := hrt.frame hs hk (fun x hx => (hRo x hx).1) hRg
  exact h.at hb hg hrt' hlive ⟨lines, PoolReady.keep hpr hk hs (fun q hr hf => (hRo q hr).2 hf)
    (fun i hi h0 => (hpr.2.2.2 i hi).2.1 h0) (fun _ _ _ _ h => h), hli⟩ (hX σ hrt' hx)

/-- **A byte the runtime owned or that was not data memory at the entry** is none `PoolReady`
reads: the dispatch's bytes were none of the runtime's then, the scratches' cells data memory. -/
theorem new_not_poolFoot (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {x : BitVec 64} (hx : σ0.own x ∨ Unm m0 x) : ¬PoolFoot T pool wp cell sc x := by
  intro hf
  rcases hx with h | h
  · rcases PoolFoot.reads (d := m0.dmem) hf with hD | ⟨i, hi, hc⟩
    · exact (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 x hD).2.1 h
    · exact (hpre.2.2.2.1.2.2.2 i hi).2.2.2 x hc h
  · have := poolFoot_mapped hpre.2.2.2.1 hf
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A byte the runtime owned or that was not data memory at the entry** is no GOT slot's. -/
theorem new_not_got (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8)
    (hx : σ0.own (gotAddr l + BitVec.ofNat 64 i) ∨ Unm m0 (gotAddr l + BitVec.ofNat 64 i)) : False := by
  obtain ⟨hw, -, hno⟩ := (pre_rt hpre).2.2.2.2.1.1 l hl
  rcases hx with h | h
  · exact hno i hi h
  · have := hw.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **`PR` across a leaf that writes the stack, `IN_TASK`'s byte and new memory** (`R`):
`PR.frame`, each written byte the entry's scratch stack, `IN_TASK`'s byte, or one the runtime
owned or that was not data memory at the entry and that it does not own at `PR`'s `σ` (`hR`, with
the part's facts `X`: a block the runtime handed out during the call, `NewBlk`). The stack's bytes
are none of the runtime's memory (`rtMemT_not_stack`), of the pool's (`PoolFoot.not_stack`) or of
its GOT slots, `IN_TASK`'s byte neither (`task_off`), the new ones none of the pool's
(`new_not_poolFoot`) or of the GOT slots (`new_not_got`). -/
theorem PR.fresh (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, PRG j → g' j = g j) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d → X σ g d → ∀ x, R x →
      scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff ∨ ((σ0.own x ∨ Unm m0 x) ∧ ¬σ.own x))
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d' → X σ g d → X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' := by
  obtain ⟨tm, tp, tg⟩ := task_off hpre
  refine h.frame hb hg hk hs (fun σ hrt hx => ⟨fun x hr => ?_, fun l hl i hi hr => ?_⟩) hX
  · rcases hR σ hrt hx x hr with hs | rfl | ⟨hn, ho⟩
    · exact ⟨fun ho => rtMemT_not_stack hpre (hrt.2.2 x ho) hs, PoolFoot.not_stack hpre hs⟩
    · exact ⟨fun ho => tm (hrt.2.2 _ ho), tp⟩
    · exact ⟨ho, new_not_poolFoot hpre hn⟩
  · rcases hR σ hrt hx _ hr with hs | ht | ⟨hn, -⟩
    · exact (pre_rt hpre).2.2.2.2.2 l hl i hi hs
    · exact tg l hl i hi ht
    · exact new_not_got hpre hl hi hn

/-- **`PR` across a leaf that writes only the stack and `IN_TASK`'s byte** (`R`): `PR.fresh`. -/
theorem PR.stackT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, PRG j → g' j = g j)
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d' → X σ g d → X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' :=
  h.fresh hpre hb hg hk hs (fun _ _ _ x hx => (hR x hx).imp_right .inl) hX

/-- **`PR` across a leaf that writes only the stack** (`R`, the entry's scratch stack). -/
theorem PR.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, PRG j → g' j = g j)
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ x, R x → scratchRet m0 S x)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d' → X σ g d → X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' :=
  h.stackT hpre hb (fun j hj => hg j hj) hk hs (fun x hx => .inl (hR x hx)) hX

end

end

/-! ## Across a `free` -/

@[expose] public section

/-- A `Vec`'s block, `sz` bytes an element, as a list: none when its capacity is `0`. -/
def vblk (sz : Nat) (cap ptr : BitVec 64) : List (BitVec 64 × Nat) :=
  if cap = 0 then [] else [(ptr, sz * cap.toNat)]

/-- The blocks of the trees' states (`TreesLive`'s) and of the `SplitEq`'s tables (`SplitEqLive`'s). -/
def liveBlocks (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  ((List.finRange 3).flatMap fun t => vblk 24 (stG g t 0) (stG g t 1) ++ vblk 16 (stG g t 3) (stG g t 4) ++
    vblk 1536 (stG g t 7) (stG g t 8)) ++
  (vblk 24 (g 1012) (g 1002) ++ vblk 24 (g 1009) (g 1010) ++ vblk 192 (g 1000 >>> 3) (g 1004))

/-- **The trees' and the `SplitEq`'s blocks pairwise different** (no two of their `Vec`s share a
block), so that freeing one keeps the others live (`VecLive.free`). -/
def TreesApart (g : Nat → BitVec 64) : Prop := (liveBlocks g).Nodup

theorem pairwise_ne {α : Type} {R : α → α → Prop} (hs : ∀ x y, R x y → R y x) {l : List α}
    (h : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with hx' | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · exact absurd (hx'.trans hy'.symm) hne
    · subst hx'; exact h.1 y hy'
    · subst hy'; exact hs _ _ (h.1 x hx')
    · exact ih h.2 hx' hy'

variable {σ0 : RtState} {m0 : MachineData} {a : ProductsArgs}

/-- **A `Vec`'s block across a `free` of another live block `b`**: the runtime's live blocks after
it `σ`'s but `b`, its memory `σ`'s, unmapped bytes or `b`'s (as `FreePost`'s `RtPost`). -/
theorem VecLive.free {σ σ' : RtState} {d d' : MachineData} {sz : Nat} {cap ptr : BitVec 64}
    {b : BitVec 64 × Nat} (h : VecLive σ0 m0 a σ d sz cap ptr) (hk : Kept d.dmem d'.dmem)
    (hb : b ∈ σ.live) (hla : LiveApart σ d.dmem) (hl : σ'.live = σ.live.erase b)
    (hown : ∀ x, σ'.own x → σ.own x ∨ (d.dmem.get? x).isNone ∨ InRange b.1 b.2 x)
    (hne : cap ≠ 0 → (ptr, sz * cap.toNat) ≠ b) : VecLive σ0 m0 a σ' d' sz cap ptr := by
  rcases h with h | ⟨hl0, hn⟩
  · exact .inl h
  by_cases h0 : cap = 0
  · exact .inl h0
  have hne' := hne h0
  refine .inr ⟨by rw [hl]; exact (List.mem_erase_of_ne hne').mpr hl0, hn.imp_left fun hn => ?_⟩
  refine ⟨fun i hi => hk _ (hn.1 i hi), hn.2.1, fun i hi => ⟨(hn.2.2 i hi).1, fun ho => ?_⟩⟩
  rcases hown _ ho with ho | ho | ho
  · exact (hn.2.2 i hi).2 ho
  · have := hn.1 i hi
    rw [Option.isNone_iff_eq_none.mp ho] at this
    cases this
  · have hap := pairwise_ne (fun _ _ h => Or.symm h) hla.2.1 hl0 hb hne'
    have hnw := hn.2.1
    have hbw := (hla.2.2 b hb).2.1
    unfold NoWrap at hnw hbw
    rw [inRange_iff hbw, toNat_add_ofNat _ _ (by omega)] at ho
    dsimp only at hap
    omega

end

end ProverAsm.Bus.X64.Products.RL
