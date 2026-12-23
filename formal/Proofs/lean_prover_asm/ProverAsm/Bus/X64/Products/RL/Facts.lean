module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.RL.Cuts

/-!
# `gkr::prove_products_with`: what `RL`'s cuts carry

- `VecLive`: a `Vec`'s block, none when its capacity is `0`, else a live block the runtime handed out
  during the call, `sz` bytes an element;
- `TreesLive`: the three trees' states' blocks (their values and their runs, on ghosts
  `1700 + 10 t + i`, `i` the index of the word's offset in `stOffs`; the groups' `Vec` on `i = 7, 8`)
  live;
- `PR`: what every cut of a round's message carries: `Base`, the `Leaves`' ghosts, `D` at ghost 26,
  `IN_TASK`'s address as at `bl` (`PBl.inTask`), ghost 41 its region (the byte the cut's word), the
  runtime at some `σ` (`RtAtM`) that keeps the entry's live blocks but those it takes back
  (`a.taken`) and the scratches' lines (a dispatch may hand one back), the pool ready (`PoolNow`),
  the trees' states live; `PR.stack` across writes to the stack, `PR.rtCall` (in `RL.Step`)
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
word), the runtime at some `σ` (`RtAtM`: a dispatch may hand a scratch's line back to it) that keeps
the entry's live blocks but those it takes back (`a.taken`) and the scratches' lines, the pool ready
with the scratches' lines now (`PoolNow`), the trees' states live and `X` (a part's own facts at
`σ`). -/
structure PR [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  inTask : g 40 + (Kraken.Labels.label! E.dtp).toBitVec = sc.tbs 0 + dtpoff ∧ g 41 = sc.tbs 0 + dtpoff
  rt : ∃ σ, RtAtM rt σ0 m0 T sc.lines σ d ∧ (∀ b ∈ σ0.live, b ∉ a.taken → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolNow σ0 m0 σ T pool wp cell sc d.dmem ∧ TreesLive σ0 m0 a σ g d ∧ X σ g d

/-- `PR`'s ghosts: `D`, `IN_TASK`'s address and region, the `Leaves`', the trees' states. -/
def PRG (j : Nat) : Prop := j = 26 ∨ j = 40 ∨ j = 41 ∨ (420 ≤ j ∧ j < 427) ∨ (1700 ≤ j ∧ j < 1730)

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

/-- **Memory the runtime may change, as at the entry** (`RtMem`), is off the entry's stack. -/
theorem rtMem_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {x : BitVec 64} (hx : RtMem σ0 T sc.lines m0.dmem x) : ¬scratchRet m0 S x := by
  have hst := pre_stack hpre
  have := hst.1
  have := hst.2.1
  intro hsr
  rcases hx with h | h | ⟨i, hi, h⟩
  · exact (pre_rt hpre).2.2.2.1 x hsr h
  · obtain ⟨h1, h2⟩ := (scratchRet_iff hst).mp hsr
    have hm : (m0.dmem.get? x).isSome := by
      simpa using stack_mapped hst (b := x) (n := 1) h1 (by omega) 0 (by omega)
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · have hcells := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hstk : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
      unfold NoWrap; rw [rsp_sub_toNat hst le_rfl]; omega
    have ho := hcells _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
    exact ProverAsm.Commit.X64.not_inRange_of_apart' ho.2 ho.1 hstk h hsr

/-- **`PR` at `d'` from `PR` at `d`**: the ghosts `g'` keep `PR`'s (`PRG`), `Base` at `d'`; the
runtime at `σ` with the entry's live blocks, the pool ready and the trees' states (at the old
ghosts) at `d'`, and `X'`. -/
theorem PR.at {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, PRG j → g' j = g j) {σ : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines σ d')
    (hlive : ∀ b ∈ σ0.live, b ∉ a.taken → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc d'.dmem) (htr : TreesLive σ0 m0 a σ g d') (hX : X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' := by
  refine ⟨hb, ?_, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, ?_, σ, hrt, hlive, hpool, fun t => ?_, hX⟩
  · obtain ⟨h1, h2⟩ := h.ones
    refine ⟨fun t => ?_, by rw [hg 423 (by unfold PRG; omega)]; exact h2⟩
    rw [hg (420 + t.val) (by unfold PRG; omega), hg (424 + t.val) (by unfold PRG; omega)]
    exact h1 t
  · exact ⟨by rw [hg 40 (by unfold PRG; omega)]; exact h.inTask.1,
      by rw [hg 41 (by unfold PRG; omega)]; exact h.inTask.2⟩
  · have e : ∀ i, i < 10 → stG g' t i = stG g t i := fun i hi => hg _ (by unfold PRG; have := t.isLt; omega)
    rw [e 0 (by omega), e 1 (by omega), e 3 (by omega), e 4 (by omega), e 7 (by omega), e 8 (by omega)]
    exact htr t

/-- **`PR` across writes to `R`**, which at `PR`'s `σ` (with the part's facts `X`) miss the runtime's
memory, `PoolReady`'s bytes (`PoolFoot`) and the runtime's GOT slots (`hR`); the runtime at the
same `σ`, the ghosts `PR` reads kept, `Base` at the new cut, `X` carried by `hX`. -/
theorem PR.frame {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, PRG j → g' j = g j) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ σ, RtAtM rt σ0 m0 T sc.lines σ d → X σ g d →
      (∀ x, R x → ¬σ.own x ∧ ¬PoolFoot T pool wp cell sc x) ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i))
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines σ d' → X σ g d → X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' := by
  obtain ⟨σ, hrt, hlive, ⟨lines, hpr, hli⟩, htr, hx⟩ := h.rt
  obtain ⟨hRo, hRg⟩ := hR σ hrt hx
  have hrt' := hrt.frame hs hk (fun x hx => (hRo x hx).1) hRg
  exact h.at hb hg hrt' hlive ⟨lines, PoolReady.keep hpr hk hs (fun q hr hf => (hRo q hr).2 hf)
    (fun i hi h0 => (hpr.2.2.2 i hi).2.1 h0) (fun _ _ _ _ h => h), hli⟩
    (fun t => ⟨(htr t).1.kept hk, (htr t).2.1.kept hk, (htr t).2.2.kept hk⟩) (hX σ hrt' hx)

/-- **`PR` across a leaf that writes only the stack** (`R`, the entry's scratch stack): `PR.frame`,
the stack's bytes none of the runtime's memory at the entry (`rtMem_not_stack`), of the pool's
(`PoolFoot.not_stack`) or of its GOT slots. -/
theorem PR.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = 40 ∨ j = 41 ∨ (420 ≤ j ∧ j < 427) ∨ (1700 ≤ j ∧ j < 1730)) → g' j = g j)
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ x, R x → scratchRet m0 S x)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines σ d' → X σ g d → X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' :=
  h.frame hb (fun j hj => hg j hj) hk hs (fun _ hrt _ =>
    ⟨fun x hx => ⟨fun ho => rtMem_not_stack hpre (hrt.2.2 x ho) (hR x hx), PoolFoot.not_stack hpre (hR x hx)⟩,
      fun l hl i hi hr => (pre_rt hpre).2.2.2.2.2 l hl i hi (hR _ hr)⟩) hX

end

end

end ProverAsm.Bus.X64.Products.RL
