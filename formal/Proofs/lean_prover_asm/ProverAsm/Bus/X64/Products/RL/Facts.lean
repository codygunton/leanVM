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
  `IN_TASK`'s address and byte as at `bl` (`PBl.inTask`), the runtime at some `σ` that keeps the
  entry's live blocks but those it takes back (`a.taken`), the pool ready, the trees' states live;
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
40 plus its `@DTPOFF`) the dispatcher's and its byte clear, the runtime at some `σ` that keeps the
entry's live blocks but those it takes back (`a.taken`), the pool ready, the trees' states live and
`X` (a part's own facts at `σ`). -/
structure PR [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  inTask : g 40 + (Kraken.Labels.label! E.dtp).toBitVec = sc.tbs 0 + dtpoff ∧
    WordAt d.dmem (sc.tbs 0 + dtpoff) 1 0
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ (∀ b ∈ σ0.live, b ∉ a.taken → b ∈ σ.live) ∧ PoolReady σ T pool wp cell sc d.dmem ∧
    TreesLive σ0 m0 a σ g d ∧ X σ g d

/-! ## Across a leaf that writes the stack only -/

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

/-- **`PR` across a leaf that writes only the stack** (`R`, the entry's scratch stack): the runtime
at the same `σ`, the ghosts `PR` reads kept, `Base` at the new cut, `X` carried by `hX`. -/
theorem PR.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = 40 ∨ (420 ≤ j ∧ j < 427) ∨ (1700 ≤ j ∧ j < 1730)) → g' j = g j)
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ x, R x → scratchRet m0 S x)
    (hX : ∀ σ, RtAt rt σ0 m0 σ d' → X σ g d → X' σ g' d') :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d' := by
  obtain ⟨σ, hrt, hlive, hpr, htr, hx⟩ := h.rt
  have hrt' := rtAt_stack hpre hrt hs hk hR
  refine ⟨hb, ?_, by rw [hg 26 (by omega)]; exact h.D, h.D64, ?_, σ, hrt', hlive,
    PoolReady.stack hpre hpr hk hs hR, fun t => ?_, hX σ hrt' hx⟩
  · obtain ⟨h1, h2⟩ := h.ones
    refine ⟨fun t => ?_, by rw [hg 423 (by omega)]; exact h2⟩
    rw [hg (420 + t.val) (by omega), hg (424 + t.val) (by omega)]
    exact h1 t
  · refine ⟨by rw [hg 40 (by omega)]; exact h.inTask.1, h.inTask.2.of_sameOutside hs fun i hi _ hr => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact inTask_not_stack hpre (by simpa using hR _ hr)
  · obtain ⟨h0, h1, h2⟩ := htr t
    have e : ∀ i, i < 10 → stG g' t i = stG g t i := fun i hi => hg _ (by have := t.isLt; omega)
    rw [e 0 (by omega), e 1 (by omega), e 3 (by omega), e 4 (by omega), e 7 (by omega), e 8 (by omega)]
    exact ⟨h0.kept hk, h1.kept hk, h2.kept hk⟩

end

end

end ProverAsm.Bus.X64.Products.RL
