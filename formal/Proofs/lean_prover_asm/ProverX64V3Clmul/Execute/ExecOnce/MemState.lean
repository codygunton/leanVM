module

public import ProverX64V3Clmul.Execute.ExecOnce.MemCopy
public import ProverX64V3Clmul.Execute.GrowContract
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.LoopMid
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the `Mem` in the frame, before the walk

`Mem` lies at `base + 1496`, its g-power table at `base + 1544`.

- `MemW`: its words that nothing writes before the walk: no unwritten read, no link, the program, no count;
- `MemS`: the `Mem` with its page table, `used` and its cells; `memBlk`: its blocks;
- `known_word`: a word that a cut states; `memW_1070`: `MemW` at 1070;
- `mem_edge`: an edge whose leaf keeps the `Mem`'s bytes in the frame, and what it keeps.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegRun (Fr PagesAt)
open ProverX64V3Clmul.Execute.WalkMem (pageRegs)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)

@[expose] public section

/-- The `Mem`'s address. -/
abbrev memA (c : Call) : BitVec 64 := c.fr.base + BitVec.ofNat 64 1496

/-- **The `Mem`'s words that nothing writes before the walk**: `unwritten_reads` empty, `links` the static empty table,
the program, `counts` zero. -/
structure MemW [Kraken.Labels] (c : Call) (d : DataMem) : Prop where
  rdC : WordAt d (c.fr.base + BitVec.ofNat 64 1520) 8 0
  rdP : WordAt d (c.fr.base + BitVec.ofNat 64 1528) 8 4
  rdL : WordAt d (c.fr.base + BitVec.ofNat 64 1536) 8 0
  lkC : WordAt d (c.fr.base + BitVec.ofNat 64 2192) 8 (addrOf anon14).toNat
  lkM : WordAt d (c.fr.base + BitVec.ofNat 64 2200) 8 0
  lkG : WordAt d (c.fr.base + BitVec.ofNat 64 2208) 8 0
  lkI : WordAt d (c.fr.base + BitVec.ofNat 64 2216) 8 0
  prog : WordAt d (c.fr.base + BitVec.ofNat 64 2224) 8 c.prog.toNat
  cnt : WordAt d (c.fr.base + BitVec.ofNat 64 2256) 8 0

/-- The `Mem`'s blocks: the page table's (`pt`), the `n` pages at `pg`, the g-power table's (`h`). -/
def memBlk (pt : VecHdr) (pg : Nat → BitVec 64) (n : Nat) (h : GPowHdr) (u : Nat) : List Region :=
  pt.block 8 ++ pageRegs pg n ++ h.blocks (ProverAsm.Model.Hints.GPow.new u)

/-- **The `Mem` in the frame**: `g` is `GPow::new(u)`, the page table `pt` has the `n` pages `pg` with the cells
`cells`. -/
structure MemS [Kraken.Labels] (c : Call) (u : Nat) (h : GPowHdr) (pt : VecHdr) (pg : Nat → BitVec 64) (n used : Nat)
    (cells : Nat → Cell) (d : DataMem) : Prop where
  w : MemW c d
  gp : GPowAt d (c.fr.base + BitVec.ofNat 64 1544) h (ProverAsm.Model.Hints.GPow.new u)
  pages : PagesAt d (memA c) pt pg n cells
  used : WordAt d (c.fr.base + BitVec.ofNat 64 2232) 8 used

/-- The frame's ranges that the leaves write: all but the `Mem`. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 1496), (0, 2264, 2904)]

/-- `d'` has `d`'s bytes in the `Mem`'s part of the frame. -/
def FrSame (c : Call) (d d' : DataMem) : Prop :=
  ∀ j, 1496 ≤ j → j < 2264 → d'.get? (c.fr.base + BitVec.ofNat 64 j) = d.get? (c.fr.base + BitVec.ofNat 64 j)

end

public section

section
variable {c : Call} {d d' : DataMem}

theorem FrSame.word (h : FrSame c d d') {o v : Nat} (h1 : 1496 ≤ o) (h2 : o + 8 ≤ 2264)
    (hw : WordAt d (c.fr.base + BitVec.ofNat 64 o) 8 v) : WordAt d' (c.fr.base + BitVec.ofNat 64 o) 8 v :=
  word_same hw fun i hi ↦ by
    rw [addr_add]
    exact h _ (by omega) (by omega)

theorem MemW.same [Kraken.Labels] (h : MemW c d) (hs : FrSame c d d') : MemW c d' :=
  ⟨hs.word (by decide) (by decide) h.rdC, hs.word (by decide) (by decide) h.rdP,
    hs.word (by decide) (by decide) h.rdL, hs.word (by decide) (by decide) h.lkC,
    hs.word (by decide) (by decide) h.lkM, hs.word (by decide) (by decide) h.lkG,
    hs.word (by decide) (by decide) h.lkI, hs.word (by decide) (by decide) h.prog,
    hs.word (by decide) (by decide) h.cnt⟩

/-- **The g-power table in the frame stays** with its bytes and its blocks. -/
theorem gpow_same {h : GPowHdr} {t : ProverAsm.Model.Hints.GPow}
    (hg : GPowAt d (c.fr.base + BitVec.ofNat 64 1544) h t) (hs : FrSame c d d')
    (hb : ∀ X ∈ h.blocks t, ∀ a, InRange X.1 X.2 a → d'.get? a = d.get? a) :
    GPowAt d' (c.fr.base + BitVec.ofNat 64 1544) h t := by
  refine ProverX64V3Clmul.Hints.GPowAt.of_agree hg fun p hin ↦ ?_
  rcases hin with hin | ⟨X, hX, hin⟩
  · obtain ⟨j, h1, h2, rfl⟩ := win_frame hin
    have : ProverX64V3Clmul.Hints.gpowBytes = 648 := rfl
    exact hs j (by omega) (by omega)
  · exact hb X hX p hin

/-- **The page table's header in the frame stays.** -/
theorem pagesHdr_same {pt : VecHdr} {n : Nat} (hs : FrSame c d d')
    (h1 : ProverAsm.Statement.RawVec.RawVecAt d (memA c) pt) (h2 : WordAt d (memA c + 16#64) 8 n) :
    ProverAsm.Statement.RawVec.RawVecAt d' (memA c) pt ∧ WordAt d' (memA c + 16#64) 8 n := by
  obtain ⟨w0, w8⟩ := h1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at w8
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add] at h2 ⊢
  refine ⟨⟨hs.word (by decide) (by decide) w0, ?_⟩, hs.word (by decide) (by decide) h2⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  exact hs.word (by decide) (by decide) w8

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st st' : MachineState}

/-- **A word of the frame that a cut states.** -/
theorem known_word {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D B P g st) {o : Nat} {x : Sym}
    (hw : (⟨0, o, 8, x⟩ : Write) ∈ B.words) :
    WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (x.eval (B.envAt k g st.data)).toNat := by
  refine wordAt_bytes (x.eval (B.envAt k g st.data)).isLt fun i hi ↦ ?_
  have h1 := hA.m.known ⟨0, o, 8, x⟩ hw i hi
  rw [show (B.envAt k g st.data).base 0 = c.fr.base from Env.base_eq (region0 hrs hA)] at h1
  rw [addr_add]
  exact h1

/-- **`Mem`'s words at 1070**, as the code assembled it. -/
theorem memW_1070 {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D c1070 P g st) :
    MemW c st.data.dmem ∧ ProverAsm.Statement.RawVec.RawVecAt st.data.dmem (memA c) ⟨0, 8⟩ ∧
      WordAt st.data.dmem (memA c + 16#64) 8 0 ∧ WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 2232) 8 0 := by
  have key : ∀ {o : Nat} {x : Sym}, (⟨0, o, 8, x⟩ : Write) ∈ c1070.words →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (x.eval (c1070.envAt k g st.data)).toNat :=
    fun hw ↦ known_word (more := [(52, 32), (156, 16)]) rfl hA hw
  have hprog : ((Sym.ptr 2 0).eval (c1070.envAt k g st.data)) = c.prog := by
    show (c1070.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (show (c1070.envAt k g st.data).regions[2]? = some (g Reg64.rsi.idx, 216) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hA.fixed.regs .rsi
  have w := key (o := 2224) (x := .ptr 2 0) (by decide +kernel)
  rw [hprog] at w
  refine ⟨⟨key (x := .lit 0) (by decide +kernel), key (x := .lit 4) (by decide +kernel),
    key (x := .lit 0) (by decide +kernel), key (x := .label anon14) (by decide +kernel),
    key (x := .lit 0) (by decide +kernel), key (x := .lit 0) (by decide +kernel), key (x := .lit 0) (by decide +kernel),
    w, key (x := .lit 0) (by decide +kernel)⟩, ⟨key (x := .lit 0) (by decide +kernel), ?_⟩, ?_,
    key (x := .lit 0) (by decide +kernel)⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact key (x := .lit 8) (by decide +kernel)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    exact key (x := .lit 0) (by decide +kernel)

/-- **A leaf that writes the frame off the `Mem`, and windows on the function's blocks**, keeps the `Mem`'s bytes in the
frame. -/
theorem frame_same (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) (hP : PAft c g0 bl M g st.data) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {wl : List (Nat × Nat × Nat)}
    (hW : writesWithin S (limF ++ wl) = true) (hwl : WinIn (A.envAt k g st.data) bl wl) :
    FrSame c st.data.dmem st'.data.dmem := fun j h1 h2 ↦ by
  have hreg0 := region0 hrs hA
  have hF : frameSize = 2896 := rfl
  have hx := frame_off he (o := j) (by omega)
  obtain ⟨σ', hrt⟩ := hP.rt
  refine hm.sameOutside_within hA.wf hW _ fun h ↦ ?_
  rcases inLim_append.mp h with ⟨q, hq, b, sz, hb, h3, h4⟩ | h
  · simp only [limF, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg0.symm.trans hb))
      rw [hx] at h3 h4
      dsimp only at h3 h4
      omega
  · obtain ⟨X, hX, i, hi, e⟩ := win_byte hwl h
    exact Fr.heapish_not_clean (hrt.heapish hX i hi) he.ok.frame_clean (show j < frameSize + 8 by omega) e.symm

/-- **An edge whose leaf writes the frame off the `Mem`, and windows on the function's blocks**: the `Mem`'s bytes in
the frame and the held bytes off the windows are kept. -/
theorem mem_edge (he : Entry c) {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0) (hbA : A.bounds = frameAl)
    (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (53 ≤ q.1 ∧ q.1 ≠ 156)) = true)
    {S : SState} {wl : List (Nat × Nat × Nat)} (hk : edgeOk2 σ A B 12 S (lim0 ++ wl) = true)
    (hW : writesWithin S (limF ++ wl) = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) (hP : PAft c g0 bl M g st.data)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hwl : WinIn (A.envAt k g st.data) bl wl)
    (hM : (∀ a, Held c bl a → ¬ InLim (A.envAt k g st.data) wl a → st'.data.dmem.get? a = st.data.dmem.get? a) →
      M st'.data.dmem)
    (hfr : ∀ σ', c.fr.RtNow σ' bl st'.data → Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtD k c D B (PAft c g0 bl M) (gOf σ (A.envAt k g st.data)) st' ∧ FrSame c st.data.dmem st'.data.dmem ∧
      ∀ a, Held c bl a → ¬ InLim (A.envAt k g st.data) wl a → st'.data.dmem.get? a = st.data.dmem.get? a := by
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hrsA.trans (List.append_assoc _ _ _)
  obtain ⟨σ', hrt⟩ := hP.rt
  exact ⟨edge_W he hrsA hrsB hdA hdB hbA hbB hσ hk hA hP hm hpc hwl hM hfr hal, frame_same he hrs hA hP hm hW hwl,
    (leaf_W he hrs hA hrt hm (edgeOk2_within hk) hwl).2⟩

end

#guard_axioms memW_1070
#guard_axioms mem_edge

end ProverX64V3Clmul.Execute.ExecOnce
