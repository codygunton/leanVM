module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.NoNew
public import Elf.X64.Sym.Cfg.RtPost
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ParLo

/-!
# `segments::run`'s dispatch's preparation (x86-64): the invariant of part (b)

Past `Prediction::own`'s call every cut of part (b) holds `Mid c r nb σ' g m`: its shared ghosts
(`PG`), `Go` from `Ready` (`r`, `Fx`: the runtime `r.σ`, memory `r.d`), and `Sofar` with the blocks
`nb` part (b) took since, live, pairwise apart and apart from the call's own `r.lv`.

- `Mid.leaf`, `Mid.call`: the invariant past a leaf that writes the frame, and past a callee's
  return (`RtPost`);
- `call_safe`, `Leaf.win`: the bytes each keeps; `Mid.block_off`: a block taken is off the
  template's regions, so a callee may write it (`pc_call`'s `Gx`);
- `pc_next`: a leaf at the next template with `Mid`;
- `CopyAt`, `pagesBlk`: the pages' pointers copied to a block, and that block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt inRange_off inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre runRoData)
open ProverX64V3Clmul.Execute.SegRun (RunAt)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **What part (b) fixes at `Ready`**: the runtime and memory there, the call's blocks, `TABLE`;
`IN_TASK`'s address, the bounds' pointer, the `Mem`'s pages' pointer and count, the segments' count;
`Prediction::own`'s four `u32`; the g-power table and its blocks. -/
structure Fx where
  σ : RtState
  d : DataMem
  lv : List Region
  tb : Option GPowHdr
  it : BitVec 64
  bp : BitVec 64
  pt : BitVec 64
  pages : Nat
  segs : Nat
  ow : List Nat
  gh : GPowHdr
  t : GPow

/-- **The objects hold `yp` in the `Mem`'s headers `hm`** (`WalkMem.ObjsAt`, its first witness
named), owning `bl`. -/
def ObjsIn [Kraken.Labels] (c : Ctx) (d : DataMem) (hm : WalkMem.MemHdrs) (yp : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) : Prop :=
  ∃ (hs : ProverAsm.Statement.TranscriptTier.VecHdr) (ent : Nat → BitVec 64 × Nat)
    (hc : ProverAsm.Statement.TranscriptTier.VecHdr) (pcs : Nat) (rh : List WalkMem.RowsHdr)
    (hk : ProverAsm.Statement.TranscriptTier.VecHdr),
    WalkMem.MemFullAt d c.ma hm yp.1 ∧ RunAt d c.ra hs ent hc pcs yp.2.1 ∧
    (∀ i (hi : i < yp.2.1.streams.size), c.K.Entries d (ent i) yp.2.1.streams[i] ∧
      SegWalk.StreamNameIn c.K.reads d (hs.ptr + BitVec.ofNat 64 (40 * i))) ∧
    WordAt d (c.ra + 240#64) 8 (2 ^ 64 - 1) ∧ WalkMem.RowSetAt d (c.ra + 48#64) rh ∧
    ProverAsm.Statement.TranscriptTier.VecHdrAt d c.la hk yp.2.2.size ∧
    c.K.Held d (c.ra + 48#64) c.la es yp.2.2 (WalkMem.rowSetBlocks rh ++ hk.block WalkMem.lanesBytes) ∧
    bl = hm.blocks yp.1 ++ hs.block 40 ++ hc.block 4 ++ WalkMem.rowSetBlocks rh ++
      hk.block WalkMem.lanesBytes ∧
    WalkMem.RowSetForm rh ∧ WalkMem.VecsForm hc hk

/-- **The facts of `Ready` part (b) uses**, for the objects' state `yp`, steps `es`, blocks `bl`. -/
structure FxOk [Host] (c : Ctx) (r : Fx) (yp : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) : Prop where
  sofar : Sofar c r.σ r.lv r.tb r.d
  pre : SegRunPre c.K c.E c.rt c.S r.σ c.plan c.prog c.threads yp es bl r.tb (c.virt r.d)
  env : RunEnv c r.σ r.tb r.d
  disj : ProverAsm.Statement.TranscriptTier.Disjoint r.lv
  segs2 : 2 ≤ r.segs
  segsLt : r.segs < 2 ^ 28
  /-- The page table's block, one of the call's own, holds the pages' pointers. -/
  pt : r.pages ≠ 0 → ∃ cap, (r.pt, 8 * cap) ∈ r.lv ∧ r.pages ≤ cap
  pagesLt : 8 * r.pages < 2 ^ 63
  table : GPowAt r.d (c.ma + 48#64) r.gh r.t
  tableLv : ∀ b ∈ r.gh.blocks r.t, b ∈ r.lv
  /-- The objects, and their blocks among the call's. -/
  objs : ∃ hm : WalkMem.MemHdrs, hm.gh = r.gh ∧ hm.pt.ptr = r.pt ∧ yp.1.g = r.t ∧
    yp.1.pages = r.pages ∧ ObjsIn c r.d hm yp es bl
  blLv : bl.Sublist r.lv
  /-- `IN_TASK`'s address (`PoolAt.it_eq`). -/
  itEq : r.it = c.σ0.tls 0 + addrOf ProverAsm.Runtime.inTaskDtpoffLabel

/-- **The ghosts every cut of part (b) keeps.** -/
structure PG [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) : Prop where
  base : BaseG c r.it g
  got : g 45 = gotAddr "memcpy"
  segs : g 46 = BitVec.ofNat 64 r.segs
  bp : g 47 = r.bp
  len : g 48 = BitVec.ofNat 64 (r.segs + 1)
  pages : g 55 = BitVec.ofNat 64 r.pages
  pt : g 56 = r.pt

/-- The ghosts the edges of part (b) give. -/
def freeG : List Nat := [50, 51, 54, 57, 58, 59, 60, 61]

/-- **The invariant of part (b)**: the blocks `nb` taken since `Ready`, the runtime at `σ'`. -/
structure Mid [Host] (c : Ctx) (r : Fx) (nb : List Region) (σ' : RtState) (g : Nat → BitVec 64)
    (m : MachineData) : Prop where
  ghosts : PG c r g
  df : m.df = false
  go : Go c r.σ r.d σ' m.dmem
  sofar : Sofar c σ' (nb ++ r.lv) r.tb m.dmem
  disj : ProverAsm.Statement.TranscriptTier.Disjoint (nb ++ r.lv)
  new : ∀ b ∈ nb, b ∉ r.σ.live

/-- The block of the pages' pointers' copy at `a`: none without pages. -/
def pagesBlk (n : Nat) (a : BitVec 64) : List Region := if n = 0 then [] else [(a, 8 * n)]

/-- **The pages' pointers copied to `a`**: word `i` is the page table's at `Ready`. -/
def CopyAt (r : Fx) (a : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < r.pages, ∀ v, WordAt r.d (r.pt + BitVec.ofNat 64 (8 * i)) 8 v →
    WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 v

end

public section

/-! ## The ghosts -/

theorem freeG_ge : ∀ x ∈ freeG, 49 < x ∧ x ≠ 55 ∧ x ≠ 56 := by decide

theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    σ.lookup j = none := by
  rw [List.lookup_eq_none_iff]
  intro q hq
  have := h q hq
  simp only [bne_iff_ne, ne_eq]
  omega

section
variable [Kraken.Labels]

/-- **A ghost an edge does not give.** -/
theorem gOf_off {σ : List (Nat × Sym)} {E : Env} {g : Nat → BitVec 64} (hv : ∀ j, E.vars j = g j)
    {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : gOf σ E j = g j := by
  unfold gOf sv
  rw [lookup_none h]
  exact hv j

/-- **A ghost a call does not give.** -/
theorem gC_off {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {E : Env} {d : MachineData}
    {g : Nat → BitVec 64} (hv : ∀ j, E.vars j = g j) {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j)
    (h' : ∀ q ∈ res, q.2 ≠ j) : gC σ res [] E d j = g j := by
  rw [gC_gok σ res [] E d j (Bool.eq_false_iff.mpr fun hc ↦ by
    simp only [exOf, List.map_nil, List.append_nil, List.contains_eq_mem, List.mem_map,
      decide_eq_true_eq] at hc
    obtain ⟨q, hq, e⟩ := hc
    exact h' q hq e)]
  unfold sv
  rw [lookup_none h]
  exact hv j

end

variable [Host] {c : Ctx} {r : Fx}

/-- The shared ghosts, from the same ones. -/
theorem PG.of_eq {g g' : Nat → BitVec 64} (h : PG c r g)
    (he : ∀ j, j < 49 ∨ j = 55 ∨ j = 56 → g' j = g j) : PG c r g' :=
  ⟨Merge.baseG_of_low h.base fun j hj ↦ he j (.inl (by omega)),
    (he 45 (by decide)).trans h.got, (he 46 (by decide)).trans h.segs,
    (he 47 (by decide)).trans h.bp, (he 48 (by decide)).trans h.len,
    (he 55 (by decide)).trans h.pages, (he 56 (by decide)).trans h.pt⟩

theorem PG.edge {g : Nat → BitVec 64} (h : PG c r g) {σ : List (Nat × Sym)} {E : Env}
    (hv : ∀ j, E.vars j = g j) (hσ : ∀ q ∈ σ, q.1 ∈ freeG) : PG c r (gOf σ E) :=
  h.of_eq fun j hj ↦ gOf_off hv fun q hq ↦ by have := freeG_ge _ (hσ q hq); omega

theorem PG.ret {g : Nat → BitVec 64} (h : PG c r g) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {E : Env} {d : MachineData} (hv : ∀ j, E.vars j = g j)
    (hσ : ∀ q ∈ σ, q.1 ∈ freeG) (hr : ∀ q ∈ res, q.2 ∈ freeG) : PG c r (gC σ res [] E d) :=
  h.of_eq fun j hj ↦ gC_off hv (fun q hq ↦ by have := freeG_ge _ (hσ q hq); omega)
    fun q hq ↦ by have := freeG_ge _ (hr q hq); omega

/-! ## The invariant's facts -/

section Mid

variable {nb : List Region} {σ' : RtState} {g : Nat → BitVec 64} {m : MachineData}

/-- A block taken is live. -/
theorem Mid.live (h : Mid c r nb σ' g m) {b : Region} (hb : b ∈ nb ++ r.lv) : b ∈ σ'.live :=
  h.sofar.live_of_lv hb

/-- **The callees' environment** at a cut of part (b). -/
theorem Mid.env (hL : Layout c) {yp : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} (hr : FxOk c r yp es bl) (h : Mid c r nb σ' g m) :
    RunEnv c σ' r.tb m.dmem :=
  h.go.runEnv hL hr.sofar hr.pre hr.env

/-- **Two blocks of the call, one of them taken by part (b) and one its own**, are apart. -/
theorem Mid.apart (h : Mid c r nb σ' g m) {x y : Region} (hx : x ∈ nb) (hy : y ∈ r.lv) :
    Apart x.1 x.2 y.1 y.2 :=
  (List.pairwise_append.mp h.disj.2).2.2 x hx y hy

/-- **A live block of the call's is off the template's regions**: the writable ones
(`live_apart_wrs`), and the read-only ones, data memory at the entry that was neither the
runtime's nor in the caller's blocks (`Sofar.lv_not_entry0`, `Sofar.lv_not_runRo`), and the
runtime's GOT slots. -/
theorem Mid.block_off (hL : Layout c) (h : Mid c r nb σ' g m) {x : Region} (hx : x ∈ nb ++ r.lv)
    (n : Nat) (b : BitVec 64) (k : Nat) (hr : (baseRegions c ++ [(g 45, 8)])[n]? = some (b, k)) :
    ∀ j < k, ¬ InRange x.1 x.2 (b + BitVec.ofNat 64 j) := by
  intro j hj hin
  have hxl := h.live hx
  have hso := h.sofar
  have hlt : n < 14 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [baseRegions] using this
  have hgot : ∀ l ∈ runtimeSyms, (b, k) = (gotAddr l, 8) → False := fun l hl he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hso.got.2.1 x hxl l hl j hj hin
  have hro : ∀ q ∈ runRoData, (b, k) = (addrOf q.1, 16) → False := fun q hq he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hso.lv_not_runRo hL hx hq hj hin
  have he0 : ∀ q ∈ [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)], (b, k) = q →
      False := fun q hq he ↦ by
    subst he
    exact hso.lv_not_entry0 hL hx ⟨_, hq, inRange_base_add hj⟩ hin
  have hw : n ∈ wIdx → False := fun hn ↦ by
    rw [List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt n hn)] at hr
    exact not_out_of_wIdx hn hr hj (Merge.out_of_apart hL (hso.apart.2.2 x hxl).2.1
      (live_apart_wrs hso hxl) hin)
  have e : ∀ y, (baseRegions c ++ [(g 45, 8)])[n]? = some y → (b, k) = y :=
    fun y hy ↦ Option.some.inj (hr.symm.trans hy)
  interval_cases n
  · exact hw (by decide)
  · exact hw (by decide)
  · exact he0 _ List.mem_cons_self (e _ rfl)
  · exact hw (by decide)
  · exact hw (by decide)
  · exact hw (by decide)
  · exact hgot "malloc" (by decide) (e _ rfl)
  · exact hgot "free" (by decide) (e _ rfl)
  · exact hgot "calloc" (by decide) (e _ rfl)
  · exact hgot "bcmp" (by decide) (e _ rfl)
  · exact hro _ List.mem_cons_self (e _ rfl)
  · exact hro _ (List.mem_cons_of_mem _ List.mem_cons_self) (e _ rfl)
  · exact he0 _ (List.mem_cons_of_mem _ List.mem_cons_self) (e _ rfl)
  · exact hgot "memcpy" (by decide) ((e _ rfl).trans (by rw [h.ghosts.got]))

/-- **A live block's byte is outer memory.** -/
theorem Mid.block_out (hL : Layout c) (h : Mid c r nb σ' g m) {x : Region} (hx : x ∈ nb ++ r.lv)
    {p : BitVec 64} (hp : InRange x.1 x.2 p) : Out c p :=
  Merge.out_of_apart hL (h.sofar.apart.2.2 x (h.live hx)).2.1
    (live_apart_wrs h.sofar (h.live hx)) hp

end Mid

/-! ## A leaf -/

/-- **A window of the frame a leaf does not write.** -/
theorem Leaf.win {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d d1 : DataMem}
    {lim : List (Nat × Nat × Nat)} (hl : Leaf c σ lv tb lim d d1) {o n : Nat} (hon : o + n ≤ 2448)
    (hq : ∀ q ∈ lim, q.2.2 ≤ o + 8 ∨ o + n + 8 ≤ q.2.1) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 o) n p) : d1.get? p = d.get? p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hl.frame (o + i) (by omega) fun q hq' ↦ by have := hq q hq'; omega

/-- **The invariant past a leaf** that writes the frame's ranges `lim`, none of the kept bytes. -/
theorem Mid.leaf {nb : List Region} {σ' : RtState} {g g1 : Nat → BitVec 64} {m m1 : MachineData}
    {lim : List (Nat × Nat × Nat)} (h : Mid c r nb σ' g m)
    (hl : Leaf c σ' (nb ++ r.lv) r.tb lim m.dmem m1.dmem) (hdf : m1.df = m.df)
    (hK : ∀ o, KeepO o → ∀ q ∈ lim, q.2.2 ≤ o + 8 ∨ o + 8 < q.2.1) (hg1 : PG c r g1) :
    Mid c r nb σ' g1 m1 :=
  ⟨hg1, hdf.trans h.df, hl.go h.go hK, hl.sofar, h.disj, h.new⟩

omit [Host] in
/-- A template of part (b) as a template of the function. -/
theorem pc_sc (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) :
    pc i regs words (ret := ret) = Serial.sc i regs (pw ++ words) [(45, 8)] [] [13] [] [] ret
      [(gotLabel "memcpy", 13)] [] [] := rfl

/-- **A leaf at the next template**, with the invariant: from `A` to `B` under `σ`, the leaf
writing the frame's ranges `lim0`. -/
theorem pc_next (hL : Layout c) {i i' ret ret' : Nat} {regs regs' : List (Reg64 × Sym)}
    {words words' : List Write} {A B : Cut2} (hAe : A = pc i regs words (ret := ret))
    (hBe : B = pc i' regs' words' (ret := ret')) {g : Nat → BitVec 64}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {nb : List Region} {σ' : RtState}
    (hM : Mid c r nb σ' g st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) {lim0 : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim0 = true) (hl0 : FrLim lim0)
    (hK : ∀ o, KeepO o → ∀ q ∈ lim0, q.2.2 ≤ o + 8 ∨ o + 8 < q.2.1)
    (hpc : st1.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, q.1 ∈ freeG) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 14 S lim = true)
    (hcv : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hP' : Mid c r nb σ' (gOf σ (A.envAt c.k g st.data)) st1.data →
      Leaf c σ' (nb ++ r.lv) r.tb lim0 st.data.dmem st1.data.dmem →
      P' (gOf σ (A.envAt c.k g st.data)) st1.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st1 c.rel := by
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := by
    rw [hAe, pc_regions hM.ghosts.base]; rfl
  have hl := leaf_of hA h0 hM.sofar hm hw hl0
  exact Merge.sc_next hL hM.ghosts.base hA (hBe.trans (pc_sc i' regs' words' ret')) hm hpc
    (fun q hq ↦ by have := freeG_ge _ (hσ q hq); omega) (by rw [hBe]; exact Nat.le_refl _) hok hcv
    (fun q hq ↦ by cases hq)
    (hP' (hM.leaf hl hm.df hK (hM.ghosts.edge (fun _ ↦ rfl) hσ)) hl)

/-! ## A call -/

/-- **A safe byte across a callee** from RSP `R - 8`, off its result `G`. -/
theorem call_safe {σ1 σ2 : RtState} {m1 m2 : MachineData} (hrsp : rspOf m1 = c.R - 8#64)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G Rel m1 m2)
    {p : BitVec 64} (hs : Safe c σ1 m1.dmem p) (hG : ¬ G p) :
    m2.dmem.get? p = m1.dmem.get? p :=
  hpost.2.2.2.1 p fun h ↦ by
    rcases h with h | h | h | h
    · exact hs.1.1 h
    · exact hs.2 (scratchRet_of_scratch (scratch_callee hrsp h))
    · exact hG h
    · exact isSome_isNone hs.1.2 h

/-- **A window of the frame across a callee** from RSP `R - 8`, off its result `G`. -/
theorem call_win {σ1 σ2 : RtState} {lv : List Region} {tb : Option GPowHdr}
    {m1 m2 : MachineData} (hso : Sofar c σ1 lv tb m1.dmem) (hrsp : rspOf m1 = c.R - 8#64)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G Rel m1 m2)
    {o n : Nat} (hon : o + n ≤ 2448) (hG : ∀ i < n, ¬ G (c.R + BitVec.ofNat 64 (o + i)))
    {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 o) n p) :
    m2.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call_frame hso rfl hrsp hpost.2.2.2.1 (by omega) (hG i hi)

/-- **The invariant past a callee's return** from RSP `R - 8`: its result `G` among the bytes the
call writes, none safe at `Ready` but the `Mem`'s table's, none of the frame's kept bytes; the
runtime given nothing, the hole left alone, the blocks `nb2` handed out. -/
theorem Mid.call {nb nb2 : List Region} {σ1 σ2 : RtState} {g g' : Nat → BitVec 64}
    {m1 m2 : MachineData} (h : Mid c r nb σ1 g m1) (henv : RunEnv c σ1 r.tb m1.dmem)
    (hrsp : rspOf m1 = c.R - 8#64) {G : BitVec 64 → Prop}
    (hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G m1 m2)
    (hGw : ∀ p, G p → Wable c (nb ++ r.lv) p) (hGt : ∀ p, G p → Safe c r.σ r.d p → InTab c p)
    (hGF : ∀ o, KeepO o → ¬ G (c.R + BitVec.ofNat 64 o))
    (hgift : ∀ p, σ2.own p → σ1.own p ∨ (m1.dmem.get? p).isNone) (hhole : HoleKept m1 m2)
    (hnb : ∀ b ∈ nb2, Handed (c.S + WalkMem.walkFrame) σ1 σ2 (fun _ ↦ False) m1 m2 b.1 b.2)
    (hlive : ∀ x, x ∈ σ2.live ↔ x ∈ nb2 ∨ x ∈ σ1.live)
    (hd2 : ProverAsm.Statement.TranscriptTier.Disjoint nb2) (hdf : m2.df = false)
    (hg' : PG c r g') : Mid c r (nb2 ++ nb) σ2 g' m2 := by
  have hfresh : ∀ b ∈ nb2, 0 < b.2 ∧ ∀ p, InRange b.1 b.2 p →
      σ1.own p ∨ (m1.dmem.get? p).isNone := fun b hb ↦
    ⟨(hpost.2.2.1.2.2 b ((hlive b).2 (.inl hb))).2.2.2.2.1, fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact ((hnb b hb).2.2 i hi).1.elim .inl fun h ↦ h.elim .inr False.elim⟩
  have hgood : ∀ {b : Region}, b ∈ σ1.live → ∀ {p : BitVec 64}, InRange b.1 b.2 p →
      ¬ (σ1.own p ∨ (m1.dmem.get? p).isNone) := fun hb _ hp hbad ↦ by
    obtain ⟨h1, h2⟩ := live_good h.sofar.apart hb hp
    exact hbad.elim h1 (isSome_isNone h2)
  have hold : ∀ b ∈ nb2, b ∉ σ1.live := fun b hb hl ↦ by
    obtain ⟨h1, h2⟩ := hfresh b hb
    exact hgood hl (inRange_off0 h1) (h2 _ (inRange_off0 h1))
  refine ⟨hg', hdf, h.go.call h.sofar rfl hrsp hpost hGt hGF hgift
      (fun x hx ↦ (hlive x).2 (.inr hx))
      (fun x hx hn ↦ hfresh x (((hlive x).1 hx).resolve_right hn)), ?_, ?_, fun b hb ↦ ?_⟩
  · rw [List.append_assoc]
    exact h.sofar.call rfl (fun q hq ↦ scratch_callee hrsp hq) hGw henv.table.1 hpost hgift hhole
      hnb hlive
  · rw [List.append_assoc]
    refine ⟨fun b hb ↦ (List.mem_append.mp hb).elim (hd2.1 b) (h.disj.1 b),
      List.pairwise_append.mpr ⟨hd2.2, h.disj.2, fun a ha b hb ↦ ?_⟩⟩
    have hbl := h.live hb
    exact apart_of_inRange (hfresh a ha).1 (h.sofar.apart.2.2 b hbl).2.2.2.2.1 fun p h1 h2 ↦
      hgood hbl h2 ((hfresh a ha).2 p h1)
  · rcases List.mem_append.mp hb with hb | hb
    · exact fun hl ↦ hold b hb (h.go.live b hl)
    · exact h.new b hb

/-! ## The pages' pointers' copy -/

omit [Host] in
/-- The copy where memory agrees on its block. -/
theorem CopyAt.keep {a : BitVec 64} {d d' : DataMem} (h : CopyAt r a d)
    (hag : ∀ p, InRegions (pagesBlk r.pages a) p → d'.get? p = d.get? p) : CopyAt r a d' := by
  intro i hi v hv
  have h0 : r.pages ≠ 0 := by omega
  refine (h i hi v hv).of_agree fun j hj ↦ hag _ ⟨(a, 8 * r.pages), ?_, inRange_off (by omega)⟩
  unfold pagesBlk
  rw [ite_eq_right h0]
  exact List.mem_singleton_self _

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
