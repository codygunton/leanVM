import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Entry
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Emits
import ProverX64V3Clmul.Execute.SegRun.Top.FinHeld
import ProverX64V3Clmul.Execute.SegRun.Top.Step
import ProverAsm.Heavy

/-!
# A pass from its launch to the join, in memory

From the entry for the loop (`Entry.lean`), the library gives out the blocks of the dispatch of `pred`: the empty g-power table, the rows of the five serial steps, the outputs, the pages' copy, the bounds and the
prediction's two `Vec`s, and then the blocks that the caller names.

- `blV`, `ownV`: the objects' blocks and the function's own; `fW`: the words of the function's frame;
- **`pass_of`**: a memory in which all of them have their bytes (`PassOf`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open Cells1216 (wf)

/-! ## The empty g-power table -/

theorem new0_eq : GPow.new 0 = Cells1216.tab := by
  rw [Cells1216.tab_eq]
  unfold GPow.new GPow.growTo
  exact ite_eq_right (by decide)

/-- Its blocks. -/
def gN : GPowHdr := ⟨4, 0x12000010#64, ⟨0x12000040#64, 0x12000150#64⟩, ⟨0x12000170#64, 0x12000280#64⟩⟩

def gNB : List Region := [(0x12000010#64, 32), (0x12000040#64, 256), (0x12000150#64, 16), (0x12000170#64, 256), (0x12000280#64, 16)]

theorem new0_sizes : (GPow.new 0).index.slots.size = 16 ∧ (GPow.new 0).coarse.slots.size = 16 ∧ (GPow.new 0).strides.size = 1 := by
  rw [new0_eq, Cells1216.tab_index, Cells1216.tab_coarse, Cells1216.tab_strides]
  exact ⟨Cells1216.index_ok.1, Cells1216.coarse_ok.1, rfl⟩

theorem gN_blocks : gN.blocks (GPow.new 0) = gNB := by
  obtain ⟨h1, h2, -⟩ := new0_sizes
  unfold GPowHdr.blocks
  rw [h1, h2]
  rfl

/-! ## The blocks -/

abbrev roA : BitVec 64 := 0x120002A0#64
abbrev ckA : BitVec 64 := 0x120002D0#64
abbrev obA : BitVec 64 := 0x120602E0#64
abbrev pcA : BitVec 64 := 0x12060780#64
abbrev bpA : BitVec 64 := 0x120607A0#64
abbrev cuA : BitVec 64 := 0x120607D0#64
abbrev dsA : BitVec 64 := 0x120607F0#64

/-- The blocks' sizes, in the order in which they are given out. -/
def passSizes : List Nat := [32, 256, 16, 256, 16, 24, 393216, 1168, 16, 24, 8, 8]

/-- The function's first blocks. -/
def vecB : List Region := [(obA, 1168), (pcA, 16), (bpA, 24), (cuA, 8), (dsA, 8)]

theorem blocks_pass : blocksAt 0x12000000 passSizes = gNB ++ [(roA, 24), (ckA, 393216)] ++ vecB ∧ nexts 0x12000000 passSizes = 0x12060800 := ⟨rfl, rfl⟩

/-- **The objects' blocks**, in the order of `ObjsHeld`. -/
noncomputable def blV : List Region := [(ptA, 16), (pgA 0, 2097152), (pgA 1, 2097152)] ++ gNB ++ [(stA, 40)] ++ [(cnA, 4)] ++ [(roA, 24), (ckA, 393216)]

/-- The headers of the function's own. -/
noncomputable def hdV : Hdrs := ⟨gH, ⟨2, pcA⟩, ⟨1, cuA⟩, ⟨1, dsA⟩, ⟨0, 16⟩, obA, 2, bpA, 3⟩

/-- **The function's own blocks.** -/
noncomputable def ownV : List Region := vecB ++ gH.blocks T0

theorem hdV_all : hdV.all T0 [] = ownV := by
  unfold Hdrs.all
  rw [List.append_nil]
  rfl

/-- They are the blocks given out and those of the entry. -/
theorem lv_perm (ex : List Region) : ((gNB ++ [(roA, 24), (ckA, 393216)] ++ vecB) ++ ex ++ objB).Perm (blV ++ (ownV ++ ex)) := by
  refine List.perm_iff_count.2 fun a ↦ ?_
  simp only [blV, ownV, objB, List.count_append]
  omega

/-! ## The words of the frame -/

section
variable [Host]

/-- A word that the merge writes: 0 before it, where the objects hold iteration 5. -/
def fin (n : Nat) (x : BitVec 64) : BitVec 64 := if n = 5 then 0 else x

/-- **The frame's words** in the call `e`, where the run in the objects is at iteration `n`. Byte 7 is not 0: no buffer of `frame1`. -/
noncomputable def fW (e : SegRun.Top.Ctx) (n : Nat) (j : Nat) : BitVec 64 :=
  if 218 ≤ j ∧ j < 299 then gW gH T0 (j - 218) else
  match j with
  | 0 => BitVec.ofNat 64 (2 ^ 56) | 1 => e.ma | 2 => fin n 2 | 3 => fin n obA | 8 => itOf e | 9 => 2 | 10 => 3 | 13 => fin n (obA + 1168#64) | 14 => bpA | 15 => e.ra | 24 => fin n 2 | 28 => fin n 1 | 32 => fin n dsA | 34 => e.la | 39 => fin n 8 | 40 => e.res
  | 41 => 1 | 42 => cuA | 43 => 1 | 44 => BitVec.ofNat 64 (F 2 + N0 * 2 ^ 32) | 45 => 1 | 46 => dsA | 47 => 1 | 49 => 16 | 52 => 2 | 53 => fin n 2
  | 54 => addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331" | 55 => e.pl | 56 => e.R + 1704#64 | 60 => fin n cuA | 66 => 2 | 67 => obA | 82 => e.ma + 48#64 | 87 => fin n (BitVec.ofNat 64 (N0 + 2 * 2 ^ 32)) | 88 => obA
  | 94 => BitVec.ofNat 64 (wordOf e.m0.dmem (e.pl + 40#64) 8) | 95 => BitVec.ofNat 64 (wordOf e.m0.dmem (e.pl + 16#64) 8) | 96 => BitVec.ofNat 64 (1 + F 5 * 2 ^ 32) | 97 => 2 | 98 => pcA | 99 => 2 | 112 => fin n (BitVec.ofNat 64 (F 2))
  | 121 => e.ma + 728#64 | 122 => e.ma + 696#64 | 123 => 36028797018963966 | 124 => e.ra + 48#64 | 125 => e.ra + 24#64
  | 126 => BitVec.ofNat 64 (wordOf e.m0.dmem (e.pl + 32#64) 8) | 127 => BitVec.ofNat 64 (wordOf e.m0.dmem (e.pl + 8#64) 8)
  | 128 => bpA | 129 => 3 | 130 => e.R + 328#64 | 131 => e.R + 776#64 | 132 => e.R + 768#64 | 133 => e.R + 1744#64 | 134 => e.ra | 135 => e.ra + 24#64 | 136 => e.pl
  | 213 => e.R + 704#64 | 214 => e.R + 1024#64
  | 299 => NativeRustcX64.reg e.m0 .rbx | 300 => NativeRustcX64.reg e.m0 .r12 | 301 => NativeRustcX64.reg e.m0 .r13 | 302 => NativeRustcX64.reg e.m0 .r14 | 303 => NativeRustcX64.reg e.m0 .r15 | 304 => NativeRustcX64.reg e.m0 .rbp | _ => 0

/-! ## The bytes -/

/-- The bytes of the objects' blocks, the pages with the cells of `St k`, the run at iteration `n`. -/
noncomputable def blP (k n : Nat) : List Put :=
  pPuts ptA pgA (cellsK k) ++ gPuts gN (GPow.new 0) ++ [(stA, 40, wf (stW (pl + 288#64) n))] ++ [(cnA, 4, wf fun _ ↦ BitVec.ofNat 64 5)] ++ [(roA, 24, wf (ckW ckA 5)), (ckA, 393216, wf (rowW 0))]

/-- The bytes of the function's own; `f`: those of the outputs. -/
noncomputable def ownP (f : Nat → UInt8) : List Put :=
  [(obA, 1168, f), (pcA, 16, wf pgA), (bpA, 24, wf fun j ↦ BitVec.ofNat 64 (5 + 8 * j)), (cuA, 8, wf fun _ ↦ 2), (dsA, 8, wf fun _ ↦ 1)] ++ gPuts gH T0

/-- The bytes of the objects, the run at iteration `n`. -/
noncomputable def objP (c : SegRun.Top.Ctx) (n : Nat) : List Put :=
  [(c.ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gN (GPow.new 0) N0 2)), (c.ra, 288, wf (raW stA cnA roA 1 1 5 n n)), (c.la, 24, wf fun j ↦ if j = 1 then 8 else 0)]

omit [Host] in
theorem blP_reg (k n : Nat) : (blP k n).map reg = blV := by
  have h : (gPuts gN (GPow.new 0)).map reg = gNB := (gPuts_blocks _ _).trans gN_blocks
  unfold blP blV
  simp only [List.map_append, h]
  rfl

omit [Host] in
theorem ownP_reg (f : Nat → UInt8) : (ownP f).map reg = ownV := rfl

/-! ## The state -/

variable {c : SegRun.Top.Ctx} {σ σ' : RtState} {lv lv' bl : List Region} {tb : Option GPowHdr} {d d' : DataMem}

/-- The order of the blocks says nothing. -/
theorem sofar_perm (so : Sofar c σ lv tb d) (hp : lv.Perm lv') : Sofar c σ lv' tb d := by
  have hm : ∀ b, b ∈ lv' ↔ b ∈ lv := fun b ↦ hp.symm.mem_iff
  exact { so with
    swap := ⟨so.swap.keeps, fun b hb ↦ so.swap.named b ((List.mem_append.1 hb).elim (fun h ↦ List.mem_append_left _ ((hm b).1 h)) (List.mem_append_right _)), so.swap.live⟩
    handed := fun b hb ↦ so.handed b ((hm b).1 hb)
    fresh := fun b hb ↦ so.fresh b ((hm b).1 hb)
    wOk := fun p hw ↦ so.wOk p (hw.imp_right fun ⟨r, hr, h⟩ ↦ ⟨r, (List.mem_append.1 hr).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ ((hm r).1 h), h⟩) }

/-- **The state of the pass** in the call `e`: the blocks `ex` with the bytes `exP` beside the pass's own, the pages with the cells of `St k`, the run at iteration `n`, the outputs with the bytes `f`. -/
structure PassOf (e : SegRun.Top.Ctx) (ex : List Region) (exP : List Put) (k n : Nat) (f : Nat → UInt8) (σ : RtState) (d : DataMem) : Prop where
  so : Sofar e σ (blV ++ (ownV ++ ex)) e.tb0 d
  nodup : (blV ++ (ownV ++ ex)).Nodup
  bytes : ∀ x ∈ blP k n ++ (ownP f ++ exP) ++ objP e n, Has d x
  plan : Has d (pl, 2128, wf pW)
  frame : Has d (e.R, 2440, wf (fW e n))
  ret : ∀ i < 8, d.get? (e.R + 2440#64 + BitVec.ofNat 64 i) = e.m0.dmem.get? (e.R + 2440#64 + BitVec.ofNat 64 i)
  env : RunEnv e σ e.tb0 d ∧ ArgsEnv e σ d

/-! ## The run from the entry -/

/-- The bytes of the frame are on the call's stack. -/
theorem frame_stack {e : SegRun.Top.Ctx} (_ : e.S + segRunFrame ≤ (rspOf e.m0).toNat) {q : BitVec 64} {n : Nat} (hn : n ≤ 2448) (hq : InRange e.R n q) :
    scratchRet e.m0 (e.S + segRunFrame) q ∧ (n ≤ 2440 → scratch e.m0 (e.S + segRunFrame) q) := by
  have hf : 2448 ≤ segRunFrame := by decide
  have hR : e.R = rspOf e.m0 - 2440#64 := rfl
  have := (rspOf e.m0).isLt
  unfold scratchRet scratch InRange at *
  rw [hR] at hq
  constructor
  · bv_omega
  · intro _
    bv_omega

/-- **The frame's words written**: a write of the call's own, off its blocks and its objects. -/
theorem frame_write {e : SegRun.Top.Ctx} (so : Sofar e σ lv tb d) (hL : Layout e) (w : Nat → UInt8) :
    ∃ d3, Sofar e σ lv tb d3 ∧ Has d3 (e.R, 2440, w) ∧ (∀ p, InRange e.R 2440 p → Wable e lv p) ∧ SameOutside d d3 (InRange e.R 2440) ∧ Kept d d3 ∧
      ∀ x : Put, reg x ∈ lv ∨ reg x ∈ objRegions e → Has d x → Has d3 x := by
  have hrsp : e.S + segRunFrame ≤ (rspOf e.m0).toNat := so.rtPre.1.1
  have g3 : ∀ q, (writeBytes d e.R w 2440).get? q = if (q - e.R).toNat < 2440 then some (w (q - e.R).toNat) else d.get? q := fun q ↦ get?_writeBytes _ _ _ _ 2440 (by decide)
  have hW : ∀ p, InRange e.R 2440 p → Wable e lv p := fun p hp ↦ .inl ((frame_stack hrsp (by decide) hp).2 (by decide))
  have hso3 : SameOutside d (writeBytes d e.R w 2440) (InRange e.R 2440) := fun q hq ↦ (g3 q).trans (ite_eq_right hq)
  have hk3 : Kept d (writeBytes d e.R w 2440) := kept_writeBytes _ _ _ _
  refine ⟨_, so.write hW hso3 hk3, fun i hi ↦ (g3 _).trans ?_, hW, hso3, hk3, fun x hx h i hi ↦ ?_⟩
  · have hi : i < 2440 := hi
    have e0 : (e.R + BitVec.ofNat 64 i - e.R).toNat = i := by bv_omega
    show (if (e.R + BitVec.ofNat 64 i - e.R).toNat < 2440 then _ else _) = _
    rw [e0, ite_eq_left hi]
  · have h2 : NoWrap x.1 x.2.1 := hx.elim (fun hx ↦ (so.apart.2.2 _ (so.live_of_lv hx)).2.1) fun hx ↦ hL.objs_noWrap _ hx
    have hr : InRange x.1 x.2.1 (x.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    have hsc : ¬ scratchRet e.m0 (e.S + segRunFrame) (x.1 + BitVec.ofNat 64 i) := by
      rcases hx with hx | hx
      · exact (so.live_safe (so.live_of_lv hx) hr).2
      · exact fun hs ↦ ProverAsm.Runtime.not_inRange_both (so.objsOff _ hx) h2 so.stack_noWrap hr hs
    exact (hso3 _ fun h ↦ hsc (frame_stack hrsp (by decide) h).1).trans (h i hi)

section
variable {tls : BitVec 64} {off Sw : Nat} {xb : List Region}

/-- What the serial part takes at the entry for the loop. -/
theorem EntryOf.lib (R : Real c tls off Sw) (E : EntryOf c σ xb d) : Leave.StartPre (call2 c σ d) ∧ Serial.Lib (call2 c σ d) := by
  have hS := E.ok.start R.start R.layout
  exact ⟨hS, Serial.lib_of_entry (.inl R.lib.code) hS (fun _ h ↦ h) (by show NoWrap pl 48; unfold NoWrap; decide) R.topo R.aligned R.runtime.1 (by show c.rt.budget ≤ c.S; rw [R.stack]; omega)⟩

/-- **The state of the pass.** `exS`: the sizes of the other blocks; `Q`: a fact on the pool; `full`: the rest of the heap is given out too; without it the heap from there on is the library's. -/
theorem pass_of (R : Real c tls off Sw) (E : EntryOf c σ xb d) {Q : RtState → List Region → DataMem → Prop} (K : Carried (call2 c σ d) Q) (q0 : Q σ objB d) (full : Bool) (h1 : full = true → σ.tls 1 = 0) (k n : Nat) (f : Nat → UInt8) (exS : List Nat) (exP : List Put) (h0 : ∀ n ∈ exS, 0 < n) (hn : nexts 0x12060800 exS ≤ 0x1fffff00)
    (hx : exP.map reg = blocksAt 0x12060800 exS) : ∃ σ' d', PassOf (call2 c σ d) (blocksAt 0x12060800 exS) exP k n f σ' d' ∧ Q σ' (blV ++ (ownV ++ blocksAt 0x12060800 exS)) d' ∧ (full = true → ProverAsm.Witness.StopRun.Full d') ∧
      (full = false → HeapInv σ' d' (nexts 0x12060800 exS)) ∧ ∀ p, (d'.get? p).isSome → (d.get? p).isSome := by
  obtain ⟨hS, L⟩ := E.lib R
  have hL := L.layout
  have hbd := E.bytes
  have hb := E.heap
  have hinv : ∀ {σ' d' h}, HeapInv σ' d' h → (call2 c σ d).rt.Inv σ' d' := fun h ↦ by
    obtain ⟨_, e⟩ := R.rt
    show c.rt.Inv _ _
    rw [e]
    exact ⟨_, h⟩
  have hnd : objB.Nodup := E.ok.apart
  have hm0 : ∀ q, (call2 c σ d).m0.dmem.get? q = d.get? q := fun _ ↦ rfl
  have so0 : Sofar (call2 c σ d) σ objB c.tb0 d := Leave.Sofar.entry hS
  have htab : DlogTableAt σ d c.tb0 := hS.table.1
  have hdisj := (List.pairwise_append.1 hS.disj.2).1
  obtain ⟨env1, env2⟩ := SegRunPre.env (own := []) L.kit R.aligned (sofar_perm so0 (.of_eq (List.append_nil _).symm)) hS.toSegRunPre
  have e1 : blocksAt 0x12000000 (passSizes ++ exS) = (gNB ++ [(roA, 24), (ckA, 393216)] ++ vecB) ++ blocksAt 0x12060800 exS := by
    rw [blocksAt_append, blocks_pass.1, blocks_pass.2]
  have e2 : nexts 0x12000000 (passSizes ++ exS) ≤ 0x1fffff00 := by
    rw [nexts_append, blocks_pass.2]
    exact hn
  have e3 : ∀ n ∈ passSizes ++ exS, 0 < n := fun n hn ↦ (List.mem_append.1 hn).elim (fun h ↦ (by decide : ∀ n ∈ passSizes, 0 < n) n h) (h0 n)
  obtain ⟨he, σ', d1, G, hfull, hpart⟩ : ∃ he σ' d1, Granted σ σ' d d1 he (blocksAt 0x12000000 (passSizes ++ exS)) ∧ (full = true → he = 536870912 ∧ σ'.tls 1 = 0) ∧
      (full = false → he = nexts 0x12060800 exS) := by
    obtain ⟨σ', d1, G⟩ := granted (passSizes ++ exS) σ d _ hb so0.apart so0.got e3 e2
    cases full with
    | false => exact ⟨_, σ', d1, G, nofun, fun _ ↦ by rw [nexts_append, blocks_pass.2]⟩
    | true =>
      have ht : σ'.tls 1 = 0 := (congrFun G.threads.1 1).trans (h1 rfl)
      obtain ⟨σ2, d2, G2⟩ := granted_full G ht (by omega)
      exact ⟨_, σ2, d2, G2, fun _ ↦ ⟨rfl, (congrFun G2.threads.1 1).trans (h1 rfl)⟩, nofun⟩
  have nd := blocksAt_nodup _ 0x12000000 e3 e2
  rw [e1] at G nd
  obtain ⟨so1, st1, hlv⟩ := give so0 htab G (hinv G.inv)
  have hp := lv_perm (blocksAt 0x12060800 exS)
  have nd2 : (blV ++ (ownV ++ blocksAt 0x12060800 exS)).Nodup := hp.nodup_iff.1 (List.nodup_append.2 ⟨nd, hnd, fun a ha b hb e ↦ by
    subst e
    have hl := so0.live_of_lv hb
    have hp := (so0.apart.2.2 a hl).2.2.2.2.1
    exact so0.apart.1 a hl 0 hp (G.from' a ha 0 hp)⟩)
  have s1 := K q0 so0 st1 so1 hlv
  have so1' := sofar_perm so1 hp
  have s1' := K.perm s1 so1 so1' fun b hb ↦ hp.symm.mem_iff.1 hb
  generalize hex : blocksAt 0x12060800 exS = ex at *
  have hreg : (blP k n ++ (ownP f ++ exP)).map reg = blV ++ (ownV ++ ex) := by rw [List.map_append, List.map_append, blP_reg, ownP_reg, hx]
  obtain ⟨so2, hbt, hso, hk⟩ := puts (lb := blP k n ++ (ownP f ++ exP)) (lo := objP (call2 c σ d) n) so1' hL hdisj (fun x hx ↦ hreg ▸ List.mem_map_of_mem hx) (hreg ▸ nd2) rfl
  have s2 := K.write s1' so1' so2 (fun _ h ↦ .inr h) hso hk
  have hun : ∀ p, ((putAll d1 (blP k n ++ (ownP f ++ exP) ++ objP (call2 c σ d) n)).get? p).isSome → (d.get? p).isSome := fun p hp ↦ by
    have h1 : (d1.get? p).isSome := by
      by_cases hw : InRegions (objRegions (call2 c σ d) ++ (blV ++ (ownV ++ ex))) p
      · exact (so1'.wOk p (.inr hw)).2.2.2.2
      · exact hso p hw ▸ hp
    cases h : d.get? p with
    | some _ => rfl
    | none =>
      rw [G.unm p (by rw [h]; rfl), h] at h1
      cases h1
  generalize putAll d1 (blP k n ++ (ownP f ++ exP) ++ objP (call2 c σ d) n) = d2 at so2 hbt hso hk s2 hun
  have hrsp : (call2 c σ d).S + segRunFrame ≤ (rspOf (call2 c σ d).m0).toNat := so2.rtPre.1.1
  obtain ⟨d3, so3, hfr, hW, hso3, hk3, hcarry⟩ := frame_write so2 hL (wf (fW (call2 c σ d) n))
  have s3 := K.write s2 so2 so3 hW hso3 hk3
  have inv3 : HeapInv σ' d3 he := (G.inv.frame fun p hp ↦ hso p fun hw ↦ (so1'.wOk p (.inr hw)).1 hp).frame fun p hp ↦ hso3 p fun hw ↦ (so2.wOk p (hW p hw)).1 hp
  -- a byte that no write touches
  have out : ∀ q, ¬ σ.own q → ¬ InRegions (objRegions (call2 c σ d) ++ (blV ++ (ownV ++ ex))) q → ¬ InRange (call2 c σ d).R 2440 q → d3.get? q = d.get? q := fun q q1 q2 q3 ↦
    (hso3 q q3).trans ((hso q q2).trans (G.same q q1))
  have ro : ∀ q, RoByte (call2 c σ d) q → d3.get? q = d.get? q := fun q hq ↦ (so3.image q hq).2.2
  have tabq : ∀ q, TableMem c.tb0 q → d3.get? q = d.get? q := fun q hq ↦
    have w : ¬ Wable (call2 c σ d) (blV ++ (ownV ++ ex)) q := fun hw ↦ (so3.wOk q hw).2.1 hq
    out q (table_good htab so0.apart hq).1 (fun h ↦ w (.inr h)) fun h ↦ w (hW q h)
  have hbt3 : ∀ x ∈ blP k n ++ (ownP f ++ exP) ++ objP (call2 c σ d) n, Has d3 x := fun x hx ↦ hcarry x ((List.mem_append.1 hx).elim (fun hx ↦ .inl (hreg ▸ List.mem_map_of_mem hx))
    fun hx ↦ .inr (List.mem_of_mem_tail (show reg x ∈ (objRegions (call2 c σ d)).tail from List.mem_map_of_mem (f := reg) hx))) (hbt x hx)
  have wk : ∀ i < 8, ∀ w : Nat → BitVec 64, wf w (728 + i) = UInt8.ofNat ((w 91).toNat / 256 ^ i) := fun i hi w ↦ by
    show UInt8.ofNat ((w ((728 + i) / 8)).toNat / 256 ^ ((728 + i) % 8)) = _
    rw [show (728 + i) / 8 = 91 by omega, show (728 + i) % 8 = i by omega]
  refine ⟨σ', d3, {
    so := so3
    nodup := nd2
    bytes := hbt3
    plan := has_plR (hbd _ (by simp [newPuts])) fun q hq ↦ ro q (.inr (.inl hq))
    frame := hfr
    ret := fun i hi ↦ ?_
    env := ⟨RunEnv.next so0 env1 so3 (so3.table _ htab).1 L.kit fun q hq ↦ ?_, (env2.swap fun q hq ↦ .inl (G.own q hq)).agree fun q hq ↦
      ro q (constRead_ro (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))⟩ }, s3, fun hf ↦ by
      obtain ⟨rfl, ht⟩ := hfull hf
      exact ProverAsm.Witness.StopRun.full_of_inv inv3 ht, fun hf ↦ hpart hf ▸ inv3, fun p hp ↦ hun p (by
      by_cases hw : InRange (call2 c σ d).R 2440 p
      · exact (so2.wOk p (hW p hw)).2.2.2.2
      · exact hso3 p hw ▸ hp)⟩
  · have hin : InRange (call2 c σ d).R 2448 ((call2 c σ d).R + 2440#64 + BitVec.ofNat 64 i) := by unfold InRange; bv_omega
    have hsc := (frame_stack hrsp (by decide) hin).1
    refine out _ (so0.rtPre.2.2.2.1 _ hsc) (fun ⟨r, hr, h⟩ ↦ ?_) (by unfold InRange; bv_omega)
    rcases List.mem_append.1 hr with hr | hr
    · exact ProverAsm.Runtime.not_inRange_both (so3.objsOff _ hr) (hL.objs_noWrap _ hr) so3.stack_noWrap h hsc
    · exact (so3.live_safe (so3.live_of_lv hr) h).2 hsc
  · rcases hq with hq | hq
    · exact tabq q hq
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      have e0 : (call2 c σ d).ma + 728#64 + BitVec.ofNat 64 i = (call2 c σ d).ma + BitVec.ofNat 64 (728 + i) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have a1 := hbt3 ((call2 c σ d).ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gN (GPow.new 0) N0 2)) (by simp [objP]) (728 + i) (by show 728 + i < 768; omega)
      have a2 := hbd (c.ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gH T0 N0 0)) (by simp [objPuts]) (728 + i) (by show 728 + i < 768; omega)
      rw [e0]
      refine a1.trans (Eq.trans ?_ a2.symm)
      dsimp only
      rw [wk i hi, wk i hi]
      rfl

end

end

#guard_axioms pass_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
