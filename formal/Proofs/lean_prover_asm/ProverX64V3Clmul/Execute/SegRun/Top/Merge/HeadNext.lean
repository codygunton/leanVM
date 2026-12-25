module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadIn
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailModel
public import ProverX64V3Clmul.Pool.FinishCall.Cut
public import ProverX64V3Clmul.Execute.Ends.Drop
public meta import ProverX64V3Clmul.Execute.Ends.Drop
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s merge (x86-64): from one merge to the next

Part (e), the merge of output `j` done (`OutDone j`, 3620, `.LBB485_566`) to the merge of output
`j + 1` (`MergeHead`, 2241) or, past the last output, to `finish` (`AtFin`, 3625):

- `OutDone j`: `MergeAt` at 3620 with `j + 1` outputs merged, `j + 1` at the frame's word `240` and
  output `j + 1`'s address at `936`. Producer: the merge's second half (`Mid` to 3620), with
  `mergeAll_take_succ` for the model;
- `next_walk`: directives 3620 to 3624 (`176 := 936`, compared with the outputs' end, `104`);
- `outDone_next`: the step; the next merge head comes with its `MergeAt`, so with every fact this
  part carries (the names, the links below `used`, the table, `StreamsOff`);
- `MergeAt.atFin`: `AtFin`, its `AtCut` with `finish`'s facts on the outputs (`FixOuts`):
  `outLow` and `low` from the live blocks' ends (`LiveMapped`) and the kit's read-only data's
  (`RoOff`).

Open hypotheses of `MergeAt.atFin`: `FinSite` (`IN_TASK` clear and the pool's statics off the
frame, `PoolSite`'s), `CountsSpec` (the counts the fixups change are none of the bytes the fixups
read: `HeapParts`' blocks), `RoOff` (the kit's read-only data, constants of the image).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Segment RawTable Over segmentCount segMachine)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt OutHdrs MemAt RunAt outsBlocks)
open ProverAsm.Runtime (SegFixupsAt SegFixupsReads segReg)
open ProverX64V3Clmul.Pool.FinishCall (FixOuts HeadPre)
open ProverAsm.Commit.X64 (InRange.exists)
open NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets leaf_pc cond1 R_sub_add)
open ProverX64V3Clmul.Trace (ofNat_toNat')

@[expose] public section

/-! ## The cut and the walk -/

/-- **`OutDone j` (3620, `.LBB485_566`)**: output `j` merged, the next output's address at `936`. -/
structure OutDone [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  at' : MergeAt c 3620 s t yp p n (j + 1) es' bl own σ tb st
  count : WordAt st.data.dmem (c.R + 240#64) 8 (j + 1)
  next : ∀ ob : BitVec 64, WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat →
    WordAt st.data.dmem (c.R + 936#64) 8 (slot ob (j + 1)).toNat

/-- The word directives 3620 to 3624 write. -/
def nextW : List (Nat × Nat) := [(176, 8)]

/-- The next output is not the outputs' end (`cmpq 104(%rsp), %rax; jne`). -/
def cNext : SBool := (SBool.cmp .eq .W64 (.load 0 944 8) (.load 0 112 8)).not

/-- 3620's shapes: `936` to `176`, then 2241 or past the last output 3625. -/
def nextSp : List LSpec :=
  [⟨[(cNext, true)], .at 2241, [⟨0, 184, 8, .load 0 944 8⟩], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cNext, false)], .at 3625, [⟨0, 184, 8, .load 0 944 8⟩], [(.rsp, .ptr 0 8)]⟩]

/-! ## `finish`'s facts on the outputs -/

/-- Output `k`'s fixups are `fx k`, read in its slot, its blocks or the kit's read-only data. -/
def FixAt [Host] (c : Ctx) (d : DataMem) (ob : BitVec 64) (obl : Nat → List Region)
    (fx : Nat → List (BitVec 64 × Nat)) (k : Nat) (s : Segment) (fp ctrl : BitVec 64)
    (t : RawTable Over) (cp : Nat → BitVec 64) (nch : Nat → Nat) (addr : Nat → BitVec 64) : Prop :=
  SegFixupsAt d (slot ob k) s fp ctrl t cp nch addr (fx k) ∧
    ∀ q, SegFixupsReads (slot ob k) fp ctrl s.fixups.size t.mask cp nch q →
      InRange (slot ob k) outBytes q ∨ InRegions (obl k) q ∨ InRegions c.KS.ro q

/-- The bytes the `L` outputs' fixups read. -/
def FixBytes [Host] (c : Ctx) (d : DataMem) (ob : BitVec 64) (L : Nat) (obl : Nat → List Region)
    (fx : Nat → List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  ∃ k < L, ∃ s fp ctrl t cp nch addr, FixAt c d ob obl fx k s fp ctrl t cp nch addr ∧
    SegFixupsReads (slot ob k) fp ctrl s.fixups.size t.mask cp nch q

/-- **The counts the fixups change** are data memory, none of the bytes the fixups read nor of the
outputs, and end below `2 ^ 64`. -/
def CountsOff [Host] (c : Ctx) (d : DataMem) (ob : BitVec 64) (L : Nat) (obl : Nat → List Region)
    (fx : Nat → List (BitVec 64 × Nat)) : Prop :=
  (∀ k < L, ∀ x ∈ fx k, Mapped d x.1 4) ∧
    (∀ q, FixBytes c d ob L obl fx q ∨ InRange ob (outBytes * L) q → ∀ k < L, ¬ segReg fx k q) ∧
    ∀ q, (∃ k < L, segReg fx k q) → q.toNat + 1 < 2 ^ 64

/-- **`CountsOff` from the outputs' heaps**: a count lies in a chunk of rows, a block of its
output; the fixups read the slot, other blocks (the fixups' `Vec`, the overlay's table, the chunks'
`Vec`s) and the kit's read-only data. Producer: `HeapParts` (`Worker.FixupsReads`, whose reads are
stated block by block) over blocks pairwise apart. **OPEN**. -/
def CountsSpec [Host] (c : Ctx) : Prop :=
  ∀ (d : DataMem) (ob : BitVec 64) (L : Nat) (obl : Nat → List Region)
    (fx : Nat → List (BitVec 64 × Nat)),
    (∀ k < L, ∃ (g : SegOut), ∃ fp ctrl t cp nch addr,
      c.KS.Heap d (slot ob k) (slot ob k + 288#64) (slot ob k + 560#64) g.1 g.2.1 g.2.2 (obl k) ∧
        FixAt c d ob obl fx k g.2.1 fp ctrl t cp nch addr) →
    Disjoint (outsBlocks obl L) →
    (∀ k < L, ∀ b ∈ obl k, Apart b.1 b.2 ob (outBytes * L) ∧ Mapped d b.1 b.2 ∧
      b.1.toNat + b.2 < 2 ^ 64 ∧ ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q) →
    ob.toNat + outBytes * L < 2 ^ 64 → CountsOff c d ob L obl fx

/-- **The kit's read-only data** is not the last address and in none of the function's blocks
`own`: constants of the image, data memory at the entry (`ExecOnceStatics`, `kitRo`). -/
def RoOff [Host] (c : Ctx) (own : List Region) : Prop :=
  ∀ q, InRegions c.KS.ro q → q.toNat + 1 < 2 ^ 64 ∧ ¬ InRegions own q

/-- **`finish`'s head's site**: `IN_TASK` (at `it`) clear, it and `TOPOLOGY` off the frame and each
other, fewer than `2 ^ 32` threads (`PoolSite` at 3625). -/
structure FinSite [Host] (c : Ctx) (it : BitVec 64) (d : DataMem) : Prop where
  frameTopo : Apart (c.R - 8#64) 2456 (addrOf topologyLabel) topoBytes
  frameIt : Apart (c.R - 8#64) 2456 it 1
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  T32 : c.threads < 2 ^ 32
  itW : WordAt d it 1 0
  itTopo : Apart it 1 (addrOf topologyLabel) topoBytes

end

/-! ## The walk -/

section
set_option Elab.async false

sym_walk wNext := run code jumpTargets [2241, 3625] 3620 (init [2456] [(.rsp, .ptr 0 8)])

theorem next_meets : ∃ lv, run code jumpTargets [2241, 3625] 3620
    (init [2456] [(.rsp, .ptr 0 8)]) = some lv ∧ meets lv nextSp = true := ⟨_, wNext, by decide⟩

end

public section

variable [Host] {c : Ctx}

/-- **Directives 3620 to 3624**: from `x` at `936` and `e` at `104`, `x` to `176`, then to 3625 if
`x = e`, else to 2241. -/
theorem next_walk (hp : Placed code c.k) {x e : BitVec 64} {st : MachineState} (hat : c.At 3620 st)
    (hdf : st.data.df = false) (hm : Mapped st.data.dmem (c.R - 8#64) 2456)
    (hnw : NoWrap (c.R - 8#64) 2456) (h936 : WordAt st.data.dmem (c.R + 936#64) 8 x.toNat)
    (h104 : WordAt st.data.dmem (c.R + 104#64) 8 e.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ c.At (if x = e then 3625 else 2241) st' ∧
      st'.data.df = false ∧ Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (InWords c nextW) ∧
      WordAt st'.data.dmem (c.R + 176#64) 8 x.toNat) st := by
  let env : Env := Env.ofMachine st.data [(c.R - 8#64, 2456)] (fun _ ↦ 0)
    (Host.addrOf (c.k + 0)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hm, hnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2456) := rfl
  have hbase : env.base 0 = c.R - 8#64 := Env.base_eq hb0
  have hm0 : Match env (init [2456] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = c.R - 8#64 + BitVec.ofInt 64 8
    exact hat.2.trans (R_sub_add c.R).symm, trivial⟩ trivial trivial trivial
  have l936 : env.load 0 944 8 = x := (frame_load hbase (o := 936) h936).trans (ofNat_toNat' x)
  have l104 : env.load 0 112 8 = e := (frame_load hbase (o := 104) h104).trans (ofNat_toNat' e)
  have hcv : cNext.eval env = !decide (x = e) := by
    show (!CmpOp.apply .eq .W64 (env.load 0 944 8) (env.load 0 112 8)) = _
    rw [l936, l104, eq64_apply]
  -- a leaf with the one write, at `i`
  have leaf : ∀ {i : Nat} {lf : Leaf} {sp : LSpec} {st' : MachineState}, LeafIs lf sp →
      sp.stop = .at i → sp.mem = [⟨0, 184, 8, .load 0 944 8⟩] → (.rsp, .ptr 0 8) ∈ sp.regs →
      lf.Holds env c.k st' → c.At i st' ∧ st'.data.df = false ∧ Kept st.data.dmem st'.data.dmem ∧
        SameOutside st.data.dmem st'.data.dmem (InWords c nextW) ∧
        WordAt st'.data.dmem (c.R + 176#64) 8 x.toNat := by
    intro i lf sp st' his hstop hmem hrsp ⟨hM, _, hpc⟩
    have hmS : lf.S.mem = [⟨0, 184, 8, .load 0 944 8⟩] := his.2.2.1.trans hmem
    refine ⟨⟨leaf_pc his hstop hpc, (his.reg hM hrsp).trans ?_⟩, hM.df.trans hdf, hM.kept_ro hwf,
      fun q hq ↦ ?_, ?_⟩
    · show env.base 0 + BitVec.ofInt 64 8 = c.R
      rw [hbase, R_sub_add]
    · have hin : writesWithin lf.S [(0, 184, 192)] = true := by
        unfold writesWithin
        rw [hmS]
        decide
      refine hM.sameOutside_within hwf hin q ?_
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      rw [List.mem_singleton] at hw
      subst hw
      rw [hb0] at hb
      cases hb
      refine hq ⟨(176, 8), List.mem_cons_self, ?_⟩
      have e1 : (c.R + BitVec.ofNat 64 176).toNat = (c.R - 8#64).toNat + 184 := by
        rw [← frame_add c 176]
        unfold NoWrap at hnw
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 176 + 8) (by decide),
          Nat.mod_eq_of_lt (by omega)]
      unfold NoWrap at hnw
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1]
      dsimp only at h1 h2 ⊢
      omega
    · have h := ProverX64V3Clmul.Execute.Ends.Match.word_written hM (ws := [(0, 184, 8, .load 0 944 8)])
        (by rw [hmS]; decide) List.mem_cons_self hb0 (by decide)
      rw [show BitVec.ofNat 64 184 = BitVec.ofNat 64 (176 + 8) from rfl, frame_add] at h
      have hv : (Sym.load 0 944 8).eval env = x := l936
      rw [hv, Nat.mod_eq_of_lt (show x.toNat < 256 ^ 8 from x.isLt)] at h
      exact h
  refine walk_meets hp next_meets hwf (r := 0) rfl (by decide) hat.1 hm0
    fun sp hsp lf st' his hl ↦ .done _ ?_
  simp only [nextSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · have hc := (cond1 his hl.2.1 rfl).symm.trans hcv
    have hne : x ≠ e := fun h ↦ by simp [h] at hc
    rw [ite_eq_right hne]
    exact leaf his rfl rfl (by simp) hl
  · have hc := (cond1 his hl.2.1 rfl).symm.trans hcv
    have he : x = e := by
      by_contra h
      simp [h] at hc
    rw [ite_eq_left he]
    exact leaf his rfl rfl (by simp) hl

end

public section

variable [Host] {c : Ctx} {σ : RtState} {tb : Option GPowHdr} {s t yp : WalkState GPow}
  {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
  {st : MachineState}

omit [Host] in
/-- The kit's read-only data is of the image `segments::run`'s precondition keeps. -/
theorem walkConsts_image [Kraken.Labels] : ∀ r ∈ SegRun.walkConsts,
    r ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions := fun r hr ↦ by
  have ro : ∀ {x}, x ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunRoRegions →
      x ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions := fun h ↦
    List.mem_append_right _ (List.mem_append_left _ h)
  have im : ∀ {x}, x ∈ WalkMem.roData ++ WalkMem.constRegs ++ errConstRegions →
      x ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions := fun h ↦
    List.mem_append_left _ (List.mem_append_left _ h)
  unfold SegRun.walkConsts at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact im (List.mem_append_left _ (List.mem_append_right _ hr))
      · exact List.mem_append_right _ (List.mem_append_right _ hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ro (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)))
      · exact im (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  · exact im (List.mem_append_right _ hr)

/-- **`RoOff` at any cut** (`Sofar.ro_quiet`), given that the kit's data is not the last address. -/
theorem RoOff.of_sofar {lv : List Region} {d : DataMem} (h : Sofar c σ lv tb d) (hs : ∀ b ∈ own, b ∈ lv)
    (hlow : ∀ q, InRegions c.KS.ro q → q.toNat + 1 < 2 ^ 64) : RoOff c own := fun q hq ↦
  ⟨hlow q hq, fun ⟨b, hb, hin⟩ ↦ by
    obtain ⟨r, hr, hq⟩ := hq
    exact (h.ro_quiet (.inl ⟨r, walkConsts_image r hr, hq⟩)).2.2.2
      (.inr ⟨b, List.mem_append_right _ (hs b hb), hin⟩)⟩

/-- **`AtFin` from `MergeAt`** at 3625 with every output merged. -/
theorem MergeAt.atFin (h : MergeAt c 3625 s t yp p n (segmentCount n c.threads) es' bl own σ tb st)
    (hFin : ∀ it, HeadSlots c it st.data.dmem → FinSite c it st.data.dmem) (hCnt : CountsSpec c)
    (hRo : RoOff c own) : AtFin c s t yp p n es' bl own σ tb st := by
  obtain ⟨s', gs, w, ob, obl, hM⟩ := h.model
  obtain ⟨it, hsl⟩ := h.slots
  have hso := h.base.sofar
  have hF := hFin it hsl
  obtain ⟨v, hv, -⟩ := h.pass
  have h2 := (ProverAsm.Model.Segments.prep_segs hv.prep).1
  have hmg := hM.merged
  rw [← hM.len, List.take_length] at hmg
  -- every output is merged
  have houts : ∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2)
      (∃ x : OutHdrs, OutAt st.data.dmem (slot ob i) x g') ∧
      c.KS.Heap st.data.dmem (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1
        g'.2.2 (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr,
        SegFixupsAt st.data.dmem (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
          InRange (slot ob i) outBytes q ∨ InRegions (obl i) q ∨ InRegions c.KS.ro q := by
    intro i g hg
    have hi : i < segmentCount n c.threads := hM.len ▸ (List.getElem?_eq_some_iff.mp hg).1
    have ho := hM.outs i g hg
    dsimp only at ho ⊢
    rw [ite_eq_left hi] at ho
    exact ⟨ho.1.imp fun _ hx ↦ hx.1, ho.2.1, ho.2.2⟩
  have hbk := hso.apart.2.2 _ (h.ownLive _ hM.own).1
  have hlow : ob.toNat + outBytes * gs.length < 2 ^ 64 := hbk.2.2.2.2.2
  -- the outputs' fixups, one list each
  obtain ⟨fx, hfx⟩ : ∃ fx : Nat → List (BitVec 64 × Nat), ∀ k < gs.length, ∃ (g : SegOut),
      ∃ fp ctrl tt cp nch addr,
      c.KS.Heap st.data.dmem (slot ob k) (slot ob k + 288#64) (slot ob k + 560#64) g.1 g.2.1 g.2.2
        (obl k) ∧ FixAt c st.data.dmem ob obl fx k g.2.1 fp ctrl tt cp nch addr := by
    have hk : ∀ k, ∃ l : List (BitVec 64 × Nat), k < gs.length → ∃ (g : SegOut),
        ∃ fp ctrl tt cp nch addr,
        c.KS.Heap st.data.dmem (slot ob k) (slot ob k + 288#64) (slot ob k + 560#64) g.1 g.2.1
          g.2.2 (obl k) ∧ FixAt c st.data.dmem ob obl (fun _ ↦ l) k g.2.1 fp ctrl tt cp nch addr := by
      intro k
      by_cases hk : k < gs.length
      · obtain ⟨-, hH, l, fp, ctrl, tt, cp, nch, addr, hA, hin⟩ :=
          houts k gs[k] (List.getElem?_eq_getElem hk)
        exact ⟨l, fun _ ↦ ⟨_, fp, ctrl, tt, cp, nch, addr, hH, hA, hin⟩⟩
      · exact ⟨[], fun h ↦ absurd h hk⟩
    choose fx hfx using hk
    exact ⟨fx, hfx⟩
  have hD : ∀ k < gs.length, ∀ b ∈ obl k, Apart b.1 b.2 ob (outBytes * gs.length) ∧
      Mapped st.data.dmem b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 ∧
      ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q := fun k hk b hb ↦ by
    have hbo := hM.held.sub k hk hb
    have hbl := hso.apart.2.2 b (h.ownLive b hbo).1
    exact ⟨apart_of_ne (List.pairwise_append.mp h.disj.2).2.1 hbo hM.own (hM.held.fresh k hk b hb), hbl.1,
      hbl.2.2.2.2.2, fun q hq hr ↦ (hRo q hr).2 ⟨b, hbo, hq⟩⟩
  obtain ⟨c1, c2, c3⟩ := hCnt _ ob gs.length obl fx hfx hM.held.apart hD hlow
  have low_of : ∀ {b : Region}, b ∈ own → ∀ q, InRange b.1 b.2 q → q.toNat + 1 < 2 ^ 64 :=
    fun {b} hb q hq ↦ by
      have hbl := hso.apart.2.2 b (h.ownLive b hb).1
      have hnw := hbl.2.1
      have hend := hbl.2.2.2.2.2
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hq
      omega
  have hfix : FixOuts fx ob gs.length (FixBytes c st.data.dmem ob gs.length obl fx) st.data.dmem := by
    refine ⟨fun k hk ↦ ?_, c1, c2, hbk.1, hlow, fun q hq ↦ ?_⟩
    · obtain ⟨g, fp, ctrl, tt, cp, nch, addr, -, hA⟩ := hfx k hk
      exact ⟨g.2.1, fp, ctrl, tt, cp, nch, addr, hA.1, fun q hq ↦
        ⟨k, hk, g.2.1, fp, ctrl, tt, cp, nch, addr, hA, hq⟩⟩
    · rcases hq with ⟨k, hk, s, fp, ctrl, tt, cp, nch, addr, hA, hq⟩ | hq
      · rcases hA.2 q hq with hq | ⟨b, hb, hq⟩ | hq
        · exact low_of hM.own q (slot_sub hk hq)
        · exact low_of (hM.held.sub k hk hb) q hq
        · exact (hRo q hq).1
      · exact c3 q hq
  have hhead : HeadPre c.R it ob gs.length c.threads st.data.dmem :=
    { frame := h.objs.2.1
      frameNw := h.objs.1.1 (c.R - 8#64, 2456) (by simp)
      frameTopo := hF.frameTopo
      frameIt := hF.frameIt
      topo := c.E.topo _ (c.virt st.data.dmem) _ hso.pool
      topoNw := hF.topoNw
      T32 := hF.T32
      itW := hF.itW
      itNw := by unfold NoWrap; have := it.isLt; omega
      itTopo := hF.itTopo
      wL := hM.num
      wBase := hM.base
      wIt := hsl.inTask
      L63 := by
        have := hbk.2.2.2.1
        dsimp only at this
        unfold outBytes at this
        omega }
  have hcut : SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it ob c.ma c.ra gs.length c.threads fx
      (FixBytes c st.data.dmem ob gs.length obl fx) st.data.dmem := by
    refine ⟨hhead, hfix, s', gs, w, hM.run, rfl, hmg, fun k g hg ↦ (houts k g hg).1, ?_, ?_⟩
    · obtain ⟨hm, -, -, -, -, -, -, hMh, -⟩ := hM.objs
      have hA := hMh.full.mem
      exact ⟨_, _, _, _, ⟨hA.pages, hA.links, hA.used, hA.usedLe, hA.counts⟩⟩
    · obtain ⟨-, hs, ent, hc, pcs, -, -, -, hRn, -⟩ := hM.objs
      exact ⟨hs, ent, hc, pcs, hRn⟩
  exact ⟨h.base, h.pass, h.passE, h.slots, h.env,
    ⟨it, ob, gs.length, fx, _, hcut⟩,
    ⟨s', gs, w, ob, obl, hM.run, hM.len, by rw [hM.len]; omega, hmg, hM.objs,
      fun i g hg ↦ (fun ho ↦ ⟨ho.1, ho.2.1, by
        obtain ⟨fx, fp, ctrl, tt, cp, nch, addr, hA, -⟩ := ho.2.2
        exact ⟨fx, fp, ctrl, tt, cp, nch, addr, hA⟩⟩) (houts i g hg),
      hM.own, hM.held, hM.base, hM.stop, hM.num, hM.held.cap⟩, h.ownLive, h.disj, h.objs⟩

/-- **Part (e)**: from output `j` merged to the next merge head, or past the last output to
`finish`. -/
theorem outDone_next (hp : Placed code c.k) (hL : Layout c) {j : Nat}
    (hO : OutDone c s t yp p n j es' bl own σ tb st)
    (hFin : ∀ it d, HeadSlots c it d → Sofar c σ (bl ++ own) tb d → FinSite c it d)
    (hCnt : CountsSpec c) (hRo : RoOff c own) :
    Eventually (step1 Host.exe) (fun st' ↦
      (j + 1 < segmentCount n c.threads ∧
        MergeAt c 2241 s t yp p n (j + 1) es' bl own σ tb st' ∧
        MergeHead c s t yp p n (j + 1) es' bl own σ tb st') ∨
      (j + 1 = segmentCount n c.threads ∧ AtFin c s t yp p n es' bl own σ tb st')) st := by
  have h := hO.at'
  have hso := h.base.sofar
  obtain ⟨s', gs, w, ob, obl, hM⟩ := h.model
  have hlow : ob.toNat + outBytes * gs.length < 2 ^ 64 :=
    (hso.apart.2.2 _ (h.ownLive _ hM.own).1).2.2.2.2.2
  have hle : j + 1 ≤ gs.length := hM.le
  have hlen := hM.len
  -- the next output's address is the outputs' end exactly past the last one
  have hx : slot ob (j + 1) = ob + BitVec.ofNat 64 (outBytes * gs.length) ↔ j + 1 = gs.length := by
    refine ⟨fun e ↦ ?_, fun e ↦ by rw [← e]; rfl⟩
    have h1 : outBytes * (j + 1) ≤ outBytes * gs.length := Nat.mul_le_mul_left _ hle
    have e1 : (slot ob (j + 1)).toNat = ob.toNat + outBytes * (j + 1) := by
      unfold slot
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := outBytes * (j + 1)) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have e2 : (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat = ob.toNat + outBytes * gs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := outBytes * gs.length) (by omega),
        Nat.mod_eq_of_lt hlow]
    rw [e, e2] at e1
    unfold outBytes at e1
    omega
  refine (next_walk hp h.base.at' h.base.df h.objs.2.1 (h.objs.1.1 (c.R - 8#64, 2456) (by simp))
    (hO.next ob hM.base) hM.stop).mono ?_
  rintro st' ⟨hat, hdf, hk, hs, h176⟩
  have hWb : Below nextW := by decide
  by_cases hlast : j + 1 = gs.length
  · rw [ite_eq_left (hx.mpr hlast)] at hat
    have hA := h.leaf hL hWb (by decide) (by decide) (by decide) hat hdf hk hs
    rw [hlast, hlen] at hA
    exact .inr ⟨hlast.trans hlen, hA.atFin (fun it hsl ↦ hFin it _ hsl hA.base.sofar) hCnt hRo⟩
  · rw [ite_eq_right (fun e ↦ hlast (hx.mp e))] at hat
    have hA := h.leaf hL hWb (by decide) (by decide) (by decide) hat hdf hk hs
    have hj : j + 1 < segmentCount n c.threads := by omega
    refine .inl ⟨hj, hA, hA.head hj (WordAt.of_agree hO.count (frameW_agree hso hWb hs (o := 240)
      (k := 8) (by decide) (by decide))) fun ob' h24 ↦ ?_⟩
    have h24' : WordAt st.data.dmem (c.R + 24#64) 8 ob'.toNat := WordAt.of_agree h24 fun i hi ↦
      (frameW_agree hso hWb hs (o := 24) (k := 8) (by decide) (by decide) i hi).symm
    have eo : ob' = ob := BitVec.eq_of_toNat_eq (h24'.2.symm.trans hM.base.2)
    rw [eo]
    exact h176

end

#guard_axioms next_walk
#guard_axioms MergeAt.atFin
#guard_axioms outDone_next

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
