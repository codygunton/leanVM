module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ArgsPre
public import ProverAsm.Witness.X64.Lanes.Call

/-!
# The segment worker (x86-64): `Prediction::args`' call

`preArgs_step`: from `preArgs`, the call of `Prediction::args(a)` (`ArgsSpec` with
`S - argsFrame` bytes of stack, its precondition by `argsPre_of`) returns to `postArgs` with the
seeds' table at the frame's slot (`SeedsAt`), its block live (`PpB`), or the run stops.

- `gArgs_keep`: the call's ghosts but the table's four words (61 to 64) are the cut's;
- `Mid.block_same`: a block of the segment keeps its bytes across a call that writes the slot;
- `callEff_gift`: the call's effect, the slot among the bytes it may write (`argsLim`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec ArgsPost argsFrame cellTableBlock SeedTableAt)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

section

/-! ## The call's ghosts -/

variable {T : Type} [Kraken.Labels] {c : Call T}

/-- The call's ghosts but the seeds' table's words are the cut's. -/
theorem gArgs_keep {env : Env} {d : MachineData} {j : Nat} (h1 : j ≠ 61)
    (h2 : j ≠ 62) (h3 : j ≠ 63) (h4 : j ≠ 64) : gC [] [] argsRes env d j = env.vars j := by
  have hn : argsRes.find? (fun q ↦ q.2.2 == j) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    simp only [argsRes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp at he <;> omega
  simp only [gC, hn, List.find?_nil]
  rfl

/-- **The seeds' table's slot is among the bytes `Prediction::args` may write** (`argsLim`). -/
theorem slot_lim (he : c.Entry) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {a : BitVec 64}
    (h : InRange c.seedsA 32 a) : InLim env argsLim a := by
  obtain ⟨-, h2, -, h4⟩ := he.ok.rsp_toNat
  have h2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
  have hF : workerFrame = 2096 := rfl
  have e : c.seedsA.toNat = c.fr.base.toNat + 192 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e] at h
  exact ⟨(0, 192, 224), List.mem_singleton_self _, c.fr.base, frameSize + 8, h0,
    by dsimp only; omega, by dsimp only; omega⟩

/-- **A call into the runtime given bytes it may write** (`G` in `clim`) from a worker's cut, every
region of the cut clean or within a block of `bl`. -/
theorem callEff_gift (he : c.Entry) {σ' σ'' : RtState} {bl : List Region} {d1 d2 : MachineData}
    (hrt : c.fr.RtNow σ' bl d1) (hd : rspOf d1 = c.fr.base) (hk0 : Kept c.m0.dmem d1.dmem)
    {G : BitVec 64 → Prop} (hpost : RtPost c.rt c.S σ' σ'' G d1 d2) (hk2 : Kept d1.dmem d2.dmem) {E : Env}
    {clim : List (Nat × Nat × Nat)} (hGl : ∀ a, G a → InLim E clim a)
    (hregs : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      c.fr.Clean b n ∨ ∃ q ∈ bl, ∀ i < n, InRange q.1 q.2 (b + BitVec.ofNat 64 i))
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff E c.Out c.m0 B g' p clim (c.fr.rtFoot σ' d1 fun _ ↦ False) d1 d2 :=
  CallEff.mono (CallEff.full (Fr.callEff_gift he.ok hrt hd hk0.toRel hpost hGl hmapped fun r b n hr i hi ↦ by
    rcases hregs r b n hr with hc | ⟨q, hq, hw⟩
    · exact ⟨Fr.not_own_clean hrt.own hc hi, he.ok.not_scratch_clean hd hc hi⟩
    · obtain ⟨j, hj, hje⟩ := inRange_addr (hw i hi)
      rw [hje]
      exact ⟨hrt.at'.2.1.1 q ((hrt.live q).mpr (.inl hq)) j hj, fun h ↦
        ((hrt.handed q hq).2.2 j hj).2.2 (he.ok.scratch_sub hd (scratch_ret h))⟩) hk2)
    fun _ h ↦ .inl h

variable [GPowTable T] [SharedGPowTable T]

/-- **A block of the segment keeps its bytes** across a call from the frame's base that writes
on the worker's stack (`G`). -/
theorem Mid.block_same (he : c.Entry) {cc : Nat} {σ' σ'' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d1 d2 : MachineData} (h : Mid c cc σ' bl xb F d1)
    (hd : rspOf d1 = c.fr.base) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → scratchRet c.m0 (c.S + workerFrame) a)
    (hpost : RtPost c.rt c.S σ' σ'' G d1 d2) {b : Region} (hb : b ∈ xb) :
    ∀ i < b.2, d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
  fun i hi ↦ hpost.2.2.2.1 _ fun hf ↦ by
    have hb' : b ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hb
    rcases hf with hf | hf | hf | hf
    · exact h.rt.at'.2.1.1 _ ((h.rt.live _).mpr (.inl hb')) i hi hf
    · exact ((h.rt.handed _ hb').2.2 i hi).2.2 (he.ok.scratch_sub hd (scratch_ret hf))
    · exact ((h.rt.handed _ hb').2.2 i hi).2.2 (hG _ hf)
    · have := (h.rt.handed _ hb').1 i hi
      rw [Option.isNone_iff_eq_none.mp hf] at this
      cases this

end

/-! ## The step -/

variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **`Prediction::args(a)`' call**: from `preArgs`, to `postArgs` with the seeds' table at the
frame, or a stop. -/
theorem preArgs_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hS : argsFrame ≤ c.S)
    (hargs : ArgsE ρ c.rt (c.S - argsFrame)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 8) preArgs (PpA c) g st) : Goal k ρ c 8 g st := by
  obtain ⟨cc, cb, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hsp, hcurs⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hok, hcv, hrsp, hrdi0, hrsi0, hrdx0, hwr⟩ := ok_preArgs
  set E := preArgs.envAt k g st.data with hE
  have h0 := region0 (B := preArgs) rfl hA
  have h9 : E.regions[9]? = some (c.E.pr, 96) := by
    show (preArgs.regions g)[9]? = _
    rw [seg_regions (B := preArgs) rfl g (by decide), head0_get9, hg.pr]
  have hcc : cc < c.bs.length := Nat.lt_trans hhi he.hi
  have hka : c.ka cc < 2 ^ 64 := by
    have := wordAt_lt8 (he.bounds cc hcc)
    simpa [Call.ka, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcc] using this
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hg hhi) wPreArgs ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wPreArgs.S0 st1.data := hm
  have hbase : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = c.seedsA := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi0,
      show (Sym.ptr 0 192 : Sym) = Sym.ptr 0 ((192 : Nat) : Int) from rfl, eval_ptr h0]
  have hrsi : reg st1.data .rsi = c.E.pr := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi0,
      show (Sym.ptr 9 0 : Sym) = Sym.ptr 9 ((0 : Nat) : Int) from rfl, eval_ptr h9]
    exact BitVec.add_zero _
  have hrdx : (reg st1.data .rdx).toNat = c.ka cc := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx0]
    show (g 30).toNat = _
    rw [hg.a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hka]
  have hmid1 := hmid.leaf he hlo hhi (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf hwr)
  have hpre := argsPre_of he hmid1 hbase hρ.fits.few hhi hS (hm.df.trans hdf) hrdi hrsi hrdx
  have hin : ArgsIn ρ (c.S - argsFrame) σ' c.p c.ha st1.data := by
    have hF : ∀ a, InRange c.seedsA 32 a → scratchRet c.m0 (c.S + workerFrame) a := fun a h ↦ he.ok.frame_scratch (slot_in he h).2
    refine ⟨by rw [Nat.sub_add_cancel hS]; exact hρ.onStk he hbase, ?_, ?_, ?_, ?_, fun q hq ↦ ?_, ?_, hρ.fits.few⟩
    · rw [hrdi]; exact fun d q hq ↦ hρ.ok.stk d q (hρ.stk q (hF q hq))
    · rw [hrsi]; exact fun d q hq ↦ hρ.reads d q ⟨_, Call.pr_mem, hq⟩
    · exact fun d q hq ↦ hρ.reads d q ⟨(c.ha.ptr, 48 * c.p.args.length), by simp [Call.reads, workerReads], hq⟩
    · exact fun d q hq ↦ hρ.reads d q ⟨_, Call.empty_mem, hq⟩
    · intro d p hp
      refine hρ.reads d p ⟨(addrOf q.1, q.2.length), ?_, ?_⟩
      · simp only [Call.reads, workerReads, List.mem_append, List.mem_map]
        exact .inr ⟨q, List.mem_append_left _ hq, rfl⟩
      · have : ∀ q ∈ Args.argsConsts, q.2.length = 16 := by decide
        rw [show (addrOf q.1, q.2.length).2 = 16 from this q hq]; exact hp
    · rw [Nat.sub_add_cancel hS, hrdi]
      exact hρ.thaw he hhi.le hmid1.rt hmid1.kept hmid1.table hbase fun a h ↦
        ⟨fun hf ↦ (foot_facts he hhi.le hmid1.rt hmid1.kept hf).2.2 (hF a h), .inr (hF a h)⟩
  refine (At2.callSR (H' := heap c 9) (P' := PpB c) hA hm hpc
    (hargs σ' c.p c.hc c.hd c.ha) ⟨hpre, hin⟩ rfl (σ := []) (res := []) (resM := argsRes) (p := 16)
    (lim := lim0) (clim := argsLim) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False) hok fun st2 hpost ↦ ?_).monoR fun st2 h ↦
      h.elim (fun h ↦ .inr ⟨9, _, h, μ_lt (by decide) (by decide) (by decide) (by decide)
        (by decide) (gArgs_keep (by decide) (by decide) (by decide) (by decide))⟩)
        fun h ↦ .inl (.inr h)
  obtain ⟨σ'', ctrl, t, hpost, hdf2, hhA, hown, hseed, hblk⟩ := hpost
  rw [Nat.sub_add_cancel hS, hrdi] at hpost
  have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid1.rt.at'.1 hpost
  rw [hrdi, hrdx] at hseed
  rw [Nat.sub_add_cancel hS] at hblk
  set g2 := gC [] [] argsRes E st2.data with hg2
  have hkeep : ∀ j ∈ keepIdx, g2 j = g j := fun j hj ↦ by
    have hrdiI : Reg64.rdi.idx < 61 := by decide
    simp only [keepIdx, List.mem_cons, List.not_mem_nil, or_false] at hj
    exact gArgs_keep (by omega) (by omega) (by omega) (by omega)
  have hg' : Ghosts c g2 cc := hg.keep hkeep
  have k2 : ∀ j, j < 61 ∨ 64 < j → g2 j = g j := fun j hj ↦
    gArgs_keep (by omega) (by omega) (by omega) (by omega)
  have hGs : ∀ a, InRange c.seedsA 32 a → scratchRet c.m0 (c.S + workerFrame) a := fun a h ↦
    he.ok.frame_scratch (slot_in he h).2
  -- the seeds' table's words
  have hw : ∀ o j, (0, o, j) ∈ argsRes → g2 j = word st2.data.dmem (c.fr.base + BitVec.ofNat 64 o) :=
    fun o j hq ↦ by
      simp only [argsRes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        true_and] at hq
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · show word _ (E.base 0 + _) = _
          rw [Env.base_eq h0]
  have hsA : ∀ o : Nat, c.seedsA + BitVec.ofNat 64 o = c.fr.base + BitVec.ofNat 64 (192 + o) :=
    fun o ↦ addr_add _ _ _
  have hwd : ∀ o j v, (0, 192 + o, j) ∈ argsRes →
      WordAt st2.data.dmem (c.seedsA + BitVec.ofNat 64 o) 8 v → g2 j = BitVec.ofNat 64 v :=
    fun o j v hq hv ↦ by
      rw [hw _ _ hq, ← hsA]
      exact ProverAsm.Runtime.word_of_wordAt hv
  have g61 : g2 61 = ctrl := by
    rw [hwd 0 61 ctrl.toNat (by simp [argsRes]) (by
      simpa using hseed.1.ptr)]
    simp
  have g62 : g2 62 = BitVec.ofNat 64 t.mask := hwd 8 62 _ (by simp [argsRes]) hseed.1.mask
  have g63 : g2 63 = BitVec.ofNat 64 t.growth := hwd 16 63 _ (by simp [argsRes]) hseed.1.growth
  have g64 : g2 64 = BitVec.ofNat 64 t.items := hwd 24 64 _ (by simp [argsRes]) hseed.1.items
  have hpg' : PredG c g2 := ⟨(k2 39 (by omega)).trans hpg.n, hpg.nlt,
    (k2 108 (by omega)).trans hpg.nf, (k2 109 (by omega)).trans hpg.dnf,
    (k2 110 (by omega)).trans hpg.fp, (k2 111 (by omega)).trans hpg.stride⟩
  have hsp' : SpillG c g2 := ⟨(k2 106 (by omega)).trans hsp.fp, (k2 107 (by omega)).trans hsp.stride⟩
  have hcurs' : Curs c g2 cc cb st2.data.dmem := by
    rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
    · exact .inl ⟨hn0, (k2 41 (by omega)).trans h41, (k2 42 (by omega)).trans h42, rfl⟩
    · have hq : (g 41, c.blk) ∈ [(g 42, c.blk), (g 41, c.blk)] := by simp
      have hfil1 := filled_frame he hmid hq h0 (hm.sameOutside_within hA.wf hwr) (le_refl _) hfil
      refine .inr ⟨hpos, by rw [k2 41 (by omega)]; exact h41, by rw [k2 42 (by omega)]; exact h42,
        rfl, ?_⟩
      rw [k2 41 (by omega)]
      exact hfil1.keep fun i hi ↦ Mid.block_same he hmid1 hbase hGs hpost hq i
        (by simp only [Call.blk]; omega)
  have hG : ∀ a, InRange c.seedsA 32 a → c.fr.Heapish a ∨ scratch c.m0 (c.S + workerFrame) a :=
    fun a h ↦ .inr (slot_in he h).1
  have hGf : ∀ a, InRange c.seedsA 32 a → ¬DoneFoot c cc bl a := fun a h hf ↦
    (foot_facts he hhi.le hmid1.rt hmid1.kept hf).2.2 (hGs a h)
  have hregs : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      c.fr.Clean b n ∨ ∃ q ∈ cb ++ doneBlocks bl c.lo cc, ∀ i < n,
        InRange q.1 q.2 (b + BitVec.ofNat 64 i) := fun r b n hr ↦ .inl (by
    have hr16 : r < 16 := by
      have := regions_lt (B := preArgs.toCut) hr
      simpa [preArgs, entryRs, envRs] using this
    rcases Nat.lt_or_ge r 15 with h15 | h15
    · exact (seg_clean he hbg hg hhi (b := b) (n := n) (by
        rw [← seg_regions (B := preArgs) rfl g h15]; exact hr)).1
    · have : r = 15 := by omega
      subst this
      have hb : E.regions[15]? = some (g 32, 24) := by
        show (preArgs.regions g)[15]? = _
        rw [Cut.regions_get]; rfl
      rw [hb, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg.pv]
      exact he.read_clean Call.pv_mem)
  have hInS : ∀ sb, c.fr.RtNow σ'' ((sb ++ cb) ++ doneBlocks bl c.lo cc) st2.data →
      (∀ b ∈ sb ++ cb, ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i)) →
      (ProverAsm.Statement.TranscriptTier.Disjoint (sb ++ cb) ∧ ∀ b ∈ sb ++ cb, 0 < b.2) →
      InSeg c g2 cc (sb ++ cb) (F0 c) st2.data := fun sb hrt hxb hxd ↦
    ⟨hlo, hhi, hg', hdf2, σ'', bl, hmid1.call he hlo hhi hbase hG hGf hpost hk12 hrt hxb hxd⟩
  have hn64 : c.nn < 2 ^ 64 := Nat.lt_trans hpg.nlt (by decide)
  refine ⟨callEff_gift he hmid1.rt hbase hmid1.kept hpost hk12 (fun a h ↦ slot_lim he h0 h) hregs
      (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
    ?_, fresh2_none (by decide), ?_, ?_, ?_, ?_⟩
  · intro q hq; cases hq
  · exact aliases_preArgs hg' rfl (by
      show (postArgs.regions g2)[15]? = _
      rw [Cut.regions_get]; rfl) (fun _ ↦ rfl)
  · intro q hq
    simp only [postArgs, List.mem_singleton] at hq
    subst hq
    show (g2 39).toNat < _
    rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    exact hpg.nlt
  · exact fun a h ↦ h.elim (fun h ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcv h))
      (fun h ↦ Or.inr (Or.inl h))
  · rcases hblk with ⟨hm0, hi0, hctrl, hlive⟩ | ⟨hm3, hlive, hH⟩
    · exact ⟨cc, cb, [], t, hInS [] (Fr.RtNow.same_of hmid1.rt hmid1.kept.toRel hpost hown hlive hhA)
        hmid1.xbFoot hmid1.xbDisj, hpg', hsp', hcurs',
        ⟨g61 ▸ hseed, g62, g63, g64, .inl ⟨hm0, hi0, g61.trans hctrl, rfl⟩⟩⟩
    · have hrt := Fr.RtNow.alloc_of he.ok hmid1.rt hmid1.kept.toRel hpost hown hH hlive hhA
      refine ⟨cc, cb, [cellTableBlock ctrl t.mask], t, hInS _ hrt ?_ ?_, hpg', hsp', hcurs',
        ⟨g61 ▸ hseed, g62, g63, g64, .inr ⟨hm3, by rw [g61]⟩⟩⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact handed_foot he hhi.le hmid1.rt hmid1.kept hH
        · exact hmid1.xbFoot b hb
      · exact xbDisj_alloc (xb := cb) hrt hlive
          (fun b hb ↦ (hmid1.rt.live b).mpr (.inl (List.mem_append_left _ hb))) hmid1.xbDisj
          (by show 0 < 40 * (t.mask + 1) + t.mask + 1 + 16; omega)


end

end ProverX64V3Clmul.Execute.SegRun.Worker
