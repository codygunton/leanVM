module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stops
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnsureStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabCell
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Entry
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Kit
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Mem::reserve` (x86-64): the pages' loop (1903 to 1867)

`segments::run` pushes zeroed pages until the page table covers `reach`: at 1903 `calloc`, at 1907 its result, at 1914
`grow_one`'s return, at 1896 the push. `RsvAt`: where the loop starts; `TurnP`: what holds with `n` pages pushed,
    `Grow.Carry`
from the virtual entry (`Reserve.Entry`). `pages_walk`: the loop, to 1867 with `reach`'s page.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr BlocksLive)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.Grow (Carry GrowPre growFrame FreshB cellGrowOneSym)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (leaf_rsp base_ro)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (regions_of apart_base ret_leaf)
open ProverX64V3Clmul.Execute.Ends (cT_eval)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64)
open ProverAsm.Commit.X64 (not_inRange_of_apart')

@[expose] public section

/-- **Where the loop starts** (1862): the `Mem` `x` held at the start's memory, `used` in range. -/
structure RsvAt [Host] (X : Px a2Fx) (hm : MemHdrs) (x : Mem GPow) : Prop where
  pre : MemCallPre X.c.rt (X.c.S + segRunFrame) X.σ0 X.c.ma hm x X.tb (X.c.virt X.d0)
  pos : 0 < x.used
  le : x.used ≤ 2 ^ 62

/-- What the run keeps, `n` pages of `ps` pushed. -/
abbrev RsvC [Host] (X : Px a2Fx) (hm : MemHdrs) (x : Mem GPow) (n : Nat) (σ : RtState) (hv : VecHdr)
    (ps : List (BitVec 64)) (m : MachineData) : Prop :=
  Carry X.c.rt (X.c.S + walkFrame) X.σ0 hm.pt x.pages (resM X.c X.d0 x.used) n σ hv ps m

/-- The ghosts of the loop: the start's, the bounds' block, the count `q`, the target `t`. -/
def RsvG [Host] (X : Px a2Fx) (q t : Nat) (g : Nat → BitVec 64) : Prop :=
  GSame a2Fx X.g0 g ∧ g 280 = X.g0 280 ∧ g 309 = BitVec.ofNat 64 q ∧ g 310 = BitVec.ofNat 64 t

/-- **At the loop's head** (1903), `n` pages pushed. -/
def TurnP [Host] (X : Px a2Fx) (hm : MemHdrs) (x : Mem GPow) (t n : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  RsvG X (x.pages + n) t g ∧ m.df = false ∧ HoleKept (X.c.virt X.d0) m ∧
    ∃ σ hv ps, ps.length = n ∧ RsvC X hm x n σ hv ps m

/-- **After `calloc`** (1907): RAX null, or the next page. -/
def CallocP [Host] (X : Px a2Fx) (hm : MemHdrs) (x : Mem GPow) (t n : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  RsvG X (x.pages + n) t g ∧ m.df = false ∧ (g 311 = 0 ∧ Host.refuses ∨ g 311 ≠ 0 ∧ HoleKept (X.c.virt X.d0) m ∧
    ∃ σ hv ps, ps.length = n ∧ RsvC X hm x n σ hv (ps ++ [g 311]) m)

/-- **At the push** (1896, and `grow_one`'s return 1914): the table with room for the page. -/
def PushP [Host] (X : Px a2Fx) (hm : MemHdrs) (x : Mem GPow) (t n : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  RsvG X (x.pages + n) t g ∧ m.df = false ∧ HoleKept (X.c.virt X.d0) m ∧
    ∃ σ hv ps, ps.length = n ∧ x.pages + n < hv.cap.toNat ∧ RsvC X hm x n σ hv (ps ++ [g 311]) m

/-- **After the loop** (1867): `k` pages pushed, the table at the target. -/
def EndP [Host] (X : Px a2Fx) (hm : MemHdrs) (x : Mem GPow) (t : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  GSame a2Fx X.g0 g ∧ g 280 = X.g0 280 ∧ m.df = false ∧ HoleKept (X.c.virt X.d0) m ∧
    ∃ n σ hv ps, 0 < n ∧ ps.length = n ∧ x.pages + n = t ∧ RsvC X hm x n σ hv ps m

end

public section

/-! ## The leaves -/

theorem ok_Pl_1907 :
    callOk2 [] [(.rax, 311)] [] (pl.withRet 1907) rc 13 wPl.S0 [(0, 0, 2400)] [] [] = true ∧
    ((pl.withRet 1907).dirty ++ [(0, 0, 2400)] ++ []).all (covered [] (exOf [(.rax, 311)] []) (pl.withRet 1907) rc) = true ∧
    wPl.S0.reg .rsp = some (.ptr 0 0) ∧ wPl.S0.reg .rdi = some (.lit 2097152) ∧ wPl.S0.reg .rsi = some (.lit 1) ∧
    writesWithin wPl.S0 [(0, 0, 8)] = true ∧ stFree none pl.S = true := by
  decide +kernel

theorem ok_Rc_1914 :
    callOk2 [] [] [] (rc.withRet 1914) rg 13 wRc.S2 [(0, 0, 2400)] [(3, 0, 24)] [] = true ∧
    ((rc.withRet 1914).dirty ++ [(0, 0, 2400)] ++ [(3, 0, 24)]).all (covered [] (exOf [] []) (rc.withRet 1914) rg) = true ∧
    wRc.S2.reg .rsp = some (.ptr 0 0) ∧ wRc.S2.reg .rdi = some (.ptr 3 0) ∧
    writesWithin wRc.S2 [(0, 0, 8)] = true ∧ stFree none rc.S = true ∧
    edgeOk2 [] (rc.withRet 1914) rp 13 wRc.S1 [] = true ∧
    ((rc.withRet 1914).dirty ++ []).all (covered [] [] (rc.withRet 1914) rp) = true := by
  decide +kernel

theorem rg_free : stFree none rg.S = true ∧ stFree none rp.S = true := by
  decide +kernel

/-- `wRp`'s two stores: the length and the page. -/
theorem rp_store : writesWithin wRp.S0 [(3, 16, 24), (13, 0, 8)] = true ∧
    (∀ i < 8, findWrite 3 (16 + i) wRp.S0.mem = some (.bin .add .W64 (.var 309) (.lit 1), i)) ∧
    ∀ i < 8, findWrite 13 (0 + i) wRp.S0.mem = some (.var 311, i) := by
  decide +kernel

/-- A `RawVec`'s pointer is what the memory has. -/
theorem rawVec_ptr {d : DataMem} {a : BitVec 64} {h h' : VecHdr} (h1 : ProverAsm.Statement.RawVec.RawVecAt d a h)
    (h2 : ProverAsm.Statement.RawVec.RawVecAt d a h') : h.ptr = h'.ptr :=
  BitVec.eq_of_toNat_eq (h1.2.2.symm.trans h2.2.2)

variable [Host] {X : Px a2Fx} {hm : MemHdrs} {x : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {t n : Nat}
  {R : MachineState → Prop}

/-! ## The bytes given to the runtime -/

/-- **What the loop may give to the runtime**: what was the runtime's or no data memory at 1862, and the page table's
    old block. -/
theorem taken (hX : X.Ok) (hbl : ∀ b ∈ hm.blocks x, b ∈ X.bl ++ X.own)
    (hmap : ∀ r ∈ Top.baseRegions X.c, ∀ i < r.2, (X.d0.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    X.Taken (FreshB X.σ0 hm.pt (resM X.c X.d0 x.used)) where
  base r hr a hin := by
    have hso := hX.sofar
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    rintro (h | h | ⟨b, hb, h⟩)
    · by_cases hw : j ∈ wIdx
      · exact not_out_of_wIdx hw hj hi (hso.out_of_own h)
      · exact (base_ro hX.layout hso hX.env hj hw hi).1 h
    · exact isSome_isNone (hmap r hr i hi) h
    · have hl := hbl b (mem_blocks_pt hb)
      have hbσ := hso.live_of_lv hl
      have hbm := hso.apart.2.2 b hbσ
      exact not_inRange_of_apart' (apart_base hX.layout hso hl hbσ hbm.2.2.2.2.1 (wrs_live hX.layout hso hbσ) r hr)
        hbm.2.1 (hX.layout.noWrap r hr) h hin
  rel a ha := by
    have hso := hX.sofar
    rcases ha with h | h | ⟨b, hb, h⟩
    · exact hso.own_rel h
    · by_cases hr : X.c.relB a
      · exact .inl hr
      · refine .inr ?_
        by_contra hc
        have hm0 : (X.c.m0.dmem.get? a).isSome := by
          cases hv : X.c.m0.dmem.get? a with
          | none => exact absurd (show (X.c.m0.dmem.get? a).isNone = true by rw [hv]; rfl) hc
          | some _ => rfl
        refine isSome_isNone (x := X.d0.get? a) ?_ h
        by_cases h0 : X.c.σ0.own a ∨ InRegions X.c.bl0 a
        · exact hso.wrs_mapped (Classical.not_not.mp fun ho ↦ hr ⟨h0, ho⟩)
        · exact hso.kept a h0 hm0
    · exact hso.lv_rel hX.layout (hbl b (mem_blocks_pt hb)) h

/-- `Mem::grow`'s precondition at the virtual entry. -/
theorem RsvAt.grow (hR : RsvAt X hm x) (hX : X.Ok) :
    GrowPre X.c.rt (X.c.S + walkFrame) X.σ0 hm.pt x.pages (resM X.c X.d0 x.used) :=
  resPre (resPre0 hX.sofar hR.pre) (resM_al hX.sofar hR.pre.align) hR.le

/-- **A leaf that ends in a call**: the return address pushed. -/
theorem RsvAt.push (hR : RsvAt X hm x) (hX : X.Ok) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH A P g st X.c.rel) (hg : BaseG X.c X.it g) (hrs : A.rs = baseRs ++ [])
    {st1 : MachineState} {S : SState} (hm1 : Match (A.envAt X.c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some
        (.ptr 0 0))
    (hw : writesWithin S [(0, 0, 8)] = true) (hh : HoleKept (X.c.virt X.d0) st.data) {σ : RtState} {hv : VecHdr}
    {ps : List (BitVec 64)} (C : RsvC X hm x n σ hv ps st.data) :
    rspOf st1.data = X.c.R - 8#64 ∧ RsvC X hm x n σ hv ps st1.data ∧ HoleKept (X.c.virt X.d0) st1.data := by
  have h0 : (A.regions g)[0]? = some (X.c.R - 8#64, 2456) := (base_get hg hrs (by decide)).trans rfl
  have hr1 : rspOf st1.data = X.c.R - 8#64 := leaf_rsp h0 hm1 hrsp
  have hnw : NoWrap (X.c.R - 8#64) 2456 := hX.layout.noWrap _ (List.mem_of_getElem? (i := 0) rfl)
  have hs := ret_leaf hA.wf h0 hnw hm1 hw
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (X.c.R - 8#64) 8) := fun q hq ↦ hs q hq
  refine ⟨hr1, C.push (hR.grow hX) (hr1.trans resM_base.symm) (hm1.kept_ro hA.wf) (by rw [resM_base]; exact hs1),
    hh.trans (HoleKept.of_sameOutside hs1 fun q hq ↦ ?_)⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact hA.wf.mapped 0 _ _ h0 i (by omega)

/-- **`calloc` of a page** (1903 to 1907). -/
theorem pl_step (hR : RsvAt X hm x) (hX : X.Ok) (hT : X.Taken (FreshB X.σ0 hm.pt (resM X.c X.d0 x.used)))
    (hcalloc : CallocSpec X.c.rt (X.c.S + walkFrame))
    (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH pl (TurnP X hm x t n) g st X.c.rel)
    (kC : ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rc (CallocP X hm x t n) g' st' X.c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨hgs, h280, h309, h310⟩, hdf, hh, σ, hv, ps, hn, C⟩ := hA.p
  have hg := hgs.base hX
  refine At2.walkRetB hX.placed hA ok_Pl_1907.2.2.2.2.2.2 wPl 1907 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc⟩ ↦ ?_,
      trivial⟩
  have hA' := At2.withRet hA ok_Pl_1907.2.2.2.2.2.2 1907
  obtain ⟨hr1, C1, hh1⟩ := hR.push hX hA' hg rfl hm1 ok_Pl_1907.2.2.1 ok_Pl_1907.2.2.2.2.2.1 hh C
  have h := hR.grow hX
  have hrb := hr1.trans (resM_base (c := X.c) (d := X.d0) (u := x.used)).symm
  have hdf1 : st1.data.df = false := hm1.df.trans hdf
  have hsz : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = Grow.pageBytes := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ ok_Pl_1907.2.2.2.1,
      show reg st1.data .rsi = _ from hm1.regs .rsi _ ok_Pl_1907.2.2.2.2.1]
    show (BitVec.ofNat 64 2097152).toNat * (BitVec.ofNat 64 1).toNat = 2097152
    norm_num
  refine (Px.callT (B := rc) (P' := CallocP X hm x t n) hX hA' hg rfl rfl rfl rfl hm1 hpc hr1 hT
    (fun _ ↦ C1.own_fresh) (fun _ ↦ C1.none_fresh) ok_Pl_1907.1 ok_Pl_1907.2.1 (Stp := fun _ ↦ False)
    (Qc := fun m' ↦ CallocPost X.c.rt (X.c.S + walkFrame) σ st1.data m' Host.refuses ∧ m'.df = false)
    ((hcalloc σ st1.data ⟨h.rtPre C1.fr hrb, by rw [hsz]; norm_num [Grow.pageBytes], hX.sofar.callRule hX.layout hr1 hdf1⟩).mono fun _ h ↦ .inl h) fun m2 hq ↦ ?_).bind
    fun st2 h2 ↦ h2.elim (kC _ st2) False.elim
  obtain ⟨⟨σ', ⟨hrt, hc, hk⟩, hz⟩, hdf2⟩ := hq
  have hgs' : GSame a2Fx X.g0 (gC [] [(.rax, 311)] [] ((pl.withRet 1907).envAt X.c.k g st.data) m2) :=
    gSame_gC (E := (pl.withRet 1907).envAt X.c.k g st.data) hgs rfl (by decide) (fun _ ↦ rfl) m2
  refine ⟨σ', _, _, hrt, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, hgs'.base hX, ⟨hgs', h280, h309, h310⟩, hdf2, ?_⟩
  by_cases hp0 : reg m2 .rax = 0
  · exact .inl ⟨hp0, ProverAsm.Runtime.cause_of_null hc hp0⟩
  · rcases hc with ⟨h0', -⟩ | ⟨-, hH, -, hl⟩
    · exact absurd h0' hp0
    · rw [hsz] at hH hl
      have hz' := (hz hp0).2
      rw [hsz] at hz'
      exact .inr ⟨hp0, hh1.trans hk, σ', hv, ps, hn, C1.calloc h hrb hrt hH hl hz'⟩

/-! ## The slot -/

/-- **The next slot of the page table**, with room for it: a window. -/
theorem slot_win (hT : X.Taken (FreshB X.σ0 hm.pt (resM X.c X.d0 x.used)))
    {σ : RtState} {hv : VecHdr} {ps : List (BitVec 64)} {m : MachineData} (C : RsvC X hm x n σ hv ps m)
    (hroom : x.pages + n < hv.cap.toNat) :
    Win X.c m.dmem (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) 8 ∧
      ∀ r ∈ Top.baseRegions X.c, Apart (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) 8 r.1 r.2 := by
  have hc : hv.cap ≠ 0 := fun hc ↦ by rw [hc] at hroom; simp at hroom
  have hbm : (hv.ptr, 8 * hv.cap.toNat) ∈ hv.block 8 := by
    simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
  obtain ⟨-, hbmap, hbnw⟩ := C.live _ hbm
  have hin : ∀ i < 8, InRange hv.ptr (8 * hv.cap.toNat) (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)) + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)
  have hfr : ∀ i < 8, FreshB X.σ0 hm.pt (resM X.c X.d0 x.used)
      (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)) + BitVec.ofNat 64 i) := fun i hi ↦ C.blk _ ⟨_, hbm, hin i hi⟩
  have hnw : NoWrap (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) 8 := by
    unfold NoWrap at hbnw ⊢
    dsimp only at hbnw
    rw [KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  refine ⟨⟨fun i hi ↦ ?_, hnw, by decide, fun i hi ⟨w, hw, hw'⟩ ↦ hT.base w ?_ _ hw' (hfr i hi)⟩, fun r hr ↦ ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hbmap _ (by dsimp only; omega)
  · simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [Top.baseRegions, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · have hpos : 0 < r.2 := by
      simp only [Top.baseRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
    refine apart_of_inRange (by decide) hpos fun q h1 h2 ↦ ?_
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h1
    exact hT.base r hr _ h2 (hfr i hi)

/-- The slot's address in ghost 313, which a template without windows does not read. -/
theorem set313 {A : Cut2} (hAe : A = rc.withRet 1914 ∨ A = rg) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH A P g st X.c.rel) (y : BitVec 64) :
    At2 X.c.k X.c.m0 frameSize (Out X.c) NoH A (fun _ _ ↦ True) (setG g 313 y) st X.c.rel := by
  rcases hAe with rfl | rfl
  all_goals
    exact At2.vars (p := fun j ↦ j == 313) (g' := setG g 313 y) (P := fun _ _ ↦ True) { hA with p := trivial }
      (by decide +kernel) (by decide) (fun j hj ↦ setG_ne (by simpa using hj)) (by decide +kernel) rfl trivial

/-- **To the push** (1896), from `calloc`'s or `grow_one`'s return. -/
theorem to_push (hR : RsvAt X hm x) (hX : X.Ok) (hT : X.Taken (FreshB X.σ0 hm.pt (resM X.c X.d0 x.used)))
    {A : Cut2} (hAe : A = rc.withRet 1914 ∨ A = rg) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH A P g st X.c.rel) (hp : PushP X hm x t n g st.data) (y : BitVec 64)
    (hy : ∀ σ hv ps, RsvC X hm x n σ hv (ps ++ [g 311]) st.data → y = hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)))
    {S : SState} {st1 : MachineState} (hm1 : Match (A.envAt X.c.k (setG g 313 y) st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (X.c.k + rp.i)) (hok : edgeOk2 [] A rp 13 S [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A rp) = true) :
    At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rp (fun g m ↦ PushP X hm x t n g m ∧ ∀ σ hv ps,
      RsvC X hm x n σ hv (ps ++ [g 311]) m → g 313 = hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)))
      (gOf [] (A.envAt X.c.k (setG g 313 y) st.data)) st1 X.c.rel := by
  have hA2 := set313 hAe hA y
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hA2.wf (writes_nil (edgeOk2_writes hok))
  obtain ⟨⟨hgs, h280, h309, h310⟩, hdf, hh, σ, hv, ps, hn, hroom, C⟩ := hp
  obtain rfl := hy σ hv ps C
  have hgs' : GSame a2Fx X.g0 (setG g 313 (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)))) := fun j hj ↦
    (setG_ne fun e ↦ by rw [e] at hj; exact absurd hj (by decide)).trans (hgs j hj)
  have h := hR.grow hX
  have C1 : RsvC X hm x n σ hv (ps ++ [g 311]) st1.data := Grow.Carry.congr h C hd
  obtain ⟨w1, w2⟩ := slot_win hT C1 hroom
  have hg' : BaseG X.c X.it (setG g 313 (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)))) := hgs'.base hX
  refine Px.edge (B := rp) (ws := [(313, 8)]) (ro := []) hX hA2 rfl rfl (by decide) rfl hm1 hpc (limF := []) hok hcv
    (fun q hq ↦ absurd hq List.not_mem_nil) hg' (Wins.one w1 fun _ ↦ w2) (fun q hq ↦ ?_)
    ⟨⟨⟨hgs', h280, h309, h310⟩, hm1.df.trans hdf, fun q hq hn ↦ by rw [hd]; exact hh q hq hn, σ, hv, ps, hn, hroom, C1⟩,
      fun σ' hv' ps' C' ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hq
    have hb3 : (rp.envAt X.c.k (gOf [] (A.envAt X.c.k (setG g 313 (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))))
        st.data)) st1.data).base 3 = X.c.ma :=
      Env.base_eq (n := 768) ((base_get (B := rp) (ws := [(313, 8)]) hg' rfl (by decide)).trans rfl)
    have hw : WordAt st1.data.dmem (X.c.ma + BitVec.ofNat 64 8) 8 hv.ptr.toNat := C1.hdr.2
    show BinOp.apply .add .W64 (Sym.eval _ (.load 3 8 8)) (BinOp.apply .mul .W64 (g 309) (BitVec.ofNat 64 8)) =
      (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.load_of hb3 hw, h309, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      ProverX64V3Clmul.Trace.add_apply, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 1
    rw [show BinOp.apply .mul .W64 (BitVec.ofNat 64 (x.pages + n)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (x.pages + n) * BitVec.ofNat 64 8 by simp only [BinOp.apply, low_W64, ext_W64], ← BitVec.ofNat_mul,
      Nat.mul_comm]
  · have e := rawVec_ptr C'.hdr C1.hdr
    show hv.ptr + _ = _
    rw [e]

/-- **After `calloc`** (1907): the run stops without a page; with one, the push, after `grow_one` where the table is full. -/
theorem rc_step (hR : RsvAt X hm x) (hX : X.Ok) (hfit : x.pages + n < 2 ^ 50) (hT : X.Taken (FreshB X.σ0 hm.pt (resM
    X.c X.d0 x.used)))
    (hstop : ∀ st', AllocAbort st' → R st') (hgrow : GrowOneAbortFor cellGrowOneSym 8 8 X.c.rt (X.c.S + walkFrame))
    (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rc (CallocP X hm x t n) g st X.c.rel)
    (kP : ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rp (fun g m ↦ PushP X hm x t n g m ∧ ∀ σ hv ps,
      RsvC X hm x n σ hv (ps ++ [g 311]) m → g 313 = hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) g' st' X.c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hG, hdf, hc⟩ := hA.p
  obtain ⟨hgs, h280, h309, h310⟩ := id hG
  have hz : ∀ (r : Nat) (g : Nat → BitVec 64), (SBool.cmp .eq .W64 (.bin .and .W64 (.var 311) (.var 311)) (.lit 0)).eval
      ((rc.withRet r).envAt X.c.k g st.data) = decide (g 311 = 0) := fun r g ↦ cT_eval _ (.var 311)
  have hfree := ok_Rc_1914.2.2.2.2.2.1
  by_cases h0 : g 311 = 0
  · exact At2.walkRetB hX.placed hA hfree wRc 4995
      ⟨fun _ ↦ rfl, fun _ ↦ trivial, fun hc ↦ absurd (hc.2.1.symm.trans ((hz _ g).trans (decide_eq_true h0))) (by
          decide), trivial⟩
      ⟨fun st' ⟨_, _, hpc⟩ ↦ .done _ (hstop _ (.of_alloc hpc.1 (hc.resolve_right fun h1 ↦ h1.1 h0).2)),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hc.2.1.symm.trans ((hz _ g).trans (decide_eq_true h0))) (by decide),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hc.2.1.symm.trans ((hz _ g).trans (decide_eq_true h0))) (by decide), trivial⟩
  obtain ⟨-, hh, σ, hv, ps, hn, C⟩ := hc.resolve_left fun h1 ↦ h0 h1.1
  have hA' := At2.withRet hA hfree 1914
  -- the slot's address
  obtain ⟨y, hyd⟩ : ∃ y, y = hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)) := ⟨_, rfl⟩
  have hy : ∀ σ' hv' ps', RsvC X hm x n σ' hv' (ps' ++ [g 311]) st.data → y = hv'.ptr + BitVec.ofNat 64 (8 * (x.pages
      + n)) :=
    fun σ' hv' ps' C' ↦ by
      have e := rawVec_ptr C.hdr C'.hdr
      rw [hyd, e]
  have hA2 : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rc (fun _ _ ↦ True) (setG g 313 y) st X.c.rel :=
    At2.vars (p := fun j ↦ j == 313) (g' := setG g 313 y) (P := fun _ _ ↦ True) { hA with p := trivial }
      (by decide +kernel) (by decide) (fun j hj ↦ setG_ne (by simpa using hj)) (by decide +kernel) rfl trivial
  have h311 : setG g 313 y 311 = g 311 := setG_ne (by decide)
  have hgs2 : GSame a2Fx X.g0 (setG g 313 y) := fun j hj ↦
    (setG_ne fun e ↦ by rw [e] at hj; exact absurd hj (by decide)).trans (hgs j hj)
  have hg2 := hgs2.base hX
  -- the comparison with the capacity
  have hle : x.pages + n ≤ hv.cap.toNat := C.le
  have hcap := hv.cap.isLt
  have hb3 : ((rc.withRet 1914).envAt X.c.k (setG g 313 y) st.data).base 3 = X.c.ma :=
    Env.base_eq (n := 768) ((base_get (B := rc.withRet 1914) (ws := []) hg2 rfl (by decide)).trans rfl)
  have hfull : (SBool.not (.cmp .eq .W64 (.var 309) (.load 3 0 8))).eval ((rc.withRet 1914).envAt X.c.k (setG g 313 y)
      st.data) =
      !decide (x.pages + n = hv.cap.toNat) := by
    have hw : WordAt st.data.dmem (X.c.ma + BitVec.ofNat 64 0) 8 hv.cap.toNat := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact C.hdr.1
    show (!CmpOp.apply .eq .W64 (setG g 313 y 309) (Sym.eval _ (.load 3 0 8))) = _
    rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.load_of hb3 hw, setG_ne (by decide), h309, eq64 (by omega) hcap]
  refine At2.walkRetB hX.placed hA2 hfree wRc 1914
    ⟨fun hc ↦ absurd (hc.1.symm.trans ((hz _ _).trans (decide_eq_false (by rw [h311]; exact h0)))) (by decide),
      fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans ((hz _ _).trans (decide_eq_false (by rw [h311]; exact h0)))) (by decide),
      fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- room: the push
    have hlt : x.pages + n < hv.cap.toNat := by
      have := hfull.symm.trans hc.1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    exact kP _ st1 (to_push hR hX hT (.inl rfl) hA' ⟨hG, hdf, hh, σ, hv, ps, hn, hlt, C⟩ y hy hm1 hpc
      ok_Rc_1914.2.2.2.2.2.2.1 ok_Rc_1914.2.2.2.2.2.2.2)
  · -- the table is full: `grow_one`
    have heq : x.pages + n = hv.cap.toNat := by
      have := hfull.symm.trans hc.1
      simpa using this
    have hA2' := At2.withRet hA2 hfree 1914
    obtain ⟨hr1, C1, hh1⟩ := hR.push hX hA2' hg2 rfl hm1 ok_Rc_1914.2.2.1 ok_Rc_1914.2.2.2.2.1 hh C
    have h := hR.grow hX
    have hrb := hr1.trans (resM_base (c := X.c) (d := X.d0) (u := x.used)).symm
    have hdf1 : st1.data.df = false := hm1.df.trans hdf
    have hrdi : reg st1.data .rdi = X.c.ma := by
      show st1.data.regs.get64 .rdi = _
      rw [hm1.regs .rdi _ ok_Rc_1914.2.2.2.1]
      show ((rc.withRet 1914).envAt X.c.k (setG g 313 y) st.data).base 3 + BitVec.ofInt 64 0 = _
      rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine (Px.callT (B := rg) (P' := PushP X hm x t n) hX hA2' hg2 rfl rfl rfl rfl hm1 hpc hr1 hT
      (fun _ ↦ C1.own_fresh) (fun _ ↦ C1.none_fresh) ok_Rc_1914.1 ok_Rc_1914.2.1 (Stp := AllocAbort)
      (hgrow σ hv st1.data ⟨Grow.Carry.growOnePre h C1 hrb hrdi hdf1, .of_lt (by decide) (by omega)⟩) fun m2 hq ↦ ?_).bind
      fun st2 h2 ↦ h2.elim (fun hB ↦ ?_) fun h2 ↦ .done _ (hstop st2 h2)
    · obtain ⟨σ', h', hrt, hraw, hcapP, hcap', hal, hlive, hcopy, hl, hmv, hno, -, hhk, hdf2⟩ := hq
      rw [hrdi] at hrt hraw hno
      have hgs' : GSame a2Fx X.g0 (gC [] [] [] ((rc.withRet 1914).envAt X.c.k (setG g 313 y) st.data) m2) :=
        gSame_gC (E := (rc.withRet 1914).envAt X.c.k (setG g 313 y) st.data) hgs2 rfl rfl (fun _ ↦ rfl) m2
      have h3 : ((rc.withRet 1914).envAt X.c.k (setG g 313 y) st.data).regions[3]? = some (X.c.ma, 768) :=
        (base_get (B := rc.withRet 1914) (ws := []) hg2 rfl (by decide)).trans rfl
      refine ⟨σ', _, _, hrt, fun a ha ↦ ha.imp (fun ha ↦ ?_) (C1.blk a), C1.blk, hgs'.base hX, ⟨hgs', ?_, ?_, ?_⟩, hdf2,
        hh1.trans hhk, σ', h', ps, hn, ?_, ?_⟩
      · refine inLim_win (o := 0) (n := 24) h3 (hX.layout.noWrap (X.c.ma, 768) (List.mem_of_getElem? (i := 3) rfl))
          (by decide)
          ?_ (List.mem_singleton_self _)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact Nat.lt_of_lt_of_le ha (by decide)
      · exact (show setG g 313 y 280 = _ from setG_ne (by decide)).trans h280
      · exact (show setG g 313 y 309 = _ from setG_ne (by decide)).trans h309
      · exact (show setG g 313 y 310 = _ from setG_ne (by decide)).trans h310
      · rw [hcapP]
        omega
      · show RsvC X hm x n σ' h' (ps ++ [setG g 313 y 311]) m2
        rw [h311]
        exact C1.regrow h hrb hrt hraw (by rw [hcapP]; omega) hcap' hlive hcopy hl hmv hno hal
    · -- `grow_one`'s return, then the push
      generalize gC [] [] [] ((rc.withRet 1914).envAt X.c.k (setG g 313 y) st.data) st2.data = g2 at hB
      have hp2 := hB.p
      obtain ⟨-, -, -, σ2, hv2, ps2, -, -, C2⟩ := id hp2
      have hB2 := set313 (.inr rfl) hB (hv2.ptr + BitVec.ofNat 64 (8 * (x.pages + n)))
      refine At2.walkC hX.placed hB2 rg_free.1 wRg ⟨fun _ ↦ trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
      refine kP _ st3 (to_push hR hX hT (.inr rfl) hB hp2 _ (fun σ' hv' ps' C' ↦ ?_) hm3 hpc3 ok_Rg.1 ok_Rg.2)
      have e := rawVec_ptr C2.hdr C'.hdr
      rw [e]

/-- **The push** (1896): the page in its slot and the length one more; the next turn, or the end. -/
theorem rp_step (hR : RsvAt X hm x) (hX : X.Ok) (hT : X.Taken (FreshB X.σ0 hm.pt (resM X.c X.d0 x.used))) (ht : t < 2 ^ 64)
    (hlt : x.pages + n < t)
    (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rp (fun g m ↦ PushP X hm x t n g m ∧ ∀ σ hv ps,
      RsvC X hm x n σ hv (ps ++ [g 311]) m → g 313 = hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) g st X.c.rel)
    (kL : x.pages + (n + 1) < t → ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH pl (TurnP X hm x t (n + 1)) g'
        st' X.c.rel →
      Eventually (step1 Host.exe) R st')
    (kE : ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rz (EndP X hm x t) g' st' X.c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨⟨hgs, h280, h309, h310⟩, hdf, hh, σ, hv, ps, hn, hroom, C⟩, h313⟩ := hA.p
  replace h313 := h313 σ hv ps C
  have hg := hgs.base hX
  have h := hR.grow hX
  have hR' : ∀ {r}, r < 13 → (rp.envAt X.c.k g st.data).regions[r]? = (Top.baseRegions X.c)[r]? := fun hr ↦
    base_get (B := rp) (ws := [(313, 8)]) hg rfl hr
  have h3 : (rp.envAt X.c.k g st.data).regions[3]? = some (X.c.ma, 768) := (hR' (by decide)).trans rfl
  have h13 : (rp.envAt X.c.k g st.data).regions[13]? = some (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n)), 8) := by
    show (rp.regions g)[13]? = _
    rw [← h313]
    rfl
  have hnwM : NoWrap X.c.ma 768 := hX.layout.noWrap (X.c.ma, 768) (List.mem_of_getElem? (i := 3) rfl)
  obtain ⟨w1, w2⟩ := slot_win hT C hroom
  have h16 : (X.c.ma + 16#64).toNat = X.c.ma.toNat + 16 := by
    unfold NoWrap at hnwM
    exact KeccakGkr.toNat_add_of_lt (by omega)
  -- the two stores
  have store : ∀ {st1 : MachineState}, Match (rp.envAt X.c.k g st.data) wRp.S0 st1.data →
      RsvC X hm x (n + 1) σ hv (ps ++ [g 311]) st1.data ∧ HoleKept (X.c.virt X.d0) st1.data := fun {st1} hm1 ↦ by
    obtain ⟨hw, hs1, hs2⟩ := rp_store
    have hso : SameOutside st.data.dmem st1.data.dmem (fun q ↦ InRange (X.c.ma + 16#64) 8 q ∨
        InRange (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) 8 q) := fun q hq ↦
      hm1.sameOutside_within hA.wf hw q fun ⟨l, hl, b, sz, hb, h1, h2⟩ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h3))
          refine hq (.inl ((ProverX64V3Clmul.Runtime.inRange_iff ?_).2 ?_))
          · unfold NoWrap at hnwM
            omega
          · dsimp only at h1 h2
            omega
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h13))
          refine hq (.inr ((ProverX64V3Clmul.Runtime.inRange_iff w1.noWrap).2 ?_))
          dsimp only at h1 h2
          omega
    have hlen : WordAt st1.data.dmem (X.c.ma + 16#64) 8 (x.pages + (n + 1)) := by
      refine ProverAsm.Runtime.LibcWitness.wordAt_of_write hm1 h3 (o := 16) (n := 8) (by decide) hs1 ?_
      show (BinOp.apply .add .W64 (g 309) (BitVec.ofNat 64 1)).toNat % 256 ^ 8 = _
      rw [h309, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hslot : WordAt st1.data.dmem (hv.ptr + BitVec.ofNat 64 (8 * (x.pages + n))) 8 (g 311).toNat := by
      have := ProverAsm.Runtime.LibcWitness.wordAt_of_write hm1 h13 (o := 0) (n := 8) (by decide) hs2 (x := (g 311).toNat)
        (Nat.mod_eq_of_lt (g 311).isLt)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine ⟨C.store h (by simp [hn]) hroom (hm1.kept_ro hA.wf) hso hlen (by
      have e : (ps ++ [g 311])[n]'(by simp [hn]) = g 311 := by
        rw [List.getElem_append_right (by omega)]
        simp
      rw [e]
      exact hslot), hh.trans (HoleKept.of_sameOutside hso fun q hq ↦ ?_)⟩
    rcases hq with hq | hq <;> obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    · rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact hA.wf.mapped 3 _ _ h3 _ (by omega)
    · exact w1.map i hi
  have hlim : ∀ q ∈ [(3, 0, 768), (13, 0, 8)], q ∈ [(3, 0, 768)] ∨
      ∀ p, InLim (rp.envAt X.c.k g st.data) [q] p → Out X.c p := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl (List.mem_singleton_self _)
    · refine .inr fun p ⟨l, hl, b, sz, hb, h1, h2⟩ ↦ ?_
      obtain rfl := List.mem_singleton.mp hl
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h13))
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ((ProverX64V3Clmul.Runtime.inRange_iff w1.noWrap).2
        (by dsimp only at h1 h2; omega : _ ≤ p.toNat ∧ p.toNat < _ + 8))
      exact w1.out i hi
  have hcond : (SBool.cmp .eq .W64 (.var 310) (.bin .add .W64 (.var 309) (.lit 1))).eval (rp.envAt X.c.k g st.data) =
      decide (t = x.pages + n + 1) := by
    show CmpOp.apply .eq .W64 (g 310) (BinOp.apply .add .W64 (g 309) (BitVec.ofNat 64 1)) = _
    rw [h309, h310, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, eq64 ht (by omega)]
  refine At2.walkC hX.placed hA rg_free.2 wRp ⟨fun _ ↦ trivial, fun _ ↦ trivial, trivial⟩
    ⟨fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, trivial⟩
  · have e : t = x.pages + n + 1 := by simpa using hcond.symm.trans hc.1
    obtain ⟨C1, hh1⟩ := store hm1
    exact kE _ st1 (Px.edge (B := rz) (ws := []) (ro := []) hX hA rfl rfl (by decide) rfl hm1 hpc ok_Rp.1 ok_Rp.2.1 hlim hg
      Wins.nil (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨hgs, h280, hm1.df.trans hdf, hh1, n + 1, σ, hv, _, Nat.succ_pos _, by simp [hn], by omega, C1⟩)
  · have e : t ≠ x.pages + n + 1 := by simpa using hcond.symm.trans hc.1
    obtain ⟨C1, hh1⟩ := store hm1
    have hgs' : GSame a2Fx X.g0 (gOf σRp1 (rp.envAt X.c.k g st.data)) :=
      gSame_gOf (E := rp.envAt X.c.k g st.data) hgs (by decide) fun _ ↦ rfl
    refine kL (by omega) _ st1 (Px.edge (B := pl) (ws := []) (ro := []) hX hA rfl rfl (by decide) rfl hm1 hpc ok_Rp.2.2.1
      ok_Rp.2.2.2 hlim (hgs'.base hX) Wins.nil (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨⟨hgs', h280, ?_, h310⟩, hm1.df.trans hdf, hh1, σ, hv, _, by simp [hn], C1⟩)
    show BinOp.apply .add .W64 (g 309) (BitVec.ofNat 64 1) = _
    rw [h309, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, Nat.add_assoc]

/-- **The pages' loop** (1903 to 1867): to the target `t`, or to an allocation failure. -/
theorem pages_walk (hR : RsvAt X hm x) (hX : X.Ok) (hT : X.Taken (FreshB X.σ0 hm.pt (resM X.c X.d0 x.used)))
    (hstop : ∀ st', AllocAbort st' → R st') (hcalloc : CallocSpec X.c.rt (X.c.S + walkFrame))
    (hgrow : GrowOneAbortFor cellGrowOneSym 8 8 X.c.rt (X.c.S + walkFrame)) (ht : t < 2 ^ 50)
    (kE : ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rz (EndP X hm x t) g' st' X.c.rel →
      Eventually (step1 Host.exe) R st') :
    ∀ (K n : Nat) (g : Nat → BitVec 64) (st : MachineState), t ≤ x.pages + n + K → x.pages + n < t →
      At2 X.c.k X.c.m0 frameSize (Out X.c) NoH pl (TurnP X hm x t n) g st X.c.rel → Eventually (step1 Host.exe) R st := by
  intro K
  induction K with
  | zero =>
    intro n g st h1 h2
    omega
  | succ K ih =>
    intro n g st h1 h2 hA
    exact pl_step hR hX hT hcalloc hA fun g1 st1 hA1 ↦ rc_step hR hX (by omega) hT hstop hgrow hA1 fun g2 st2 hA2 ↦
      rp_step hR hX hT (by omega) h2 hA2 (fun h3 g3 st3 hA3 ↦ ih (n + 1) g3 st3 (by omega) h3 hA3) kE

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
