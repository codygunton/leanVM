module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StopSpecs
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own
public import ProverX64V3Clmul.Execute.SegRun.WordMove
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsA

/-!
# `segments::run`'s dispatch's preparation (x86-64): the g-power table taken out

The steps `1942` to `1960`:

- `vec_next`: the pages' `Vec` stored, `GPow::new(0)` into `R + 1024` (`GPowNewSpecA`);
- `new_next`: `memcpy(R + 1744, Mem + 48, 648)`, the `Mem`'s table copied to the frame;
- `take_next`: `memcpy(Mem + 48, R + 1024, 648)`, the new table put in the `Mem`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned LiveSwap)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt GPowNewPre GPowNewPost HandedAll HeapOk
  ConstsOff HintsConsts gpowNewLabel gpowNewFrame inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- The blocks at `cNew` and `cTake`: the new table's `nh`, the pages' copy at ghost `57`. -/
def newBlks (r : Fx) (nh : GPowHdr) (g : Nat → BitVec 64) : List Region :=
  nh.blocks (GPow.new 0) ++ pagesBlk r.pages (g 57)

/-- At `cNew`: `GPow::new(0)` at `R + 1024`. -/
def PNew [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ' nh, Mid c r (newBlks r nh g) σ' g m ∧ TabKept c r m.dmem ∧ ParOk r g ∧
    CopyAt r (g 57) m.dmem ∧ GPowAt m.dmem (c.R + 1024#64) nh (GPow.new 0)

/-- At `cTake`: the `Mem`'s table copied to `R + 1744`. -/
def PTake [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ' nh, Mid c r (newBlks r nh g) σ' g m ∧ ParOk r g ∧ CopyAt r (g 57) m.dmem ∧
    GPowAt m.dmem (c.R + 1024#64) nh (GPow.new 0) ∧ GPowAt m.dmem (c.R + 1744#64) r.gh r.t

/-- **The tables past the swap**: the table's copy at `R + 1744`, `GPow::new(0)` in the `Mem`. -/
structure Tabs [Host] (c : Ctx) (r : Fx) (nh : GPowHdr) (g : Nat → BitVec 64) (d : DataMem) :
    Prop where
  par : ParOk r g
  copy : CopyAt r (g 57) d
  mem : GPowAt d (c.ma + 48#64) nh (GPow.new 0)
  out : GPowAt d (c.R + 1744#64) r.gh r.t

/-- At `cPut`: the tables swapped. -/
def PPut [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ' nh, Mid c r (newBlks r nh g) σ' g m ∧ Tabs c r nh g m.dmem

end

public section

variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}

/-- A call that gives no ghost keeps them. -/
theorem gC_nil {E : Env} {d : MachineData} {g : Nat → BitVec 64} (hv : ∀ j, E.vars j = g j)
    (j : Nat) : gC [] [] [] E d j = g j :=
  gC_off hv (fun q hq ↦ by cases hq) fun q hq ↦ by cases hq

/-! ## `GPow::new(0)` into `R + 1024` -/

omit [Host] in
theorem callee_le {r s F W : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) : s + W ≤ r - 2448 := by
  omega

omit [Host] in
theorem callee_base {r s F W : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) :
    r - (s + F) ≤ r - 2448 - (s + W) := by
  omega

omit [Host] in
theorem callee_end {x s F W : Nat} (hF : F = 2448 + W) : x + (s + W + 8) ≤ x + (s + F + 8) := by
  omega

/-- **`GPow::new`'s precondition** at a call leaf of part (b), its result at `R + 1024`. -/
theorem gpowNewPre_ok (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {m : MachineData} (hso : Sofar c σ lv tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hrdi : reg m .rdi = c.R + 1024#64) :
    RtPre c.rt (c.S + WalkMem.walkFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      HintsConsts σ m (c.S + WalkMem.walkFrame) ∧
      HeapOk σ m (c.S + WalkMem.walkFrame) (reg m .rdi, 648) [] ∧
      ConstsOff [(reg m .rdi, 648)] := by
  obtain ⟨hsb, hR8, -, h1, -⟩ := hso.toNats
  have hn := segRunFrame_eq
  have hc := henv.consts.1
  have hw := win_toNat hL (show 1024 < 2448 by decide)
  have hstkOff : ∀ {a : BitVec 64} {n : Nat}, Apart a n c.sb (c.S + segRunFrame + 8) →
      Apart a n (c.R + 1024#64) 648 := fun {a n} h ↦ by
    unfold Apart at h ⊢
    rw [hsb] at h
    rw [hw, hR8]
    omega
  rw [hrdi]
  refine ⟨hso.rtPre_callee hrsp, hdf, ?_, ?_, ⟨fun b hb ↦ (by cases hb), ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [hrsp, c.R_sub8]
    exact toNat_sub2448_mod16 hL.align
  · refine ProverX64V3Clmul.Hints.HintsConsts.of_agree hc (fun _ _ ↦ rfl) h1 ?_ ?_ ?_
    · rw [hrsp, hR8]
      exact callee_le hn h1
    · rw [hrsp, hR8]
      exact callee_base hn h1
    · rw [hrsp, hR8]
      exact Nat.sub_le _ _
  · exact fun i hi ↦
      hso.stack_mapped (win_stack hso (a := 1024) (n := 648) (by decide) (inRange_off0 hi))
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · show NoWrap (rspOf m - BitVec.ofNat 64 (c.S + WalkMem.walkFrame))
        (c.S + WalkMem.walkFrame + 8)
      rw [hrsp, c.callStk_base]
      have h := hso.stack_noWrap
      unfold NoWrap at h ⊢
      exact Nat.le_trans (callee_end hn) h
    · exact win_noWrap hL (a := 1024) (n := 648) (by decide) (by decide)
  · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at hb
    subst hb
    show Apart (rspOf m - BitVec.ofNat 64 (c.S + WalkMem.walkFrame)) (c.S + WalkMem.walkFrame + 8)
      (c.R + 1024#64) 648
    rw [hrsp, c.callStk_base]
    unfold Apart
    rw [hsb, hw, hR8]
    omega
  · rintro q ⟨x, hx, hq⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact hso.rtPre.2.2.2.1 q (win_stack hso (a := 1024) (n := 648) (by decide) hq)
  · intro l hl i hi hin
    exact hso.rtPre.2.2.2.2.2 l hl i hi (win_stack hso (a := 1024) (n := 648) (by decide) hin)
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨fun l hl ↦ hstkOff (hc.1 l hl).2.2.2.1, hstkOff hc.2.2.2.1, hstkOff hc.2.1.2.1.2.2.1⟩

/-- `GPow::new`'s stack is the callees'. -/
theorem gpowNew_stack :
    c.S + WalkMem.walkFrame - gpowNewFrame + gpowNewFrame = c.S + WalkMem.walkFrame :=
  Nat.sub_add_cancel (show 1312 ≤ c.S + 2688 by omega)

/-- **From `cVec`**: the pages' `Vec` stored, `GPow::new(0)` returns to `cNew`, or a stop. -/
theorem vec_next (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hN : GPowNewSpecA c.rt (c.S + WalkMem.walkFrame - gpowNewFrame)) (hr : FxOk c r yp es bl)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cVec (PVec c r) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cNew (PNew c r) g' st' c.rel) st := by
  obtain ⟨σ', hM, hT, hpar, hcp⟩ := hA.p
  obtain ⟨hok, hcv, hrsp⟩ := ok_Vec
  obtain ⟨-, -, -, -, hw, -⟩ := prep_within
  obtain ⟨rd, rs⟩ := wVec_callRegs
  have hRg : cVec.regions g = baseRegions c ++ [(g 45, 8)] :=
    pc_regions hM.ghosts.base _ _ _ _
  have h0 : (cVec.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRg]; rfl
  refine At2.walkB hp hA wVec ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hl1 := leaf_of hA h0 hM.sofar hm hw lim_vec.1
  have hrsp1 := leaf_rsp h0 hm hrsp
  have hM1 : Mid c r _ σ' g st1.data := hM.leaf hl1 hm.df lim_vec.2 hM.ghosts
  have henv1 := hM1.env hL hr
  have hso1 := hM1.sofar
  have hrdi : reg st1.data .rdi = c.R + 1024#64 :=
    (hm.regs .rdi _ rd).trans ((eval_ptr h0 1032).trans (Merge.frame_add c 1024))
  have hrsi : (reg st1.data .rsi).toNat = 0 := congrArg BitVec.toNat (hm.regs .rsi _ rs)
  have hspec := hN σ'
  have hpre : GPowNewPre c.rt (c.S + WalkMem.walkFrame - gpowNewFrame) σ' st1.data := by
    unfold GPowNewPre
    rw [gpowNew_stack]
    exact gpowNewPre_ok hL hso1 henv1 hrsp1 hM1.df hrdi
  refine (pc_call hL (A := cVec) (B := cNew) rfl rfl hM.ghosts.base hM.ghosts.got hA hM.sofar
    (hM.env hL hr) hm hrsp hw lim_vec.1 (l := gpowNewLabel) hpc hspec
    ⟨hpre, by rw [hrsi]; decide⟩
    (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hok hcv
    (G := InRange (c.R + 1024#64) 648) (Gx := fun _ ↦ False)
    (fun q hq ↦ .inl (win_inLim hL h0 (a := 1024) (n := 648) (by decide) hq)) (fun _ h ↦ h.elim)
    (fun _ _ _ _ _ _ h ↦ h) (P' := PNew c r) fun st2 hQ ↦ ?_).mono fun st2 h ↦
      h.symm.imp id fun h ↦ ⟨_, h⟩
  -- the return
  have hQ' : st2.data.df = false ∧ ∃ σ2 nh,
      RtPost c.rt (c.S + WalkMem.walkFrame - gpowNewFrame + gpowNewFrame) σ' σ2
        (InRange (reg st1.data .rdi) 648) st1.data st2.data ∧
      NotOwned σ2 [(reg st1.data .rdi, 648)] ∧
      GPowAt st2.data.dmem (reg st1.data .rdi) nh (GPow.new (reg st1.data .rsi).toNat) ∧
      LiveSwap σ' σ2 [] (nh.blocks (GPow.new (reg st1.data .rsi).toNat)) ∧
      HandedAll (c.S + WalkMem.walkFrame - gpowNewFrame + gpowNewFrame) σ' σ2 st1.data st2.data
        (nh.blocks (GPow.new (reg st1.data .rsi).toNat)) ∧
      ProverAsm.Statement.TranscriptTier.Disjoint
        (nh.blocks (GPow.new (reg st1.data .rsi).toNat)) ∧ HoleKept st1.data st2.data := hQ
  rw [gpowNew_stack, hrdi, hrsi] at hQ'
  obtain ⟨hdf2, σ2, nh, hpost, hno, hgp, hsw, hhd, hdj, hhole⟩ := hQ'
  have hv : ∀ j, (cVec.envAt c.k g st.data).vars j = g j := fun _ ↦ rfl
  have hstk : ∀ {q : BitVec 64}, InRange (c.R + 1024#64) 648 q →
      scratchRet c.m0 (c.S + segRunFrame) q := fun hq ↦
    win_stack hso1 (a := 1024) (n := 648) (by decide) hq
  have hM2 := hM1.call (nb2 := nh.blocks (GPow.new 0)) (σ2 := σ2)
    (g' := gC [] [] [] (cVec.envAt c.k g st.data) st2.data) henv1 hrsp1 hpost
    (fun q hq ↦ win_wable hso1 (a := 1024) (n := 648) (by decide) hq _)
    (fun q hq hs ↦ absurd (hstk hq) hs.2)
    (fun o ho ↦ keep_off hL ho (a := 1024) (n := 648) (by decide) (by unfold KeepO at ho; omega))
    (fun q hq ↦ (hpost.2.2.2.2.1 q hq).elim .inl fun h ↦ h.elim .inr fun hG ↦
      absurd hq (hno q ⟨_, List.mem_singleton_self _, hG⟩))
    hhole hhd (fun y ↦ by rw [hsw y]; simp [or_comm]) hdj hdf2
    (hM.ghosts.ret hv (fun q hq ↦ by cases hq) fun q hq ↦ by cases hq)
  have hbl : ∀ b ∈ pagesBlk r.pages (g 57), b ∈ σ'.live := fun b hb ↦
    hM.live (List.mem_append_left _ hb)
  refine ⟨σ2, hpost, σ2, nh, ?_, ?_, ?_, ?_, hgp⟩
  · unfold newBlks
    rw [gC_nil hv]
    exact hM2
  · exact (hT.leaf hL hM.sofar hl1).call hL hso1 hrsp1 hpost fun p ht hG ↦
      win_not_tab hL hso1 (a := 1024) (n := 648) (by decide) hG ht
  · unfold ParOk
    rw [gC_nil hv, gC_nil hv]
    exact hpar
  · rw [gC_nil hv]
    exact (hcp.leaf hM.sofar hl1 hbl).call hso1 hrsp1 hpost hbl fun b hb p hin hG ↦
      (hso1.live_safe (hbl b hb) hin).2 (hstk hG)

/-! ## The `Mem`'s table copied to `R + 1744` -/

/-- **From `cNew`**: `memcpy(R + 1744, Mem + 48, 648)` returns to `cTake`, or a stop. -/
theorem new_next (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame)) (hr : FxOk c r yp es bl)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cNew (PNew c r) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cTake (PTake c r) g' st' c.rel) st := by
  obtain ⟨σ', nh, hM, hT, hpar, hcp, hgp⟩ := hA.p
  obtain ⟨hok, hcv, hrsp⟩ := ok_New
  obtain ⟨-, -, -, -, -, hw, -⟩ := prep_within
  obtain ⟨rd, rs, rx⟩ := wNew_callRegs
  have hRg : cNew.regions g = baseRegions c ++ [(g 45, 8)] :=
    pc_regions hM.ghosts.base _ _ _ _
  have h0 : (cNew.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRg]; rfl
  have h3 : (cNew.regions g)[3]? = some (c.ma, 768) := by rw [hRg]; rfl
  have hso := hM.sofar
  have hv : ∀ j, (cNew.envAt c.k g st.data).vars j = g j := fun _ ↦ rfl
  have hstk : ∀ {q : BitVec 64}, InRange (c.R + 1744#64) 648 q →
      scratchRet c.m0 (c.S + segRunFrame) q := fun hq ↦
    win_stack hso (a := 1744) (n := 648) (by decide) hq
  have htm : ∀ {d : DataMem}, (∀ p, InTab c p → (d.get? p).isSome) →
      Mapped d (c.ma + 48#64) 648 := fun h j hj ↦ h _ (inRange_off0 hj)
  refine At2.walkB hp hA wNew ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (copy_next hL hcpy hr (A := cNew) (B := cTake) rfl rfl hA hM hm hrsp hw hpc
    (dst := c.R + 1744#64) (src := c.ma + 48#64) (n := 648)
    ((hm.regs .rdi _ rd).trans ((eval_ptr h0 1752).trans (Merge.frame_add c 1744)))
    ((hm.regs .rsi _ rs).trans (eval_ptr h3 48)) (congrArg BitVec.toNat (hm.regs .rdx _ rx))
    (htm fun p ht ↦ (tab_safe hL hso ht).1.2)
    (win_noWrap hL (a := 1744) (n := 648) (by decide) (by decide))
    (tab_noWrap hL) (win_apart_tab hL (a := 1744) (n := 648) (by decide) (by decide))
    (win_apart_ret hL (a := 1744) (n := 648) (by decide) (by decide))
    (fun q hq ↦ win_wable hso (a := 1744) (n := 648) (by decide) hq _)
    (fun hrsp1 q hq ↦ win_notCallee hso hrsp1 (a := 1744) (n := 648) (by decide) hq)
    (fun q hq hs ↦ absurd (hstk hq) hs.2)
    (fun o ho ↦ keep_off hL ho (a := 1744) (n := 648) (by decide) (by unfold KeepO at ho; omega))
    hok hcv (Gx := fun _ ↦ False)
    (fun q hq ↦ .inl (win_inLim hL h0 (a := 1744) (n := 648) (by decide) hq))
    (fun _ h ↦ h.elim) (fun _ _ _ _ _ _ h ↦ h) (P' := PTake c r)
    fun st2 hl1 hrsp1 hM1 hpost hcopy hM2 ↦ ?_).mono fun _ h ↦ h.symm
  have hso1 := hM1.sofar
  have hnb : ∀ b ∈ newBlks r nh g, b ∈ σ'.live := fun b hb ↦ hM.live (List.mem_append_left _ hb)
  have hgl : ∀ b ∈ r.gh.blocks r.t, b ∈ σ'.live := fun b hb ↦
    hM.live (List.mem_append_right _ (hr.tableLv b hb))
  have hoff : ∀ b ∈ σ'.live, ∀ p, InRange b.1 b.2 p → ¬ InRange (c.R + 1744#64) 648 p :=
    fun b hb p hin hG ↦ (hso1.live_safe hb hin).2 (hstk hG)
  have hbl : ∀ b ∈ pagesBlk r.pages (g 57), b ∈ σ'.live := fun b hb ↦
    hnb b (List.mem_append_right _ hb)
  have hnl : ∀ b ∈ nh.blocks (GPow.new 0), b ∈ σ'.live := fun b hb ↦
    hnb b (List.mem_append_left _ hb)
  have hT1 := hT.leaf hL hso hl1
  -- the `Mem`'s table at the call
  have htab : GPowAt st1.data.dmem (c.ma + 48#64) r.gh r.t :=
    ProverX64V3Clmul.Hints.GPowAt.of_agree hr.table fun p hp ↦ hp.elim (hT1 p) fun hp ↦ by
      obtain ⟨b, hb, hin⟩ := hp
      exact hM1.go.live_eq hL hr.sofar (hr.sofar.live_of_lv (hr.tableLv b hb)) hin
  refine ⟨σ', nh, ?_, ?_, ?_, ?_, ?_⟩
  · unfold newBlks
    rw [gC_nil hv]
    exact hM2
  · unfold ParOk
    rw [gC_nil hv, gC_nil hv]
    exact hpar
  · rw [gC_nil hv]
    exact (hcp.leaf hso hl1 hbl).call hso1 hrsp1 hpost hbl fun b hb ↦ hoff b (hbl b hb)
  · exact gpow_call (o := 1024) (gpow_leaf (o := 1024) hgp (by decide) hnl hso hl1 (by decide))
      (by decide) hnl hso1 hrsp1 hpost (fun i hi hG ↦ by
        obtain ⟨j, hj, e⟩ := InRange.exists hG
        rw [show c.R + 1744#64 + BitVec.ofNat 64 j = c.R + BitVec.ofNat 64 (1744 + j) from
          win_add c 1744 j] at e
        have e2 := congrArg BitVec.toNat e
        rw [win_toNat hL (show 1024 + i < 2448 by omega),
          win_toNat hL (show 1744 + j < 2448 by omega)] at e2
        omega) fun b hb ↦ hoff b (hnl b hb)
  · exact gpow_copy htab (htm fun p ht ↦ (tab_safe hL hso1 ht).1.2) hgl hso1 hrsp1 hpost
      (fun b hb ↦ hoff b (hgl b hb)) hcopy

/-! ## The new table put in the `Mem` -/

/-- **From `cTake`**: `memcpy(Mem + 48, R + 1024, 648)` returns to `cPut`, or a stop. -/
theorem take_next (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame)) (hr : FxOk c r yp es bl)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cTake (PTake c r) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cPut (PPut c r) g' st' c.rel) st := by
  obtain ⟨σ', nh, hM, hpar, hcp, hgp, hout⟩ := hA.p
  obtain ⟨hok, hcv, hrsp⟩ := ok_Take
  obtain ⟨-, -, -, -, -, -, hw, -⟩ := prep_within
  obtain ⟨rd, rs, rx⟩ := wTake_callRegs
  have hRg : cTake.regions g = baseRegions c ++ [(g 45, 8)] :=
    pc_regions hM.ghosts.base _ _ _ _
  have h0 : (cTake.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRg]; rfl
  have h3 : (cTake.regions g)[3]? = some (c.ma, 768) := by rw [hRg]; rfl
  have hso := hM.sofar
  have hv : ∀ j, (cTake.envAt c.k g st.data).vars j = g j := fun _ ↦ rfl
  have hma : NoWrap c.ma 768 := hL.objs_noWrap _ (ma_obj c)
  have hmap : ∀ {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem},
      Sofar c σ lv tb d → Mapped d (c.R + 1024#64) 648 := fun h i hi ↦
    h.stack_mapped (win_stack h (a := 1024) (n := 648) (by decide) (inRange_off0 hi))
  refine At2.walkB hp hA wTake ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (copy_next hL hcpy hr (A := cTake) (B := cPut) rfl rfl hA hM hm hrsp hw hpc
    (dst := c.ma + 48#64) (src := c.R + 1024#64) (n := 648)
    ((hm.regs .rdi _ rd).trans (eval_ptr h3 48))
    ((hm.regs .rsi _ rs).trans ((eval_ptr h0 1032).trans (Merge.frame_add c 1024)))
    (congrArg BitVec.toNat (hm.regs .rdx _ rx)) (hmap hso) (tab_noWrap hL)
    (win_noWrap hL (a := 1024) (n := 648) (by decide) (by decide))
    (Merge.apart_swap (win_apart_tab hL (a := 1024) (n := 648) (by decide) (by decide))) ?_
    (fun q hq ↦ .inr ⟨_, List.mem_append_left _ (ma_obj c), tab_obj hq⟩)
    (fun hrsp1 q hq hs ↦ (tab_safe hL hso hq).2
      (calleeRet_stack hrsp1 (scratchRet_of_scratch hs)))
    (fun q hq _ ↦ hq)
    (fun o ho hin ↦ (tab_safe hL hso hin).2
      (hso.frame_stack (frame_in o (by unfold KeepO at ho; omega))))
    hok hcv (Gx := fun _ ↦ False) (fun q hq ↦ .inl ?_) (fun _ h ↦ h.elim)
    (fun _ _ _ _ _ _ h ↦ h) (P' := PPut c r)
    fun st2 hl1 hrsp1 hM1 hpost hcopy hM2 ↦ ?_).mono fun _ h ↦ h.symm
  · -- the return address's slot
    have h : Apart (c.R - 8#64) 2456 c.ma 768 :=
      hL.apart 0 3 (c.R - 8#64, 2456) (c.ma, 768) (by decide) (by decide) rfl rfl
    refine Merge.apart_win (off := 48) hma (by decide) (by decide) ?_
    unfold Apart at h ⊢
    omega
  · -- the `Mem`'s range
    obtain ⟨i, hi, rfl⟩ := InRange.exists hq
    refine ⟨(3, 48, 696), List.mem_singleton_self _, _, _, h3, ?_, ?_⟩ <;>
    · rw [show c.ma + 48#64 + BitVec.ofNat 64 i = c.ma + BitVec.ofNat 64 (48 + i) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add], Merge.win_toNat hma (show 48 + i < 768 by omega)]
      dsimp only
      omega
  have hso1 := hM1.sofar
  have hnb : ∀ b ∈ newBlks r nh g, b ∈ σ'.live := fun b hb ↦ hM.live (List.mem_append_left _ hb)
  have hgl : ∀ b ∈ r.gh.blocks r.t, b ∈ σ'.live := fun b hb ↦
    hM.live (List.mem_append_right _ (hr.tableLv b hb))
  have hoff : ∀ b ∈ σ'.live, ∀ p, InRange b.1 b.2 p → ¬ InRange (c.ma + 48#64) 648 p :=
    fun b hb p hin ↦ live_not_tab hL hso1 hb hin
  have hbl : ∀ b ∈ pagesBlk r.pages (g 57), b ∈ σ'.live := fun b hb ↦
    hnb b (List.mem_append_right _ hb)
  have hnl : ∀ b ∈ nh.blocks (GPow.new 0), b ∈ σ'.live := fun b hb ↦
    hnb b (List.mem_append_left _ hb)
  refine ⟨σ', nh, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold newBlks
    rw [gC_nil hv]
    exact hM2
  · unfold ParOk
    rw [gC_nil hv, gC_nil hv]
    exact hpar
  · rw [gC_nil hv]
    exact (hcp.leaf hso hl1 hbl).call hso1 hrsp1 hpost hbl fun b hb ↦ hoff b (hbl b hb)
  · exact gpow_copy (gpow_leaf (o := 1024) hgp (by decide) hnl hso hl1 (by decide)) (hmap hso1)
      hnl hso1 hrsp1 hpost (fun b hb ↦ hoff b (hnl b hb)) hcopy
  · exact gpow_call (o := 1744) (gpow_leaf (o := 1744) hout (by decide) hgl hso hl1 (by decide))
      (by decide) hgl hso1 hrsp1 hpost
      (fun i hi hG ↦ (tab_safe hL hso1 hG).2 (hso1.frame_stack (frame_in _ (by omega))))
      fun b hb ↦ hoff b (hgl b hb)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
