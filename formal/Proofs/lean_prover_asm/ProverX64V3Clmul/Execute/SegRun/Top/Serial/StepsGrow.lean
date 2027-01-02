module

public import ProverAsm.Runtime.X64.Reserve
public import ProverX64V3Clmul.Execute.SegRun.Args.EntryStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepKit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD
public import ProverX64V3Clmul.Hints.Extend.Grow
public import ProverX64V3Clmul.Runtime.AllocAbort
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD

/-!
# `segments::run`'s serial part (x86-64): the steps' `Vec` grown

- `ReserveAbort`: `do_reserve_and_handle`'s contract for a `Vec<usize>`, under bounds that exclude its panics: its run stops at a failed
  allocation only; `reserveAbort_of`: from the function's code and the allocator's contracts;
- `grow_step`: from the test of the capacity (617) with a full `Vec` through the call to its return (625), one more step fits.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Runtime.X64.Reserve (newCap)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (wordAt_of_copy inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Args (word_of)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld Same limA_fr limA_64 region0 block_one block_nil
  stk_noWrap)

@[expose] public section

/-- **`do_reserve_and_handle` on a `Vec<usize>`**, where neither the length nor the layout overflows. -/
def ReserveAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (σ : RtState) (h : VecHdr) (m : MachineData), ReservePreFor 8 8 true rt S σ h m →
    (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 64 →
    8 * newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat 8 + 8 ≤ 2 ^ 63 →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ReservePostFor 8 8 rt S σ h m st.data) ∨
      AllocAbort st) ⟨m, Kraken.label! coreReserveSym⟩

/-- The return address. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The `Vec`'s capacity and pointer after the call. -/
def rmV : List (Nat × Nat × Nat) := [(0, 1032, 138), (0, 1040, 139)]

/-- The loop's ghosts: the index, the `Vec`'s capacity and pointer. -/
structure LpG (j : Nat) (cp pp : BitVec 64) (g : Nat → BitVec 64) : Prop where
  idx : g 137 = BitVec.ofNat 64 j
  cap : g 138 = cp
  ptr : g 139 = pp

end

public section

/-- A `Vec`'s block, apart from itself. -/
private theorem vec_disjoint {v : VecHdr} {n : Nat} (h : ∀ b ∈ v.block n, NoWrap b.1 b.2) : Disjoint (v.block n) := by
  refine ⟨h, ?_⟩
  by_cases h0 : v.cap = 0
  · rw [block_nil h0]; exact List.Pairwise.nil
  · rw [block_one h0]; exact List.pairwise_singleton _ _

/-- The live blocks after `realloc`'s swap, as `LiveSwap`. -/
private theorem liveSwap_of_erase {σ σ' : RtState} {v v' : VecHdr} {n : Nat} (hnd : σ.live.Nodup)
    (h : σ'.live = v'.block n ++ (v.block n).foldl List.erase σ.live) : LiveSwap σ σ' (v.block n) (v'.block n) := by
  intro b
  rw [h, List.mem_append]
  by_cases h0 : v.cap = 0
  · rw [block_nil h0]
    simp only [List.foldl_nil, List.not_mem_nil, not_false_eq_true, and_true]
    tauto
  · rw [block_one h0]
    simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    rw [hnd.mem_erase_iff]
    tauto

/-- **`ReserveAbort`** of the code and the allocator. -/
theorem reserveAbort_of [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S Sr : Nat} (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : ReserveAbort rt S := fun σ h m hpre h1 h2 ↦
  (ProverAsm.Runtime.X64.Reserve.reserve_alloc_relabel id (by rwa [map_relabel_id])
    (ProverAsm.Runtime.X64.FinishGrow.fgSpecQ_of_fgSpec (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _))
      (Nat.dvd_refl 8)) rfl (by omega) (by decide) (by decide) σ h m hpre h1 h2).mono fun _ h ↦ h.imp_right fun h ↦ .of_raw h.1 h.2.1 h.2.2

theorem res_leaf' : (wSc.S1.reg .rsp = some (.ptr 0 0) ∧ wSc.S1.reg .rdi = some (.ptr 0 1032) ∧ wSc.S1.reg .rsi = some (.var 137) ∧
      wSc.S1.reg .rdx = some (.lit 1) ∧ wSc.S1.reg .rcx = some (.lit 8) ∧ wSc.S1.reg .r8 = some (.lit 8)) ∧
    writesWithin wSc.S1 limR = true ∧ stFree none dc.S = true ∧
    callOk2 [] [] rmV (dc.withRet 625) dr 13 wSc.S1 Pred.limA [(0, 1032, 1048)] [] = true ∧
    ((dc.withRet 625).dirty ++ Pred.limA ++ [(0, 1032, 1048)]).all (covered [] (exOf [] rmV) (dc.withRet 625) dr) = true := by
  decide +kernel

variable [Host] {c : Ctx} {p : Ps} {σ : RtState} {g : Nat → BitVec 64} {st st1 : MachineState} {j : Nat} {cp pp : BitVec 64}

/-- `do_reserve_and_handle`'s precondition at the call. -/
theorem grow_pre (G : Lib c) (h : Sta c p (dc.withRet 625) j cp pp σ g st) (hG : LpG j cp pp g)
    (hm : Match ((dc.withRet 625).envAt c.k g st.data) wSc.S1 st1.data) (hj : j < p.N) (hfull : j = cp.toNat) :
    reg st1.data .rdi = c.R + BitVec.ofNat 64 1024 ∧ (reg st1.data .rsi).toNat = j ∧ (reg st1.data .rdx).toNat = 1 ∧
      ReservePreFor 8 8 true c.rt (c.S + walkFrame) σ ⟨cp, pp⟩ st1.data := by
  obtain ⟨⟨hrsp, hdi, hsi, hdx, hcx, hr8⟩, hw, -, hok, -⟩ := res_leaf'
  have hH := h.bas.held
  obtain ⟨hrsp1, hc1, hdf1, -, -⟩ := hH.atCall G.pre G.layout (ra := []) rfl hm hrsp (callOk2_writes hok) limA_fr limA_64
  have h0 := region0 hH.baseG (A := dc.withRet 625) (rest := []) rfl
  have hlf := Prep.leaf_of hH.at2 h0 hH.core.sofar hm hw (by decide : FrLim limR)
  have hso := hc1.sofar
  have hL := G.layout
  have hblk : (⟨cp, pp⟩ : VecHdr).block 8 = [(pp, 8 * cp.toNat)] := block_one (h := ⟨cp, pp⟩) (fun e ↦ by
    have := h.cap4
    have e : cp = 0#64 := e
    rw [e] at this
    exact absurd this (by decide)) 8
  have hrdi : reg st1.data .rdi = c.R + BitVec.ofNat 64 1024 := by
    refine (hm.regs .rdi _ hdi).trans ?_
    show ((dc.withRet 625).envAt c.k g st.data).base 0 + BitVec.ofInt 64 1032 = _
    rw [Env.base_eq (show ((dc.withRet 625).envAt c.k g st.data).regions[0]? = _ from h0)]
    exact Merge.frame_add c 1024
  have hrsi : (reg st1.data .rsi).toNat = j := by
    rw [show reg st1.data .rsi = g 137 from hm.regs .rsi _ hsi, hG.idx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hj h.bas.mid.nLt)
  have hw8 : ∀ {x : Nat} {v : BitVec 64}, 1024 ≤ x → x + 8 ≤ 2448 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 x) 8 v.toNat →
      WordAt st1.data.dmem (c.R + BitVec.ofNat 64 x) 8 v.toNat := fun {x v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hlf.frame (x + i) (by omega) fun q hq ↦ ?_
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    dsimp only
    omega
  have w1 := hw8 (x := 1024) (by decide) (by decide) (hH.word8 (ra := []) rfl (o := 1024) (v := .var 138) (by decide))
  have w2 := hw8 (x := 1032) (by decide) (by decide) (hH.word8 (ra := []) rfl (o := 1032) (v := .var 139) (by decide))
  replace w1 : WordAt st1.data.dmem (c.R + BitVec.ofNat 64 1024) 8 cp.toNat := hG.cap ▸ w1
  replace w2 : WordAt st1.data.dmem (c.R + BitVec.ofNat 64 1032) 8 pp.toNat := hG.ptr ▸ w2
  have hbo : ∀ b ∈ (⟨cp, pp⟩ : VecHdr).block 8, b ∈ p.bl ++ ([(pp, 8 * cp.toNat)] ++ ownR p.N g p.fb) := fun b hb ↦ by
    rw [hblk] at hb
    exact List.mem_append_right _ (List.mem_append_left _ hb)
  have hbl : ∀ b ∈ (⟨cp, pp⟩ : VecHdr).block 8, b ∈ σ.live := fun b hb ↦ hso.live_of_lv (hbo b hb)
  have hfr : ∀ q, InRange (c.R + BitVec.ofNat 64 1024) 16 q → scratchRet c.m0 (c.S + segRunFrame) q := fun q hq ↦
    Prep.win_stack hso (by decide) hq
  have hrt := hso.rtPre
  have hstk : ∀ q, InRange (rspOf st1.data - BitVec.ofNat 64 (c.S + walkFrame)) (c.S + walkFrame + 8) q →
      scratchRet c.m0 (c.S + segRunFrame) q := fun q hq ↦
    scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp1 hq))
  have hR := Prep.win_toNat hL (o := 1024) (by decide)
  have hap : Apart (c.R + BitVec.ofNat 64 1024) 16 (rspOf st1.data - BitVec.ofNat 64 (c.S + walkFrame))
      (c.S + walkFrame + 8) := by
    have hn := (hso.rtPre_callee hrsp1).1.1
    unfold Apart
    rw [KeccakGkr.toNat_sub_of_le hn, hR, ← hrsp1]
    omega
  refine ⟨hrdi, hrsi, by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hdx]; rfl, hso.callRule hL hrsp1 hdf1, hso.rtPre_callee hrsp1, ?_, ?_,
    fun b hb ↦ ?_, fun _ ↦ ⟨by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hcx]; rfl,
      by rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr8]; rfl⟩, ⟨fun b hb ↦ ?_, ?_⟩, ?_, ?_⟩
  · rw [hrdi]
    exact ⟨w1, by rw [BitVec.add_assoc]; exact w2⟩
  · rw [hrsi]
    exact Nat.le_of_eq hfull
  · have hl := hbl b hb
    exact ⟨hl, fun i hi ↦ (hso.live_safe hl (inRange_off0 hi)).1.2, (hso.apart.2.2 b hl).2.1⟩
  · rw [hrdi] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Prep.win_noWrap hL (a := 1024) (n := 16) (by decide) (by decide)
    · rcases List.mem_cons.mp hb with rfl | hb
      · have hst := (hso.rtPre_callee hrsp1).1
        exact stk_noWrap hst.1 hst.2.1
      · exact (hso.apart.2.2 b (hbl b hb)).2.1
  · rw [hrdi]
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ?_⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hap
      · exact apart_of_inRange (n := 16) (by decide) (hc1.pos (hbo b hb)) fun q h1 h2 ↦
          (hso.live_safe (hbl b hb) h2).2 (hfr q h1)
    · exact apart_of_inRange (n := c.S + walkFrame + 8) (Nat.succ_pos _) (hc1.pos (hbo b hb)) fun q h1 h2 ↦
        (hso.live_safe (hbl b hb) h2).2 (hstk q h1)
    · exact (vec_disjoint fun b hb ↦ (hso.apart.2.2 b (hbl b hb)).2.1).2
  · rw [hrdi]
    rintro q ⟨b, hb, hin⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact hrt.2.2.2.1 q (hfr q hin)
  · rw [hrdi]
    exact fun l hl i hi hc ↦ hrt.2.2.2.2.2 l hl i hi (hfr _ hc)

/-- **The steps' `Vec` grown** (617 through the call to 625). -/
theorem grow_step (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) (h : Sta c p (dc.withRet 625) j cp pp σ g st) (hG : LpG j cp pp g)
    (hj : j < p.N) (hfull : j = cp.toNat) (hm : Match ((dc.withRet 625).envAt c.k g st.data) wSc.S1 st1.data)
    (hpc : Stop.Ok ((dc.withRet 625).envAt c.k g st.data) c.k st1 (.call coreReserveSym 625)) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ σ' g' cp' pp', Sta c p dr j cp' pp' σ' g' st2 ∧ LpG j cp' pp' g' ∧ g' 144 = g 144 ∧
      j < cp'.toNat) ∨ AllocAbort st2) st1 := by
  obtain ⟨hrdi, hrsi, hrdx, hP⟩ := grow_pre G h hG hm hj hfull
  obtain ⟨⟨hrsp, -⟩, -, -, hok, hcv⟩ := res_leaf'
  have hpre := G.pre
  have hL := G.layout
  have hH := h.bas.held
  obtain ⟨hrsp1, hc1, -, hs1, -⟩ := hH.atCall hpre hL (ra := []) rfl hm hrsp (callOk2_writes hok) limA_fr limA_64
  have hso := hc1.sofar
  have hblk : (⟨cp, pp⟩ : VecHdr).block 8 = [(pp, 8 * cp.toNat)] := block_one (h := ⟨cp, pp⟩) (fun e ↦ by
    have := h.cap4
    have e : cp = 0#64 := e
    rw [e] at this
    exact absurd this (by decide)) 8
  have hF1 : Fill pp (stp c p.t p.u) j st1.data.dmem := h.fillKeep hs1
  have h' : PHeld c (itOf c) p.u (c.es0 ++ it2Es c p.s p.y p.t p.mark p.es') p.bl ((⟨cp, pp⟩ : VecHdr).block 8 ++ ownR p.N g p.fb) p.tb σ
      (dc.withRet 625) g st := hblk ▸ hH
  have hc1' : PCore c p.u (c.es0 ++ it2Es c p.s p.y p.t p.mark p.es') p.bl ([] ++ ((⟨cp, pp⟩ : VecHdr).block 8 ++ ownR p.N g p.fb)) p.tb σ
      st1.data.dmem := hblk ▸ hc1
  have hsmall := h.bas.small G
  have hn := h.cap4
  let W : MachineData → VecHdr := fun m ↦ ⟨word m.dmem (c.R + BitVec.ofNat 64 1024), word m.dmem (c.R + BitVec.ofNat 64 1032)⟩
  have hW : ∀ {m : MachineData} {v : VecHdr}, RawVecAt m.dmem (c.R + BitVec.ofNat 64 1024) v → W m = v := fun {m v} hv ↦ by
    have e1 := word_of hv.1
    have e2 := word_of hv.2
    rw [BitVec.add_assoc] at e2
    have t : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [t] at e1 e2
    show (⟨_, _⟩ : VecHdr) = v
    rw [e1, show (1032 : Nat) = 1024 + 8 from rfl, BitVec.ofNat_add, e2]
  refine (h'.call hpre hL (bs := (⟨cp, pp⟩ : VecHdr).block 8) (own' := fun m ↦ (W m).block 8 ++ ownR p.N g p.fb)
    (B := dr) rfl (fun b hb ↦ List.mem_append_left _ hb) hm hrsp limA_fr limA_64 hpc
    (Pc := fun m ↦ ReservePreFor 8 8 true c.rt (c.S + walkFrame) σ ⟨cp, pp⟩ m ∧ (reg m .rsi).toNat = j ∧ (reg m .rdx).toNat = 1)
    (Qc := ReservePostFor 8 8 c.rt (c.S + walkFrame) σ ⟨cp, pp⟩) (fun m ⟨h1, h2, h3⟩ ↦ hres σ ⟨cp, pp⟩ m h1 (by omega) (by
      rw [h2, h3]
      unfold newCap
      rw [ite_eq_right (by decide)]
      show 8 * max (j + 1) (max (2 * cp.toNat) 4) + 8 ≤ _
      omega)) ⟨hP, hrsi, hrdx⟩ rfl rfl rfl rfl (σs := []) (res := []) (resM := rmV) (clim := [(0, 1032, 1048)])
    (by decide) (by decide) hok hcv
    (G := fun q ↦ InRange (reg st1.data .rdi) 16 q ∨ InRegions ((⟨cp, pp⟩ : VecHdr).block 8) q)
    (fun q hq ↦ hq.imp_left fun hq ↦ ?_) fun st2 hq ↦ ?_).mono fun st2 h2 ↦ h2.imp_left ?_
  · rw [hrdi] at hq
    have e1 := Prep.win_toNat hL (o := 1024) (by decide)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (Prep.win_noWrap hL (by decide) (by decide)), e1] at hq
    refine ⟨(0, 1032, 1048), List.mem_singleton_self _, c.R - 8#64, 2456, region0 hH.baseG (A := dc.withRet 625) (rest := []) rfl, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
  · obtain ⟨σ', v, hrel, hraw, hcap, -, -, hBL, -, hlive, hmoved, hno, -, hhole, hdf⟩ := hq
    rw [hrdi] at hrel hraw hno
    have hWv := hW hraw
    refine ⟨σ', by rw [hrdi]; exact hrel, hdf, ?_⟩
    rw [hWv]
    refine hc1'.swap hpre hL hrsp1 (fun q hq ↦ hq) hrel (fun q hq ↦ ?_) hhole
      (vec_disjoint fun b hb ↦ (hBL b hb).2.2) (fun b hb ↦ ?_)
      (liveSwap_of_erase (nodup_live hso.apart) hlive)
    · rcases hrel.2.2.2.2.1 q hq with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact absurd hq (hno q ⟨_, List.mem_singleton_self _, h1⟩)
      · exact .inr (.inr h1)
    · rcases hmoved with e | h1
      · rw [e] at hb; exact .inl hb
      · exact .inr (h1 b hb)
  · rintro ⟨σ', h3, hq, hs⟩
    obtain ⟨-, v, -, hraw, hcap, -, -, -, hbytes, -, -, -, -, -, -⟩ := hq
    rw [hrdi] at hraw
    rw [hrsi] at hbytes
    have hWv := hW hraw
    have hcap' : j + 1 ≤ v.cap.toNat := by
      have : (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat ≤ v.cap.toNat := hcap
      omega
    have hg : ∀ i ∈ 132 :: 137 :: 144 :: stGh, gC [] [] rmV ((dc.withRet 625).envAt c.k g st.data) st2.data i = g i := fun i hi ↦ by
      have hd : ∀ i ∈ 132 :: 137 :: 144 :: stGh, (exOf [] rmV).contains i = false := by decide
      exact gC_gok _ _ _ _ _ i (hd i hi)
    have hb0 : ((dc.withRet 625).envAt c.k g st.data).base 0 = c.R - 8#64 :=
      Env.base_eq (show ((dc.withRet 625).envAt c.k g st.data).regions[0]? = _ from
        region0 hH.baseG (A := dc.withRet 625) (rest := []) rfl)
    have g138 : gC [] [] rmV ((dc.withRet 625).envAt c.k g st.data) st2.data 138 = v.cap := by
      show word st2.data.dmem (((dc.withRet 625).envAt c.k g st.data).base 0 + BitVec.ofNat 64 1032) = _
      rw [hb0, Merge.frame_add c 1024]
      exact congrArg VecHdr.cap hWv
    have g139 : gC [] [] rmV ((dc.withRet 625).envAt c.k g st.data) st2.data 139 = v.ptr := by
      show word st2.data.dmem (((dc.withRet 625).envAt c.k g st.data).base 0 + BitVec.ofNat 64 1040) = _
      rw [hb0, Merge.frame_add c 1032]
      exact congrArg VecHdr.ptr hWv
    generalize gC [] [] rmV ((dc.withRet 625).envAt c.k g st.data) st2.data = g' at *
    have hE : ∀ i ∈ stGh, g' i = g i := fun i hi ↦
      hg i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
    have hblk' : v.block 8 = [(v.ptr, 8 * v.cap.toNat)] := block_one (fun e ↦ by
      rw [e] at hcap'
      exact absurd hcap' (Nat.not_succ_le_zero j)) 8
    rw [hWv, hblk'] at h3
    refine ⟨σ', g', v.cap, v.ptr, ⟨⟨h.bas.mid.keep hE (PCore.keepRest hH.core hs fun x hx ↦ ?_), by rw [ownR_congr hE]; exact h3⟩,
      (hg 132 (by decide)).trans h.cnt, by omega, by omega, fun i hi ↦ ?_, h.fpLt, h.nfLe, h.le⟩,
      ⟨(hg 137 (by decide)).trans hG.idx, g138, g139⟩, hg 144 (by decide), hcap'⟩
    · rw [hblk] at hx
      exact List.mem_singleton.mp hx
    · exact wordAt_of_copy hbytes (hF1 i hi) (by omega)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
