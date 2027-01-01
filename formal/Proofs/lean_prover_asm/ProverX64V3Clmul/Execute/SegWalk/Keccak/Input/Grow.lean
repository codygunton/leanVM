module

public import ProverX64V3Clmul.Execute.SegWalk.ListsGrow
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Round
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Err
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushCall
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PreRow
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: `grow_one` on a full `keccak_steps`

`input_grow`: from `keccak_input`'s `Ok` with `keccak_steps` full (5746), the walk `wG` calls
`grow_one` (`GrowOneE ρ lanesGrowOneSym 200 8`) on its `RawVecInner` (RDI `la`, from
`1328(%rsp)`); back at 5749 the push's state (`AtPush`): the new block live in place of the old one
(`LiveSwap`), handed out by `grow_one` (`Handed`, shifted to the reads' end `m`), holding the old
elements; the capacity `max (2 cap) 4`, so room for one more. `grow_one`'s failure is a stop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOneSpecFor GrowOnePreFor)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

/-- A `Vec`'s block, its capacity not zero. -/
theorem block_of_ne {h : VecHdr} {sz : Nat} (hc : h.cap ≠ 0) :
    h.block sz = [(h.ptr, sz * h.cap.toNat)] := by
  unfold VecHdr.block
  split
  · contradiction
  · rfl

theorem cap_ne_of_toNat {h : VecHdr} (hc : h.cap.toNat ≠ 0) : h.cap ≠ 0 := fun h0 ↦
  hc (by rw [h0]; rfl)

/-- **A block handed from `d`** is handed from an earlier `m` with the same RSP whose memory `d`
keeps. -/
theorem handed_back {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m d d' : MachineData}
    (hk : Kept m.dmem d.dmem) (hr : rspOf m = rspOf d) {b : BitVec 64} {n : Nat}
    (hd : Handed S σ σ' G d d' b n) : Handed S σ σ' G m d' b n :=
  ⟨hd.1, hd.2.1, fun i hi ↦ ⟨(hd.2.2 i hi).1.imp_right (Or.imp_left (isNone_of_kept hk)),
    (hd.2.2 i hi).2.1, by unfold scratchRet; rw [hr]; exact (hd.2.2 i hi).2.2⟩⟩

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {s : SegMem GPow} {m : MachineData} {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

/-- **`grow_one` on a full `keccak_steps`** (5746 to 5749): the push's state, or a stop. -/
theorem input_grow (hpl : KOn ρ k c la) (H : OpPre c) (P : LanesPre c la hk ks)
    (M : Mid c la hk s m) (hS : StepAt c hk s m σ1 h1 tb1) (hrm : Room ρ s 1 1)
    (hlanes : AnyStop ρ ∨ ks.size ≤ ProverAsm.Model.Execute.maxSteps)
    (hlaW : WordAt c.m0.dmem (c.R + 1328#64) 8 la.toNat)
    (hG : GrowOneE ρ lanesGrowOneSym 200 8 c.rt c.S) {lanes : KeccakState}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 5746)) (A : AfterIn c σ1 m lOk st.data)
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 ks.size) (hfull : ks.size = hk.cap.toNat)
    (hw : ∀ i (hi : i < 25),
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 (528 + 8 * i)) 8 lanes[i].toNat ∧
        WordAt st.data.dmem (c.R + BitVec.ofNat 64 (848 + 8 * i)) 8 lanes[i].toNat) {fill : Nat}
    (hfill : WordAt st.data.dmem (c.R + BitVec.ofNat 64 1792) 8 fill) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 5749) ∧
      ∃ σ2 hk2, AtPush c σ1 m la hk ks lanes fill σ2 hk2 st'.data) ∨ ρ.Stp st') st := by
  obtain ⟨M', hS'⟩ := Mid.of_frame H P M hS (L := lOk) lOk_ok (by decide) A.frame A.rsp A.df
    A.r15 A.hole A.kept
  obtain ⟨hs0, -, hOn, hF, -, -, hbl, -⟩ := hS'
  have hrsp : rspOf st.data = c.R := A.rsp
  have hU := hpl.at_step H hs0 (fun _ h ↦ h) M'.ranges hrm
  obtain ⟨hS8, htop, e8⟩ := nums H
  have hnwOld : ∀ q ∈ hk.block lanesBytes, NoWrap q.1 q.2 := fun q hq ↦ (P.live q hq).2.2
  have hlaD : WordAt st.data.dmem (c.R + BitVec.ofNat 64 1328) 8 la.toNat :=
    mid_word H M' (by decide) (by decide) (by decide) hlaW
  have hhdr : VecHdrAt st.data.dmem la hk ks.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree P.hdr fun p hp ↦ M'.lanes p (.inl hp)
  have la16 : ∀ {p}, InRange la 16 p → InRange la 24 p := fun hp ↦
    ProverX64V3Clmul.Execute.LoopEnv.inRange_mono (by decide) hp
  have hFnw : NoWrap (frameReg c.R).1 (frameReg c.R).2 := hF.noWrap
  have notLaF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ InRange la 24 p :=
    fun p hp hl ↦ not_inRange_of_apart' P.noWrap hFnw (P.frame _ List.mem_cons_self) hl hp
  have notOldF : ∀ p, InRegions (hk.block lanesBytes) p →
      ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p := fun p ⟨q, hq, hin⟩ hp ↦
    not_inRange_of_apart' (hnwOld q hq) hFnw (P.frame q (List.mem_cons_of_mem _ hq)) hin hp
  -- `grow_one`'s call (`wG`).
  set env := cG.envAt k (gI c.R la 0) st.data with henv
  have hwf : env.WFRo := wf_frame rfl ⟨hF.mapped, hF.noWrap⟩
  have hm0 : Match env cG.S st.data := match_frame rfl rfl rfl rfl rfl rfl rfl hrsp
  obtain ⟨hww, hrspL, hrdiL, hrbxL, hr15L⟩ := g_leaf
  refine hpl.walk_then g_eq hwf (env_in fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hpl.frame _ le_rfl) ⟨rfl, trivial⟩ hpc hm0 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hk4 : Kept st.data.dmem st4.data.dmem := hm4.kept_ro hwf
  have hraw4 := hm4.sameOutside_within hwf hww
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2808) := reg0 (X := cG) rfl
  have hsF4 : SameOutside st.data.dmem st4.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    hraw4.mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      dsimp only at hb h1 h2
      rw [hb0] at hb
      cases hb
      show InRange (c.R - 8#64) 2808 a
      rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)]
      rw [e8] at h1 h2
      omega
  have hs4 : SameOutside st.data.dmem st4.data.dmem (FrOff c [(0, 8)]) := hraw4.mono fun a ha ↦
    frame_writes (X := cG) rfl rfl (by omega) (by simp) ha
  have hf4 := frame_of_frOff H hOn hF hrsp (by decide) hk4 hs4
  have hrsp4 : rspOf st4.data = c.R - 8#64 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs .rsp _ hrspL]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf4 : st4.data.df = false := hm4.df.trans A.df
  have hCP := SegOn.call hOn hF hrsp M'.align hrsp4 hdf4 hk4 hsF4
  have hrdi4 : reg st4.data .rdi = la := (hm4.regs .rdi _ hrdiL).trans (by
    show env.load 0 (1328 + 8) 8 = la
    exact (frame_load (X := cG) rfl hlaD).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
  have hrbx4 : reg st4.data .rbx = BitVec.ofNat 64 ks.size := (hm4.regs .rbx _ hrbxL).trans hrbx
  have hr154 : reg st4.data .r15 = reg m .r15 := (hm4.regs .r15 _ hr15L).trans A.r15
  have hhdr4 : VecHdrAt st4.data.dmem la hk ks.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hhdr fun p hp ↦ hsF4 p fun hf ↦ notLaF p hf hp
  -- `grow_one`'s precondition.
  have eS : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  have hPre : GrowOnePreFor 200 c.rt c.S σ1 hk st4.data := by
    unfold GrowOnePreFor
    rw [hrdi4]
    refine ⟨(by call_rule hdf4), hCP.rt, ⟨hhdr4.1, hhdr4.2.1⟩, P.cap, fun y hy ↦ ⟨(hbl y hy).1,
      fun i hi ↦ hk4 _ ((hbl y hy).2.1 i hi), (hbl y hy).2.2⟩, ⟨fun x hx ↦ ?_, ?_⟩,
      fun p ⟨q, hq, hin⟩ ↦ ?_, fun l hl i hi h ↦ P.got l hl i hi (la16 h)⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · have := P.noWrap; unfold NoWrap at this ⊢; dsimp only; omega
      · exact stack_noWrap hCP.rt.1
      · exact hnwOld x hx
    · refine List.pairwise_cons.2 ⟨fun z hz ↦ ?_, List.pairwise_cons.2 ⟨fun z hz ↦ ?_, ?_⟩⟩
      · simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · have := P.stack _ List.mem_cons_self
          unfold stackRegion Apart; dsimp only at this ⊢; rw [hrsp4, eS]; unfold Apart at this
          rw [eS] at this; omega
        · have := (List.pairwise_cons.1 P.disj.2).1 z hz
          unfold Apart at this ⊢; dsimp only at this ⊢; omega
      · have := P.stack z (List.mem_cons_of_mem _ hz)
        unfold stackRegion Apart; dsimp only; rw [hrsp4, eS]; unfold Apart at this
        rw [eS] at this; omega
      · unfold VecHdr.block; split <;> simp
    · rw [List.mem_singleton.1 hq] at hin
      exact lanes_not_own H P hs0 (.inl (la16 hin))
  have hoffL : ∀ q, InRange (reg st4.data .rdi) 16 q ∨ InRegions (hk.block 200) q → ¬ Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 q := by
    rw [hrdi4]
    rintro q (hq | ⟨b, hb, hq⟩) hf
    · have hl := lanes_off H P hs0 (List.mem_cons_self (a := (la, 24)) (l := hk.block lanesBytes))
      exact foot_off hOn P.noWrap hl.1 hl.2.1 hl.2.2 (la16 hq) hf
    · have hl := lanes_off H P hs0 (List.mem_cons_of_mem _ hb)
      exact foot_off hOn (hnwOld b hb) hl.1 hl.2.1 hl.2.2 hq hf
  refine call_leafSOS hpc4 (hG σ1 hk) ⟨hPre, hpl.hin.onStk hrsp4, fun d q hq ↦ hpl.steps d q (la16 (by rw [← hrdi4]; exact hq)),
    hU.hin.thaw_off hCP.toSegOn rfl hoffL, hlanes.imp_right fun h ↦ growFits_steps (by decide) h (by omega)⟩ (fun st5 hpc5 hrsp5 hQ ↦ ?_)
    fun st' h ↦ .done _ (.inr h)
  -- Back from `grow_one` (5749).
  obtain ⟨σ2, hk2, hrt, hraw, hcapP, hcap63, -, hlive, hbytes, hl, hmv, hno, -, hhk5, hdf5⟩ := hQ
  have hk5 : Kept st4.data.dmem st5.data.dmem := hpl.full.kept (hpl.hin.rt ▸ hCP.rt.2.1) (hpl.hin.rt ▸ hrt.2.1) hrt.2.2.1
    (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hbl b hb).1, hin⟩) hrt.1.2
  rw [hrdi4] at hrt hraw hno
  have hcapP' : hk2.cap.toNat = max (2 * hk.cap.toNat) 4 := hcapP
  have hcap4 : 4 ≤ hk2.cap.toNat := hcapP' ▸ Nat.le_max_right _ _
  have hcap2 : 2 * hk.cap.toNat ≤ hk2.cap.toNat := hcapP' ▸ Nat.le_max_left _ _
  have hrsp5' : rspOf st5.data = c.R := by rw [hrsp5, hrsp4]; exact BitVec.sub_add_cancel _ _
  have hpost := ProverX64V3Clmul.KeccakGkr.Frame.of_postRel hrt fun _ h ↦ .inr h
  have hfS : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2 (FrOff c [(0, 8)])
      (fun p ↦ InRange la 16 p ∨ InRegions (hk.block lanesBytes) p) st.data st5.data :=
    (hf4.trans hpost).mono (fun p hp ↦ hp.elim id (scratch_frOff H hrsp4)) fun p hp ↦
      hp.elim False.elim id
  have hfin : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
      (fun p ↦ FrOff c lOk p ∨ InRange la 16 p) (InRegions (hk.block lanesBytes)) m st5.data :=
    ProverX64V3Clmul.KeccakGkr.Frame.giftW ((A.frame.trans hfS).mono
      (W' := fun p ↦ FrOff c lOk p ∨ InRange la 16 p)
      (G' := fun p ↦ InRegions (hk.block lanesBytes) p ∨ InRange la 16 p)
      (fun p hp ↦ hp.elim .inl fun h ↦ .inl (h.mono (by decide)))
      fun p hp ↦ hp.elim False.elim fun h ↦ h.elim .inr .inl) (A.kept.trans (hk4.trans hk5)) (fun p h ↦ .inr h)
      fun p ho h ↦ absurd ho (hno p ⟨_, List.mem_singleton_self _, h⟩)
  have hfm4 := A.frame.trans hf4
  have hla0 : LiveApart σ1 st.data.dmem := hOn.rt.2.2.1
  -- `keccak_steps`' length word, kept.
  have hlenW : WordAt st5.data.dmem (la + 16#64) 8 ks.size :=
    hhdr4.2.2.1.of_agree fun i hi ↦ by
      have e : la + 16#64 + BitVec.ofNat 64 i = la + BitVec.ofNat 64 (16 + i) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]
      rw [e]
      have hp24 : InRange la 24 (la + BitVec.ofNat 64 (16 + i)) := inRange_off0 (by omega)
      have hnot16 : ¬ InRange la 16 (la + BitVec.ofNat 64 (16 + i)) := fun h ↦ by
        have hnw := P.noWrap
        unfold NoWrap at hnw
        rw [ProverX64V3Clmul.Runtime.inRange_iff (show NoWrap la 16 by unfold NoWrap; omega),
          ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at h
        omega
      refine hpost.get_eq (lanes_not_own H P hs0 (.inl hp24))
        (fun h ↦ fr_lanes H P (L := [(0, 8)]) (by decide) (.inl hp24) (scratch_frOff H hrsp4 h))
        (fun h ↦ h.elim hnot16 fun ⟨q, hq, hin⟩ ↦ not_inRange_of_apart' P.noWrap (hnwOld q hq)
          ((List.pairwise_cons.1 P.disj.2).1 q hq) hp24 hin)
        (hk4 _ (lanes_mapped P M' (.inl hp24)))
  have hroom : ks.size < hk2.cap.toNat := by
    rw [hfull]
    omega
  have hcapNe : hk2.cap ≠ 0 := cap_ne_of_toNat (by omega)
  -- The old elements.
  have hold : ∀ i < lanesBytes * ks.size, st5.data.dmem.get? (hk2.ptr + BitVec.ofNat 64 i) =
      m.dmem.get? (hk.ptr + BitVec.ofNat 64 i) := by
    intro i hi
    have hi' : i < lanesBytes * hk.cap.toNat := by rw [← hfull]; exact hi
    have hcap0 : hk.cap ≠ 0 := cap_ne_of_toNat fun h0 ↦ by
      rw [h0] at hi'; omega
    have hmem : (hk.ptr, lanesBytes * hk.cap.toNat) ∈ hk.block lanesBytes := by
      rw [block_of_ne hcap0]; exact List.mem_singleton_self _
    have hinR : InRange hk.ptr (lanesBytes * hk.cap.toNat) (hk.ptr + BitVec.ofNat 64 i) :=
      inRange_off0 hi'
    have hinO : InRegions (hk.block lanesBytes) (hk.ptr + BitVec.ofNat 64 i) :=
      ⟨(hk.ptr, lanesBytes * hk.cap.toNat), hmem, hinR⟩
    have hsm : (m.dmem.get? (hk.ptr + BitVec.ofNat 64 i)).isSome := lanes_mapped P M (.inr hinO)
    have e4 : st4.data.dmem.get? (hk.ptr + BitVec.ofNat 64 i) =
        m.dmem.get? (hk.ptr + BitVec.ofNat 64 i) :=
      hfm4.get_eq (lanes_not_own H P hs0 (.inr hinO))
        (fun h ↦ h.elim (fr_lanes H P lOk_ok (.inr hinO)) (fr_lanes H P (by decide) (.inr hinO)))
        (fun h ↦ h.elim False.elim False.elim) hsm
    rw [← e4]
    refine RowKit.get?_moved' hbytes hi' ?_
    rw [e4]; exact hsm
  -- The live blocks.
  have hl' : σ2.live = hk2.block lanesBytes ++ (hk.block lanesBytes).foldl List.erase σ1.live := hl
  have hswap : LiveSwap σ1 σ2 (hk.block lanesBytes) (hk2.block lanesBytes) := fun y ↦ by
    rw [hl', List.mem_append]
    rcases RowKit.block_cases hk (sz := lanesBytes) (by decide) with he | ⟨he, hpos⟩ <;> rw [he]
    · simp only [List.foldl_nil, List.not_mem_nil]
      tauto
    · simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
      rw [mem_erase_iff hla0.2.1 hpos]
      tauto
  -- The new block, handed out.
  have hhand : ∀ b ∈ hk2.block lanesBytes,
      Handed (c.S + 8) σ1 σ2 (InRegions (hk.block lanesBytes)) m st5.data b.1 b.2 := by
    rcases hmv with he | hall
    · exfalso
      have he' : hk2.block lanesBytes = hk.block lanesBytes := he
      rw [block_of_ne hcapNe] at he'
      by_cases h0 : hk.cap = 0
      · have : hk.block lanesBytes = [] := by
          unfold VecHdr.block
          split
          · rfl
          · contradiction
        rw [this] at he'
        cases he'
      · rw [block_of_ne h0] at he'
        have h2 := congrArg Prod.snd (List.head_eq_of_cons_eq he')
        dsimp only at h2
        have : hk.cap.toNat ≠ 0 := fun h ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        rw [show lanesBytes = 200 from rfl] at h2
        omega
    · intro b hb
      exact handed_back A.kept (by rw [A.rsp, M.rsp])
        (handed_shift H hF hrsp hk4 hrsp4 (hall b hb) (fun _ h ↦ h) notOldF)
  -- The lanes' words, kept.
  have keepW : ∀ {o : Nat}, o + 8 ≤ 2800 → avoids [(0, 8)] o 8 = true → ∀ {v : Nat},
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v →
      WordAt st5.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun {o} hon hA {v} hwv ↦
    hwv.of_agree fun i hi ↦ by
      have hin := inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi
      have hpf := (Arith.frame_range H.toHFrame (by decide) hon).2.2 _ hin
      exact hfS.get_eq (hF.notOwned _ ⟨_, List.mem_singleton_self _, hpf⟩)
        (fr_avoid H hon (by decide) hA hin)
        (fun h ↦ h.elim (fun h ↦ notLaF _ hpf (la16 h)) fun h ↦ notOldF _ h hpf)
        (mapped_byte hF.mapped hpf)
  have hav : ∀ o, 8 ≤ o → avoids [(0, 8)] o 8 = true := fun o ho ↦ by
    simp only [avoids, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
      decide_eq_true_eq]
    omega
  exact .done _ (.inl ⟨hpc5, σ2, hk2,
    { frame := hfin
      kept := A.kept.trans (hk4.trans hk5)
      rsp := hrsp5'
      df := hdf5
      r15 := (hrt.1.1 .r15 rfl).trans hr154
      rbx := (hrt.1.1 .rbx rfl).trans hrbx4
      hdr := ⟨hraw.1, hraw.2, hlenW, hroom.le⟩
      room := hroom
      cap63 := hcap63
      live := hlive
      old := hold
      swap := hswap
      handed := .inr hhand
      lanesW := fun i hi ↦ ⟨keepW (by omega) (hav _ (by omega)) (hw i hi).1,
        keepW (by omega) (hav _ (by omega)) (hw i hi).2⟩
      fillW := keepW (by decide) (hav _ (by decide)) hfill
      hole := A.hole.trans
        ((HoleKept.of_sameOutside hsF4 fun p hp ↦ mapped_byte hF.mapped hp).trans hhk5) }⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
