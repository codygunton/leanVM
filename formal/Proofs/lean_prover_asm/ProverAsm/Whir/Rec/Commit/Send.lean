module

public import ProverAsm.Whir.Rec.Commit.Root3
public import ProverAsm.Whir.Rec.Commit.Walks5
public import ProverAsm.Whir.Rec.Commit.Vals
public import ProverX64V3Clmul.Mle.FillTab.Bridge
public import ProverAsm.Whir.Rec.Kit.Duplex
public import ProverAsm.Contract.Bus.BalanceCallees
import all ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Heavy

/-!
# A level's next commitment: the out-of-domain value is sent

`value_send` (3193 to 3209): the value is observed and appended to the proof; the next directive calls `grind`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap rcSize PsCallPre observeSym ObserveSpec ObservePre ObservePost observeStack)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Contract.Bus.BalanceCallees (sendLabel SendPre SendPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts from directive 3193 on: the `ProverState` and the value's words. -/
def gE2 (a : RecArgs) (m0 : MachineData) (y : E) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 24 => a.ps
  | 40 => BitVec.ofNat 64 (eWord y 0)
  | 41 => BitVec.ofNat 64 (eWord y 1)
  | 42 => BitVec.ofNat 64 (eWord y 2)
  | _ => 0

def limE2 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1952, 1960), (0, 3144, 3168)]

def limE3 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 3144, 3168)]

/-- The ranges that the sending writes. -/
def frsE : List (Nat × Nat) := frOf limE2 ++ [] ++ (frOf limE3 ++ []) ++ []

end

public section

theorem send_callee : sendLabel ∈ recCallees := callee_mem 3207 (by decide +kernel) (by decide +kernel)

theorem eWord_lt (y : E) (j : Nat) : eWord y j < 2 ^ 64 := by
  unfold eWord ProverAsm.Statement.limbWords
  rcases j with _ | _ | _ | j
  · exact y.c0.lane.toNat_lt
  · exact y.c1.lane.toNat_lt
  · exact y.c2.lane.toNat_lt
  · exact Nat.two_pow_pos _

/-- **A scalar in the frame** from its three words. -/
theorem scalar_at {m0 m : MachineData} {o : Nat} {y : E} (h0 : FrWord m0 o (eWord y 0) m) (h1 : FrWord m0 (o + 8) (eWord y 1) m) (h2 : FrWord m0 (o + 16) (eWord y 2) m) : BytesAt m.dmem (fr m0 o) y.toBytes := by
  refine eAt_bytes ⟨h0, ?_, ?_⟩
  · have := h1
    unfold FrWord at this
    rwa [fr_off] at this
  · have := h2
    unfold FrWord at this
    rwa [fr_off] at this

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

/-- **The cut after `observe`.** -/
theorem observe_back (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hn : observeStack + (recFrame + 8) ≤ S)
    (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hrdi : reg m .rdi = a.ps) {y : E} {m' : MachineData} (hpost : ObservePost sp y m m')
    (hsp : rspOf m' = rspOf m + 8#64) :
    MidBase rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own recFrame σ' lines' own ([] ++ []) m' ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      ProverAsm.Statement.Whir.ProverStateAt m'.dmem a.ps (observed sp y) proof openings pb := by
  obtain ⟨h1, h2, h3, h4⟩ := hpost
  rw [hrdi] at h1 h2
  have hpn : a.ps.toNat + 288 ≤ 2 ^ 64 := (H.regs _ List.mem_cons_self).1.1
  have hst : ∀ {q}, InRange a.ps ProverAsm.Statement.Transcript.stateSize q → InRange a.ps 288 q := fun {q} h ↦ by
    unfold InRange ProverAsm.Statement.Transcript.stateSize at *
    omega
  have hM := (Mid.start hk).toMidBase.wrote H hAr (L' := []) hn hsp h4 h3.2 (W := InRange a.ps ProverAsm.Statement.Transcript.stateSize) h2 (fun q hq ↦ .inr (.inl (hst hq)))
    (fun o ho hq ↦ ((slot_cases H hAr (F := recFrame) (by omega) ho).1.2.2 ⟨_, List.mem_cons_self, hst hq⟩).elim) fun b hb q hq hw ↦ hk.own_ps H hb hq (hst hw)
  refine ⟨hM, h3.1, proverState_fs (fun o' k' h6 h7 i hi ↦ h2 _ fun h ↦ ?_) hM.same hbl h1 hps⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  rcases h with h | h
  · rw [inRange_iff (by unfold ProverAsm.Statement.Transcript.stateSize; omega), toNat_add_ofNat _ _ (by omega)] at h
    unfold ProverAsm.Statement.Transcript.stateSize at h
    omega
  · exact H.stk_blocks (stk_ret H (hk.callee_ret H (by omega) hn (ProverX64V3Clmul.Mle.FillTab.scratchRet_of_scratch h))) ⟨_, List.mem_cons_self, inRange_lt' (show _ < 288 by omega)⟩

/-- **From 3193 to 3209.** -/
theorem value_send (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hobs : ObserveSpec)
    (hspec : ∀ σ sp proof openings h bs, SpecOrAbort (Kraken.label! sendLabel) (SendPre rt Sr σ sp proof openings h bs) (SendPost rt Sr σ sp proof openings h bs)) (hSo : observeStack + (recFrame + 8) ≤ S)
    (hSr : Sr + (recFrame + 8) ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 3193)) (hr : Reaches s0 st)
    {y : E} (r14 : reg st.data .r14 = BitVec.ofNat 64 (eWord y 0)) (r11 : reg st.data .r11 = BitVec.ofNat 64 (eWord y 1)) (r13 : reg st.data .r13 = BitVec.ofNat 64 (eWord y 2)) (r15 : reg st.data .r15 = fr m0 3136)
    (w7824 : FrWord m0 7824 a.ps.toNat st.data)
    (hps : ProverAsm.Statement.Whir.ProverStateAt st.data.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) (hg : sp.ground = none)
    {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (v : VecHdr), CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' (without own ((hdrOf pb.proof).block 1) ++ v.block 1) st'.data →
      FrSame m0 recFrame frN frsE st.data.dmem st'.data.dmem → OwnSame (without own ((hdrOf pb.proof).block 1)) st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + 3209) →
      reg st'.data .rdi = a.ps → reg st'.data .r14 = BitVec.ofNat 64 (eWord y 0) → reg st'.data .r13 = BitVec.ofNat 64 (eWord y 2) → FrWord m0 1944 (eWord y 1) st'.data →
      reg st'.data .r15 = fr m0 3136 → reg st'.data .r12 = reg st.data .r12 → reg st'.data .rbx = reg st.data .rbx →
      (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length →
      ProverAsm.Statement.Whir.ProverStateAt st'.data.dmem a.ps (observed sp y) (proof ++ y.toBytes) openings (withProof pb v) → Reaches s0 st' → R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have stk : ∀ {m1 m2 : MachineData}, (∀ q, ¬ scratchRet m0 S q → m2.dmem.get? q = m1.dmem.get? q) → Eqs m1.dmem m2.dmem a.ps 288 := fun h i hi ↦ h _ fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, inRange_lt' hi⟩
  have ev : ∀ j, (BitVec.ofNat 64 (eWord y j)).toNat = eWord y j := fun j ↦ nat64 (eWord_lt y j)
  -- the value is stored and observed
  refine walk0 (g := gE2 a m0 y) H hAr hS hp hk wE2 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atE2, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r14)
    · exact .inr (.inr r11)
    · exact .inr (.inr r13)
    · exact .inr (.inl ⟨3136, rfl, r15⟩)
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl, rfl, by decide, w7824⟩
  have hA2 : Reads atE2 recFrame 8 S m0 st.data.dmem (gE2 a m0 y) [] := reads0 rfl rfl
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limE2) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! observeSym ∧ retOf st1.data = Host.addrOf (k + 3201) := hl.2.2
  have hk1 := hM1.kept
  have g1 : reg st1.data .rdi = a.ps := rg .rdi rfl
  have g2 : reg st1.data .rsi = fr m0 3136 := rp .rsi rfl
  have y0 := frw (o := 3136) (v := .var 40) (by decide +kernel)
  have y1 := frw (o := 3144) (v := .var 41) (by decide +kernel)
  have y2 := frw (o := 3152) (v := .var 42) (by decide +kernel)
  have y3 := frw (o := 1944) (v := .var 41) (by decide +kernel)
  rw [show ((Sym.var 40).eval (atE2.envAt k (gE2 a m0 y) st.data)).toNat = eWord y 0 from ev 0] at y0
  rw [show ((Sym.var 41).eval (atE2.envAt k (gE2 a m0 y) st.data)).toNat = eWord y 1 from ev 1] at y1 y3
  rw [show ((Sym.var 42).eval (atE2.envAt k (gE2 a m0 y) st.data)).toNat = eWord y 2 from ev 2] at y2
  have hps1 : ProverAsm.Statement.Whir.ProverStateAt st1.data.dmem a.ps sp proof openings pb :=
    Eqs.proverState (stk (ro_leaf H hAr hA2 hk (by decide) hS hl rfl (by omega) (f' := recFrame + 8) (o := 0) (lim := limE2) (by decide +kernel) (by decide)).2.2) hM1.same hbl hps
  have hpre : ObservePre sp y st1.data := by
    obtain ⟨d1, -, d3, -, ⟨d5, d6⟩, -, -⟩ := psRc_pre hE hI htb hk1 hSo (o := 3136) (n := 24) (by decide) (by decide) hps1 hbl hnd
    have d7 : ([ProverAsm.Statement.TranscriptTier.stackRegion st1.data observeStack, (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (a.ps, ProverAsm.Statement.TranscriptTier.psSize), (fr m0 3136, 24)]).Pairwise
        fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
      have hs : ([ProverAsm.Statement.TranscriptTier.stackRegion st1.data observeStack, (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (fr m0 3136, 24), (a.ps, ProverAsm.Statement.TranscriptTier.psSize)]).Pairwise
          fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := d6.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
      exact ((List.Perm.swap _ _ _).cons _ |>.cons _ |>.pairwise_iff fun {x y} h ↦ Or.symm h).mp hs
    have shr : ∀ r : BitVec 64 × Nat, Apart r.1 r.2 a.ps ProverAsm.Statement.TranscriptTier.psSize → Apart r.1 r.2 a.ps ProverAsm.Statement.Transcript.stateSize := fun r h ↦ by
      unfold Apart ProverAsm.Statement.TranscriptTier.psSize ProverAsm.Statement.Transcript.stateSize at *
      omega
    unfold ObservePre
    dsimp only
    rw [g1, g2]
    refine ⟨d1, d3.1, rcAt hE hI htb hk1, hps1.1, hg, scalar_at y0 y1 y2, fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact d5 _ List.mem_cons_self
      · exact d5 (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) (by simp)
      · have := (H.regs _ List.mem_cons_self).1.1
        unfold NoWrap ProverAsm.Statement.Transcript.stateSize at *
        have : a.ps.toNat + 288 ≤ 2 ^ 64 := this
        simp only
        omega
      · exact d5 (fr m0 3136, 24) (by simp)
    · obtain ⟨p1, p2⟩ := List.pairwise_cons.mp d7
      obtain ⟨p3, p4⟩ := List.pairwise_cons.mp p2
      obtain ⟨p5, -⟩ := List.pairwise_cons.mp p4
      refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr ?_⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact p1 _ (by simp)
        · exact shr _ (p1 (a.ps, _) (by simp))
        · exact p1 (fr m0 3136, 24) (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact shr _ (p3 (a.ps, _) (by simp))
        · exact p3 (fr m0 3136, 24) (by simp)
      · exact (shr _ (p5 (fr m0 3136, 24) (by simp)).symm).symm
  refine lib_step (hobs sp y) hpc1.1 hpre hr1 fun st2 hpc2 hsp2 hq _ hr2 ↦ ?_
  obtain ⟨hM2, hsv2, hps2⟩ := observe_back H hAr hk1 hSo hps1 hbl g1 hq hsp2
  -- the value is stored again and sent
  have hk2 := hM2.kept
  have wps1 : FrWord m0 7824 a.ps.toNat st1.data := hM1.word w7824 (by decide) (by decide)
  refine walk0 (g := gE2 a m0 y) H hAr hS hp hk2 wE3 rfl rfl rfl rfl rfl rfl (hpc2.trans hpc1.2) ?_ ?_ ⟨rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atE3, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((hsv2 _ rfl).trans (rg .r14 rfl)))
    · exact .inr (.inr ((hsv2 _ rfl).trans (rg .r13 rfl)))
    · exact .inr (.inl ⟨3136, rfl, (hsv2 _ rfl).trans (rp .r15 rfl)⟩)
  · intro w hw
    simp only [atE3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine ⟨rfl, rfl, by decide, ?_⟩
      show FrWord m0 1944 (BitVec.ofNat 64 (eWord y 1)).toNat st2.data
      rw [ev 1]
      exact hM2.word y3 rfl (by decide)
    · exact ⟨rfl, rfl, by decide, hM2.word wps1 rfl (by decide)⟩
  have hA3 : Reads atE3 recFrame 8 S m0 st2.data.dmem (gE2 a m0 y) [] := reads0 rfl rfl
  obtain ⟨hM3, frw3, rg3, rp3⟩ := leaf0 H hAr hS hk2 rfl rfl hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limE3) (by decide +kernel) (by decide)
  have hpc3 : st3.pc = Kraken.label! sendLabel ∧ retOf st3.data = Host.addrOf (k + 3208) := hl3.2.2
  have hk3 := hM3.kept
  have q1 : reg st3.data .rdi = a.ps := rg3 .rdi rfl
  have q2 : reg st3.data .rsi = fr m0 3136 := rp3 .rsi rfl
  have z0 := frw3 (o := 3136) (v := .var 40) (by decide +kernel)
  have z1 := frw3 (o := 3144) (v := .var 41) (by decide +kernel)
  have z2 := frw3 (o := 3152) (v := .var 42) (by decide +kernel)
  rw [show ((Sym.var 40).eval (atE3.envAt k (gE2 a m0 y) st2.data)).toNat = eWord y 0 from ev 0] at z0
  rw [show ((Sym.var 41).eval (atE3.envAt k (gE2 a m0 y) st2.data)).toNat = eWord y 1 from ev 1] at z1
  rw [show ((Sym.var 42).eval (atE3.envAt k (gE2 a m0 y) st2.data)).toNat = eWord y 2 from ev 2] at z2
  have hps3 : ProverAsm.Statement.Whir.ProverStateAt st3.data.dmem a.ps (observed sp y) proof openings pb :=
    Eqs.proverState (stk (ro_leaf H hAr hA3 hk2 (by decide) hS hl3 rfl (by omega) (f' := recFrame + 8) (o := 0) (lim := limE3) (by decide +kernel) (by decide)).2.2) hM3.same hbl hps2
  have hpre3 : SendPre rt Sr σ' (observed sp y) proof openings (heapOf pb) y.toBytes st3.data := by
    obtain ⟨d1, d2, d3, d4, ⟨d5, d6⟩, d7, d8⟩ := psRc_pre hE hI htb hk3 hSr (o := 3136) (n := 24) (by decide) (by decide) hps3 hbl hnd
    unfold SendPre
    dsimp only
    rw [q1, q2]
    refine ⟨⟨d1, d2, d3, d4, ⟨fun r hr ↦ d5 r ?_, d6.sublist ?_⟩, fun q ⟨r, hr, hq⟩ ↦ d7 q ⟨r, ?_, hq⟩, d8⟩, eBytes_length y, scalar_at z0 z1 z2⟩
    · rcases List.mem_cons.mp hr with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact .cons_cons _ (.cons _ (List.Sublist.refl _))
    · rcases List.mem_cons.mp hr with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine call_step (hspec σ' (observed sp y) proof openings (heapOf pb) y.toBytes) hpc3.1 hpre3 hr3 (fun st4 hpc4 hsp4 hq hr4 ↦ ?_) fun st4 hr4 ha ↦ stop st4 (rec_sub send_callee hr3 hpc3.1 hr4 ha)
  unfold SendPost at hq
  rw [q1] at hq
  obtain ⟨σ'', v, k1, k2, k3, k4, k5, k6⟩ := grown_back H hAr hk3 hSr hps3 hbl hq (fun h ↦ by have := congrArg List.length h; rw [List.length_append, eBytes_length] at this; simp at this) (rsp_back H hk3 hS hsp4)
  have w4 : FrWord m0 1944 (eWord y 1) st4.data := k2.frWord (hM3.word (hM2.word y3 rfl (by decide)) (by decide) (by decide)) rfl (by decide)
  have p4 : FrWord m0 7824 a.ps.toNat st4.data := k2.frWord (hM3.word (hM2.word wps1 rfl (by decide)) (by decide) (by decide)) rfl (by decide)
  -- the last move
  refine walk0 (g := gE2 a m0 y) H hAr hS hp k1 wE4 rfl rfl rfl rfl rfl rfl (hpc4.trans hpc3.2) ?_ ?_ ⟨trivial, trivial⟩ hr4 ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
  · intro p hp'
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl rfl
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl, rfl, by decide, p4⟩
  have hA4 : Reads atE4 recFrame 8 S m0 st4.data.dmem (gE2 a m0 y) [] := reads0 rfl rfl
  obtain ⟨hM5, frw5, rg5, rp5⟩ := leaf0 H hAr hS k1 rfl rfl hl5 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (by decide)
  have sub : ∀ b ∈ without own ((hdrOf pb.proof).block 1), b ∈ without own ((hdrOf pb.proof).block 1) ++ v.block 1 := fun b hb ↦ List.mem_append_left _ hb
  have sub0 : ∀ b ∈ without own ((hdrOf pb.proof).block 1), b ∈ own := fun b hb ↦ (mem_without.mp hb).1
  have hbl5 : ∀ b ∈ (withProof pb v).blocks, b ∈ without own ((hdrOf pb.proof).block 1) ++ v.block 1 := fun b hb ↦ by
    rw [k5] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_right _ hb
    · refine List.mem_append_left _ (mem_without.mpr ⟨hbl b (List.mem_of_mem_drop hb), fun hx ↦ ?_⟩)
      obtain ⟨rest, e1, -⟩ := blocks_split hps
      have hnb : pb.blocks.Nodup := List.Nodup.of_map _ hnd
      rw [e1, List.drop_left] at hb
      rw [e1] at hnb
      exact (List.nodup_append.mp hnb).2.2 b hx b hb rfl
  refine Eventually.done _ (cont st5 σ'' v hM5.kept ?_ ?_ hl5.2.2 (rg5 .rdi rfl) ?_ ?_ (hM5.word w4 rfl (by decide)) ?_ ?_ ?_ k5
    (Eqs.proverState (stk (ro_leaf H hAr hA4 k1 (by decide) hS hl5 rfl (by omega) (f' := recFrame) (o := 8) (lim := []) (by decide +kernel) (by decide)).2.2) hM5.same hbl5 k6) hr5)
  · refine ((hM1.frame.trans hM2.frame).trans ((hM3.frame.trans k2).trans hM5.frame)).mono ?_
    decide
  · exact (hM1.same.sub sub0).trans ((hM2.same.sub sub0).trans ((hM3.same.sub sub0).trans (k3.trans (hM5.same.sub sub))))
  · exact (rg5 .r14 rfl).trans ((k4 _ rfl).trans (rg3 .r14 rfl))
  · exact (rg5 .r13 rfl).trans ((k4 _ rfl).trans (rg3 .r13 rfl))
  · exact (rg5 .r15 rfl).trans ((k4 _ rfl).trans (rp3 .r15 rfl))
  · exact (rg5 .r12 rfl).trans ((k4 _ rfl).trans ((rg3 .r12 rfl).trans ((hsv2 _ rfl).trans (rg .r12 rfl))))
  · exact (rg5 .rbx rfl).trans ((k4 _ rfl).trans ((rg3 .rbx rfl).trans ((hsv2 _ rfl).trans (rg .rbx rfl))))

end

end

end ProverAsm.Whir.Rec.Commit
