module

public import ProverAsm.Layout.X64.Build.D3.Cold
public import ProverAsm.Layout.X64.Build.D3.Join
public import ProverAsm.Layout.X64.Build.D2.Warm

/-!
# `run`'s dispatch after the pool's setup (x86-64)

The setup is between S3's end (1856, the state `s`) and the dispatch (1895, the state `e`). S4 wants S3's facts at 1856
from the
start that has the pool. `backAt`: the memory of `e` with the bytes that D3's head wrote as they were at `s`. S3's cut
holds there
(`cut_back`), and `e` is what the head makes of it (`head_back`). `d3_warm`: from 1895 with the new pool to S4's start
(2009).
`warm_2009`: the same from D2's site (1069).
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.S3
open ProverAsm.Runtime.X64.DispSite (keptRegs)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The bytes that D3's head writes. -/
def HeadW (F it q : BitVec 64) : Prop := q = it ∨ ∃ w ∈ headR, InRange (F + BitVec.ofNat 64 w.1) w.2 q

/-- **`x` is `e`'s memory with the head's bytes as at `s`.** -/
structure BackAt [Kraken.Labels] (F it : BitVec 64) (s e x : DataMem) : Prop where
  head : ∀ q, HeadW F it q → x.get? q = s.get? q
  off : ∀ q, ¬ HeadW F it q → x.get? q = e.get? q

end

public section

theorem exists_back [Kraken.Labels] (F it : BitVec 64) (s e : DataMem) : ∃ x, BackAt F it s e x := by
  classical
  obtain ⟨x, h⟩ := ProverAsm.Runtime.exists_mem fun q ↦ if HeadW F it q then s.get? q else e.get? q
  exact ⟨x, fun q hq ↦ (h q).trans (ite_eq_left hq), fun q hq ↦ (h q).trans (ite_eq_right hq)⟩

section
variable [Host] {cold : Option Nat} {rt rt₀ rt₁ : Runtime} {S Sd S2 L perf eff : Nat} {σ0 σ1 σ σ' : RtState} {T T0
    : Nat}
  {pool wp cell pool0 wp0 cell0 tb : BitVec 64} {sc sc0 : Scratches} {a : BuildArgs} {k kt kR kL kLin : Nat} {m0 m1
      : MachineData}
  {g : Nat → BitVec 64} {s d e : MachineState} {x : DataMem} {q : BitVec 64}

/-- **The padding block** is one that the build got: it was not live at the start. -/
theorem pad_new (h : BuildPreAt cold rt₁ S σ0 T0 pool0 wp0 cell0 tb sc0 proveBuildLoc a m0) {it : BitVec 64} {y
    : MachineData}
    (P : PastLAt cold rt S σ0 T0 pool0 wp0 cell0 sc0 a it m0 sc0.lines [] (fun _ ↦ False) σ y) {ba : BufAddrs}
    {b : ProverAsm.Model.Witness.Columns.Bufs} (hp : PadAt σ0 T0 sc0 m0 g σ ba b y) :
    0 < 8 * (g 206).toNat ∧ (g 207, 8 * (g 206).toNat) ∉ σ0.live := by
  have h1 : blockLanesWords 12 = 25600 := rfl
  have h0 : 0 < 8 * (g 206).toNat := by have := hp.cap.1; omega
  refine ⟨h0, fun hl ↦ ?_⟩
  have hin : InRange (g 207) (8 * (g 206).toNat) (g 207) := by simp [InRange]; omega
  have hla := h.rtPre.2.2.1
  rcases hp.loose _ hin with (hx | hx | ⟨i, hi, hx⟩) | ⟨_, hb, _⟩
  · have := hla.1 _ hl 0 h0
    rw [BitVec.add_zero] at this
    exact this hx
  · exact unm_none hx (BarFix.mapped (hla.2.2 _ hl).1 hin)
  · exact (live_not_both P.rt.1.2.1 hp.live ((P.tls i hi).2.1 (line_pos hx)) (hp.line i hi) hin hx).elim
  · exact absurd hb List.not_mem_nil

section
variable (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d.data e.data) (hT : threadsOf cold T0 = T)
    (hS8 : 8 ≤ S)
  (h : BuildPreAt cold rt₁ S σ0 T0 pool0 wp0 cell0 tb sc0 proveBuildLoc a m0)
  (hF : From3 cold rt S σ0 T0 pool0 wp0 cell0 sc0 a k tb m0 L σ g s)
  (H : HeadEnd k (rspOf m0) (tb + addrOf inTaskDtpoffLabel) perf eff s.data d)
  (hx : BackAt (rspOf m0) (tb + addrOf inTaskDtpoffLabel) s.data.dmem e.data.dmem x)

include h in
/-- The head writes in the frame and at `IN_TASK`. -/
theorem headW_firm (hq : HeadW (rspOf m0) (tb + addrOf inTaskDtpoffLabel) q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  rcases hq with rfl | ⟨w, hw, hq⟩
  · exact .inr (by simp [InRange])
  · refine .inl (h.frame.inFrag_iff.2 ?_)
    have := (frame_iff h).1 (BarFix.sub hq (headR_frame w hw) (by decide))
    omega

omit [Host] in
theorem firm_kept [Kraken.Labels] {it : BitVec 64} (hq : Fragment.InFrag m0 2888 q ∨ InRange it 1 q) :
    InRegions (keptRegions it m0) q := by
  rcases hq with hq | hq
  · exact ⟨(rspOf m0 - BitVec.ofNat 64 8, 2896), by simp [keptRegions, buildRegions], hq⟩
  · exact ⟨(it, 1), by simp [keptRegions, buildRegions], hq⟩

include N H hx in
/-- **A byte of the cuts' regions** is as at `s`. -/
theorem back_kept (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) (hp : ¬ InRange
    (addrOf poolLabel) 12 q)
    (h8 : ¬ InRange (rspOf m0 - 8#64) 8 q) : x.get? q = s.data.dmem.get? q := by
  by_cases hw : HeadW (rspOf m0) (tb + addrOf inTaskDtpoffLabel) q
  · exact hx.head q hw
  · rw [hx.off q hw, N.keep q hq hp h8]
    exact H.off q (fun he ↦ hw (.inl he)) fun w hm hin ↦ hw (.inr ⟨w, hm, hin⟩)

include N h hS8 hF hx in
/-- It is data memory. -/
theorem back_mapped (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) : (x.get? q).isSome := by
  by_cases hw : HeadW (rspOf m0) (tb + addrOf inTaskDtpoffLabel) q
  · rw [hx.head q hw]
    exact hF.2.2.2.past.kept q (fun hl ↦ keep_loose h hS8 hq (loose_mono (rs := [])
        (fun _ hb ↦ absurd hb List.not_mem_nil) hl))
      (keep_off h hS8 hq).2.1
  · rw [hx.off q hw]
    exact N.mapped q hq

include N h hS8 H hx in
/-- **A block that the build got** is as at `s`. -/
theorem back_block {y : BitVec 64 × Nat} (h1 : y ∈ σ.live) (h2 : y ∉ σ0.live) (hl : ∀ q,
    InRange y.1 y.2 q → LooseF σ0 T0 sc0 [] m0 q)
    (hq : InRange y.1 y.2 q) : x.get? q = s.data.dmem.get? q ∧ (x.get? q).isSome := by
  have ho := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (hl q hq)
  have hw : ¬ HeadW (rspOf m0) (tb + addrOf inTaskDtpoffLabel) q := fun hw ↦ (headW_firm h hw).elim ho.1 ho.2.1
  obtain ⟨l1, -, l3⟩ := N.fresh y h1 h2
  refine ⟨?_, by rw [hx.off q hw]; exact BarFix.mapped (N.past.rt.1.2.1.2.2 y l1).1 hq⟩
  rw [hx.off q hw, (l3 q hq).2]
  exact H.off q (fun he ↦ hw (.inl he)) fun w hm hin ↦ hw (.inr ⟨w, hm, hin⟩)

include N h hS8 hF hx in
/-- **The runtime and the pool** at this memory. -/
theorem back_past : PastL rt S σ1 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m1 sc.lines [] (fun _ ↦ False) σ'
    { s.data with dmem := x } := by
  have P := N.past.toL N.pre
  have er : rspOf m1 = rspOf m0 := by unfold rspOf; rw [N.startRegs]
  refine P.write N.pre (fun _ hq ↦ hq) P.tab (fun q hm ↦ ?_) (W := HeadW (rspOf m0) (tb + addrOf inTaskDtpoffLabel))
    (fun q hq ↦ hx.off q hq) fun q hq ↦ ?_
  · by_cases hw : HeadW (rspOf m0) (tb + addrOf inTaskDtpoffLabel) q
    · exact back_mapped N hS8 h hF hx (firm_kept (headW_firm h hw))
    · show (x.get? q).isSome
      rw [hx.off q hw]
      exact hm
  · have hf : Fragment.InFrag m1 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q :=
      (headW_firm h hq).imp_left fun hf ↦ by
        rw [N.pre.frame.inFrag_iff, er]
        exact h.frame.inFrag_iff.1 hf
    rcases hf with hf | hf
    · obtain ⟨p1, p2, p3⟩ := P.inFrag N.pre hS8 hf
      exact ⟨p1, p2, p3, .inl hf⟩
    · obtain ⟨p1, p2, p3⟩ := P.inTask N.pre hS8 hf
      exact ⟨p1, p2, p3, .inr (.inl hf)⟩

include N hT h hS8 hF H hx in
/-- **S3's facts at 1856** at this memory, from the start with the pool. -/
theorem pd_back : S3.PD none rt S σ1 T pool wp cell sc a k tb m1 g { s.data with dmem := x } := by
  subst hT
  obtain ⟨-, hR, ⟨hB, b, wins, w1, w2, w3, w4, _, ba, P, hb, rfl, hp0⟩, -⟩ := id hF
  have hP := back_past N hS8 h hF hx
  have pos : ∀ {y : BitVec 64 × Nat} {q : BitVec 64}, InRange y.1 y.2 q → 0 < y.2 := fun hq ↦
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _)
  have blk : ∀ y ∈ blocksE g ba b, ∀ q, InRange y.1 y.2 q → x.get? q = s.data.dmem.get? q ∧ (x.get? q).isSome :=
    fun y hy q hq ↦ by
      have f := hb.fresh y hy (pos hq)
      exact back_block N hS8 h H hx f.1 f.2.1 (fun q hq ↦ looseF_own (hb.byte hy hq).2.1) hq
  have hbx := hb.keep (g' := g) (d' := { s.data with dmem := x }) (fun _ _ ↦ rfl)
    (fun y hy h0 ↦ ⟨(hb.fresh y hy h0).1, fun i hi ↦ (blk y hy _ (inR _ hi)).2⟩) (fun y hy _ q hq ↦ (blk y hy q hq).1)
    (hb.wins.keep fun i hi ↦ (blk (g 173, 16 * nCols) (by simp [blocksE]) _ (inR _ (by unfold nCols; omega))).1)
  have hb1 := N.bufMem hbx (fun y hy h0 ↦ (hb.fresh y hy h0).1) (fun y hy h0 i hi ↦ (blk y hy _ (inR _ hi)).2)
    (fun _ _ _ _ ↦ rfl) hbx.bufs
  have hB1 := N.baseK (x := { s.data with dmem := x }) hB rfl fun q hq ↦ (blk (gbOf g) (by simp [blocksE]) q hq).1
  rcases hp0 with ⟨hn, h206⟩ | ⟨hpast, h9, hp⟩
  · exact ⟨L, hR, .inl ⟨h206, hn, hB1, b, _, w1, w2, w3, w4, σ', ba, hP, hb1, trivial⟩⟩
  refine ⟨L, hR, .inr ⟨h9, hpast, hB1, b, _, w1, w2, w3, w4, σ', ba, hP, hb1, ?_⟩⟩
  obtain ⟨p0, pn⟩ := pad_new h P hp
  obtain ⟨l1, l2, l3⟩ := N.fresh _ hp.live pn
  refine ⟨l1, hp.cap, hp.len, fun i hi he ↦ l2 ?_, fun q hq ↦ looseF_own (.inl (l3 q hq).1), hp.apart, fun i hi ↦
    (hp.words i hi).of_agree fun j hj ↦ (back_block N hS8 h H hx hp.live pn hp.loose ?_).1⟩
  · rw [he]
    refine (lines0 N.pre i hi).2.1 (line_pos (q := g 207) ?_)
    rw [← he]
    simp [InRange]
    omega
  · rw [add_ofNat_add]
    refine inR _ ?_
    have := hp.cap.1
    omega

include N hT h hS8 hF H hx in
/-- **S3's cut at 1856** at this memory, from the start with the pool. -/
theorem cut_back : AtT k m1 c1856 (S3.PD none rt S σ1 T pool wp cell sc a k tb m1) g ⟨{ s.data with dmem := x },
    s.pc⟩ := by
  have hA := hF.1
  have hB := hF.2.2.1.1
  obtain ⟨-, b, wins, -, -, -, -, _, ba, -, hb, rfl, -⟩ := hF.2.2.1
  refine N.cut hA rfl rfl rfl (by decide) (by decide +kernel) hB hA.pc (fun p hp ↦ ?_)
    (fun q hq hp h8 ↦ back_kept N H hx hq hp h8) (fun q hq ↦ back_mapped N hS8 h hF hx hq) (fun y hy q hq ↦ ?_)
    (pd_back N hT hS8 h hF H hx)
  · simp only [c1856, cut3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · have h0 : 0 < y.2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _)
    have hm : y ∈ blocksE g ba b := by
      simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [blocksE]
    have f := hb.fresh y hm h0
    exact back_block N hS8 h H hx f.1 f.2.1 (fun q hq ↦ looseF_own (hb.byte hm hq).2.1) hq

include N h hS8 hF H hx in
/-- **The state after the setup is what the head makes of this memory.** -/
theorem head_back (h2 : 2 ≤ perf + eff) : HeadEnd k (rspOf m0)
    (tb + addrOf inTaskDtpoffLabel) perf eff { s.data with dmem := x }
    ⟨e.data, Host.addrOf (k + 1892)⟩ := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hlo : 8 ≤ (rspOf m0).toNat := h.frame.1
  have e8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) hlo
  -- the frame's bytes: in a region of the cuts that is not `POOL`'s
  have fr : ∀ {c i : Nat}, c + i < 2888 → (Fragment.InFrag m0 2888 (rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
      ¬ InRange (addrOf poolLabel) 12 (rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
      ¬ InRange (rspOf m0 - 8#64) 8 (rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i)) := fun {c i} hc ↦ by
    have hq : InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64
        i) := by rw [add_ofNat_add]; exact inR _ hc
    generalize rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = q at hq ⊢
    have hq := (frame_iff h).1 hq
    have hf : Fragment.InFrag m0 2888 q := h.frame.inFrag_iff.2 (by omega)
    refine ⟨hf, N.sep (rspOf m0 - BitVec.ofNat 64 8, 2896) (by simp [keptRegions, buildRegions])
        (show 2896 ≠ 12 by decide) q hf, fun hy ↦ ?_⟩
    rw [Sym.inRange_iff (by omega), e8] at hy
    omega
  have ed : ∀ {c w v : Nat}, c + w ≤ 2888 → WordAt d.data.dmem (rspOf m0 + BitVec.ofNat 64 c) w v →
      WordAt e.data.dmem (rspOf m0 + BitVec.ofNat 64 c) w v := fun {c w v} hc hw ↦ hw.of_agree fun i hi ↦ by
    obtain ⟨f1, f2, f3⟩ := fr (c := c) (i := i) (by omega)
    exact N.keep _ (firm_kept (.inl f1)) f2 f3
  have xs : ∀ {c : Nat}, c + 8 ≤ 2888 → wordOf x (rspOf m0 + BitVec.ofNat 64 c) 8 = wordOf s.data.dmem
      (rspOf m0 + BitVec.ofNat 64 c) 8 :=
    fun {c} hc ↦ wordOf_congr fun i hi ↦ by
      obtain ⟨f1, f2, f3⟩ := fr (c := c) (i := i) (by omega)
      exact back_kept N H hx (firm_kept (.inl f1)) f2 f3
  have hit : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by simp [InRange]
  exact {
    pc := .inr ⟨rfl, h2⟩
    rsp := N.rsp
    rbx := (N.regs .rbx (by simp [keptRegs])).trans H.rbx
    r12 := (N.regs .r12 (by simp [keptRegs])).trans H.r12
    r13 := (N.regs .r13 (by simp [keptRegs])).trans H.r13
    r14 := ((N.regs .r14 (by simp [keptRegs])).trans H.r14).trans (congrArg (BitVec.ofNat 64) (xs (by decide)).symm)
    r15 := ((N.regs .r15 (by simp [keptRegs])).trans H.r15).trans (congrArg (BitVec.ofNat 64) (xs (by decide)).symm)
    df := N.df.trans hF.2.2.2.df.symm
    kept := fun q hm ↦ by
      by_cases hw : HeadW (rspOf m0) (tb + addrOf inTaskDtpoffLabel) q
      · exact N.mapped q (firm_kept (headW_firm h hw))
      · rw [← hx.off q hw]
        exact hm
    task := H.task.of_agree fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]
      refine N.keep _ (firm_kept (.inr hit)) (N.sep (tb + addrOf inTaskDtpoffLabel,
          1) (by simp [keptRegions, buildRegions]) (show 1 ≠ 12 by decide) _ hit)
        fun hy ↦ it_notFrag h hS8 (h.frame.inFrag_iff.2 ?_)
      rw [Sym.inRange_iff (by omega), e8] at hy
      omega
    off := fun q h1 h2 ↦ (hx.off q fun hw ↦ hw.elim h1 fun ⟨w, hm, hin⟩ ↦ h2 w hm hin).symm
    data := ed (c := 928) (by decide) H.data
    pd := ed (c := 1392) (by decide) H.pd
    cp := ed (c := 1384) (by decide) H.cp
    sl := ed (c := 1376) (by decide) H.sl
    dp := ed (c := 1368) (by decide) H.dp
    nInputs := ed (c := 1360) (by decide) H.nInputs
    inp := by
      have := ed (c := 1352) (by decide) H.inp
      rwa [← xs (c := 912) (by decide)] at this
    w := ed (c := 1344) (by decide) H.w
    cap := ed (c := 2192) (by decide) H.cap
    written := ed (c := 816) (by decide) H.written
    slots := ed (c := 336) (by decide) H.slots
    n := ed (c := 328) (by decide) H.n
    col := by
      have := ed (c := 320) (by decide) H.col
      rwa [← xs (c := 1680) (by decide)] at this }

end

/-- **D3 with the pool that its own dispatch set up**: from the instruction after the test (1895) to S4's start (2009),
or to the stop of a claim after one of its `calloc`s failed. -/
theorem d3_warm (hp : NativeRustcX64.Sym.PlacedBut 2010 code k) (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d.data e.data) (hT : threadsOf cold T0 = T)
    (h : BuildPreAt cold rt₁ S σ0 T0 pool0 wp0 cell0 tb sc0 proveBuildLoc a m0)
    (hL : a.LanesHeld) (hF : From3 cold rt S σ0 T0 pool0 wp0 cell0 sc0 a k tb m0 L σ g s)
        (hTT : perf + eff = threadsOf cold T0)
    (H : HeadEnd k (rspOf m0) (tb + addrOf inTaskDtpoffLabel) perf eff s.data d) (hpc : e.pc = Host.addrOf (k + 1895))
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (ProverAsm.Witness.X64.Tramp.Run.runCalls kR) st ∨ ∃ s1,
        JoinedAt none rt S σ1 T pool wp cell sc a k tb m1 g s1 st) e := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨x, hx⟩ := exists_back (rspOf m0) (tb + addrOf inTaskDtpoffLabel) s.data.dmem e.data.dmem
  have hA := cut_back N hT hS8 h hF H hx
  have hH := head_back N hS8 h hF H hx (by have := N.two; omega)
  obtain ⟨L1, σ2, hR, hV, h3⟩ := at3_of N.pre hL hS8 hA
  have er : rspOf m0 = rspOf m1 := by unfold rspOf; rw [N.startRegs]
  rw [er] at hH
  have hy := disp_2009 (i := 1895) site3c_ok site3c_on hp hpR hpL hpLin N.pre N.two hbud hS2 hSd hlin hd N.pre.hole h3 hH
  rw [show (⟨e.data, Host.addrOf (k + 1895)⟩ : MachineState) = e from by rw [← hpc]] at hy
  exact hy.mono fun st hy ↦ hy.imp_right fun ⟨σ3, l1, he⟩ ↦
    ⟨_, L1, σ2, σ3, l1, hA, hR, hV, h3, he⟩

/-- **The build with the pool that D2's dispatch set up**: from the instruction after D2's test (1069) to S4's start
(2009), or to a stop
in `Stp`. -/
theorem warm_2009 {Stp : MachineState → Prop} [StopOk Stp a] {Sr S1 : Nat} (hp : Placed code k)
    (hpT : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kt)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d.data e.data) (hT : threadsOf cold T0 = T)
        (hL : a.LanesHeld)
    (hA : AtT k m0 D2.c1066 (D2.TailOn cold rt S σ0 T0 pool0 wp0 cell0 sc0 a k tb
        (tb + addrOf inTaskDtpoffLabel) m0 σ 0) g d)
    (h0 : 0 < (g 183).toNat) (hpc : e.pc = Host.addrOf (k + 1069)) (hSr : Sr + 8 ≤ S) (hbl : BlockLanesS Stp rt Sr)
    (hd1 : DrainSpecMachine rt S1 cell sc.off) (hb1 : rt.budget + 48 ≤ S1) (hS1 : S1 + drainFrame + 8 ≤ S)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ g s, JoinedAt none rt S σ1 T pool wp cell sc a k tb m1 g s st)
        e := by
  refine Eventually.bind (D2.d2_warm hp hpT N hT hA h0 hpc hd1 hb1 hS1) fun s1 ⟨_, h1⟩ ↦ ?_
  refine Eventually.bind (s3_run (Stp := Stp) hp N.pre hSr hbl h1) fun s2 h2 ↦ ?_
  rcases h2 with ⟨g2, h2⟩ | h2
  · exact (site_2009 (Stp := Stp) hp hpR hpL hpLin N.pre hL hd hbud hS2 hSd hlin Lo h2).mono fun _ hy ↦
      hy.imp_right fun hy ↦ ⟨g2, s2, hy⟩
  · exact .done _ (.inl h2)

end

end

#guard_axioms cut_back
#guard_axioms head_back
#guard_axioms d3_warm
#guard_axioms warm_2009

end ProverAsm.Layout.X64.Build.D3
