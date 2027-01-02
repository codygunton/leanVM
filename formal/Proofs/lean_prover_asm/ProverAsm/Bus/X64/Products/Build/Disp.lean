module

public import ProverAsm.Bus.X64.Products.Build.Start
public import ProverAsm.Bus.X64.Products.Build.Job
public import ProverAsm.Bus.X64.Products.Build.HoldSite
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.Jobs
import ProverAsm.Bus.X64.Products.Kit.SiteEntry
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Confined
import ProverAsm.Bus.X64.Products.Chunks.Facts
import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Run
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Runtime.X64.NoStop
import ProverAsm.Runtime.Hole
import ProverAsm.Runtime.OpenSat
import ProverAsm.Heavy

/-!
# A tree's levels: the dispatch of `next_level`

`level_disp`: from 706, where `IN_TASK` is set, over the job to 856, where the byte is clear again: by the pool with two threads or more (`levelSite`), by the trampoline itself with one. Then the level's block has the products of the full rows.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Runtime.X64.DispSite
open ProverAsm.Bus.X64.Products.Two (jobRo jobRo_at)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What a dispatch of `next_level` has**: the pool's `drain` and the job's contract, in a run of its own and in the pool's. -/
structure Dx [Host] (rt : Runtime) (S Sd : Nat) (cell : BitVec 64) (off : Nat) : Prop where
  drain : DrainSpecMachine rt Sd cell off
  run : NextLevelRunIn rt Sd cell
  job : NextLevelJobSpec rt Sd off cell
  budget : rt.budget ≤ Sd + drainFrame
  room : Sd + drainFrame + 3192 ≤ S

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {q cp : BitVec 64} {bq bc : BitVec 64 × Nat} {cur : List E} {P14 : BitVec 64}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "it" => tb + addrOf inTaskDtpoffLabel

set_option maxHeartbeats 800000 in
/-- **`IN_TASK` is cleared** (723 or 853 to 856). -/
theorem level_ran (X : Cx') {i : Nat} (hi : i ∈ [723, 853]) {u : MachineData} (hpc : st.pc = Host.addrOf (k + i)) (tw : Twin it st.data u) (h1 : (st.data.dmem.get? it).isSome) (P : Hold' wrC hold d0 lines (depth m0) own σ' u)
    (k72 : FW m0 u 72 (it).toNat) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 856) → Hold' wrC hold d0 lines (depth m0) own σ' st'.data → FrSame m0 [] u.dmem st'.data.dmem → (∀ x, ¬ scratchRet m0 S x → st'.data.dmem.get? x = u.dmem.get? x) →
      (∀ r ∈ [Reg64.r12, .r13, .r14], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have H := X.home
  have hrs : (ran i).regions (ghosts m0 [it]) = frameReg m0 :: (it, 1) :: [] := rfl
  have hz : setsByte ProverX64V3Clmul.Bus.GkrProveProductsWith.code ProverX64V3Clmul.Bus.GkrProveProductsWith.jumpTargets [856] (ran i) 0 = true :=
    (by decide +kernel : ∀ i ∈ [723, 853], setsByte ProverX64V3Clmul.Bus.GkrProveProductsWith.code ProverX64V3Clmul.Bus.GkrProveProductsWith.jumpTargets [856] (ran i) 0 = true) i hi
  have kw : Runtime.WordAt st.data.dmem (gf m0 72) 8 (it).toNat := k72.of_agree fun j hj ↦ by
    have hm : Mine S (Kit.written g m0) own m0 (gf m0 72 + BitVec.ofNat 64 j) := by
      have e : gf m0 72 + BitVec.ofNat 64 j = gf m0 (72 + j) := (gf_add m0 72 j).symm
      rw [e]
      have e1 := H.gf_nat (o := 72 + j) (by omega)
      have e2 := H.depth
      have e3 := H.rsp
      have e4 := H.room
      refine .inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩
      have := (H.pushes (by omega)).mp hx
      omega
    exact (tw.same _ (P.kept.mine H (by have := H.room; omega) hm).2.2.2.2).symm
  refine task_walk H P.kept tw h1 X.placed (ran_ok i hi) hz (by decide) ⟨rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc (fun x hx ↦ ?_) (fun w hw ↦ ?_) (fun _ h ↦ by cases h) hs ⟨fun st1 p1 _ s1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hx]
    exact ((tw.regs _).symm.trans (P.kept.rsp.trans H.gf0.symm)).trans (frame_ptr H hrs 0).symm
  · rw [List.mem_singleton.mp hw]
    exact frame_in H hrs (.of (at_ptr (i := 0) hrs rfl kw) rfl)
  obtain ⟨⟨abp, a12, a13, a14, -⟩, -, i1, z1⟩ := hlv rfl
  have tw1 : Twin it st1.data st1.data := ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, i1⟩
  obtain ⟨k1, f1, q1⟩ := z1 _ tw1
  refine cont st1 (p1 _ rfl) (P.twin H k1 (Eq.trans abp (tw.regs .rbp).symm) f1 (by unfold within; rfl) q1) f1 q1 (fun r hr ↦ ?_) s1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [a12, a13, a14]

set_option maxHeartbeats 2000000 in
/-- **The dispatch of `next_level`**, from the store that sets `IN_TASK`. -/
theorem level_disp (X : Cx') (D : Dx rt S Sd cell sc.off) (P : Hold' wrC hold d0 lines (depth m0) own σ' st.data) (hpc : st.pc = Host.addrOf (k + 706)) (rax : reg st.data .rax = it)
    (hq : bq ∈ own) (hh : bq ∉ hold) (hc : bc ∈ own) (hne : bc ≠ bq) (iq : ∀ x, InRange q (24 * (cur.length / 4)) x → InRange bq.1 bq.2 x) (ic : ∀ x, levelIn cp cur.length x → InRange bc.1 bc.2 x)
    (hqn : q.toNat + 24 * (cur.length / 4) < 2 ^ 64) (hq8 : q.toNat % 8 = 0) (V : LevelEnv m0 q cp cur.length st.data) (hP : EsAt st.data.dmem cp cur) (hbig : 8191 < cur.length) (hsm : 24 * cur.length < 2 ^ 63)
    (w48 : FW m0 st.data 48 (cur.length / 4)) (w72 : FW m0 st.data 72 (it).toNat) (r14 : reg st.data .r14 = P14) (w464 : FW m0 st.data 464 P14.toNat) (hs : Reaches s0 st)
    (cont : ∀ st' σ1 lines1, st'.pc = Host.addrOf (k + 856) → Hold' wrC hold d0 lines1 (depth m0) own σ1 st'.data → FrSame m0 (siteRanges levelSite) st.data.dmem st'.data.dmem →
      (∀ b ∈ own, b ≠ bq → ∀ x, InRange b.1 b.2 x → st'.data.dmem.get? x = st.data.dmem.get? x) → (∀ r ∈ [Reg64.r12, .r13, .r14], reg st'.data r = reg st.data r) → EsAt st'.data.dmem q (rowsOf cur) → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have H := X.home
  have hC := X.call
  obtain ⟨hd, hrun, hjob, hbud, hSd⟩ := D
  have hdp := H.depth
  have k0 := P.kept
  have hroom := H.room
  have hT : TablesAt m0 S productsRodata := hC.pre.2.2.2.2.2.2.2.2.2.1.1
  have hVt : VtablesAt m0.dmem gkrVtables := fun v hv ↦ hC.pre.2.2.2.2.2.2.2.2.2.2.1 v (List.mem_append_left _ hv)
  generalize hN : cur.length = N at *
  let y := levelView m0 q cp N
  have htk : y.tasks = (N / 4 + 511) / 512 := rfl
  have hN62 : y.tasks < 2 ^ 62 := by omega
  have h0t : 0 < y.tasks := by omega
  have sT := task_seen H k0
  have tw0 : Twin it st.data st.data := ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, by
    have h := k0.inTask.byte (i := 0) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h⟩
  have it1 : (st.data.dmem.get? it).isSome := by rw [tw0.zero]; rfl
  obtain ⟨p, e, hTe, h1, sTopo, w0, w1, w2⟩ := topo_at H k0
  obtain ⟨R, O, G⟩ := jobRo_at hC
  have mv : (levelSite.vt, trampoline 5) ∈ gkrVtables := by decide +kernel
  have VT := siteHome_of hC mv
  let vs : List (BitVec 64) := [it, addrOf topologyLabel, 0, 0, BitVec.ofNat 64 (N / 4), 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 p, BitVec.ofNat 64 e]
  have hrs : enter.regions (ghosts m0 vs) = frameReg m0 :: (it, 1) :: [(addrOf topologyLabel, 20)] := rfl
  have hfew : T < 2 ^ 56 := hC.threads
  have vT : BinOp.add.apply .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 p) = BitVec.ofNat 64 T := by
    rw [Lin.add_apply, ← BitVec.ofNat_add, hTe, Nat.add_comm]
  have vK : tasksS.eval (enter.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 y.tasks := by
    show BinOp.shr.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (N / 4)) (BitVec.ofNat 64 511)) (BitVec.ofNat 64 9) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add, Two.shr_ofNat (by omega) (by decide)]
    rfl
  have vtwo : ∀ {b : Bool}, (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 p)) (BitVec.ofNat 64 2)) = b → b = decide (2 ≤ T) := fun h ↦ by
    rw [vT, cmp_ult (by omega) (by decide) rfl] at h
    rw [← h]
    by_cases h2 : T < 2
    · rw [decide_eq_true h2, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h2, decide_eq_true (by omega)]; rfl
  have hch : y.chain = [(y.w0, (gf m0 2944).toNat), (gf m0 2944, (gf m0 1728).toNat), (gf m0 1728, cp.toNat), (off (gf m0 1728) 8, cur.length)] := by rw [hN]; rfl
  have hnr : ∀ x, levelIn cp N x → ¬ RodataBytes x := fun x hx ⟨r, hr, hx'⟩ ↦ Two.ro_slots H k0 R (.inr (.inr ⟨bc, hc, ic x hx⟩)) ⟨r, List.mem_append_left _ hr, hx'⟩
  have h4 : 4 * y.len ≤ cur.length := by rw [hN]; show 4 * (N / 4) ≤ N; omega
  -- The job at the twin `m'` of a state `s'` after the store.
  have good : ∀ {f' : Nat} {m' : MachineData} {s' : MachineData}, 8 ≤ f' → f' ≤ S → KeptAt rt S σ T pool wp tb cell sc f' (taken g) (g.regions m0) m0 σ' lines own m' → FrSame m0 [] st.data.dmem m'.dmem →
      (∀ x, ¬ scratchRet m0 S x → m'.dmem.get? x = st.data.dmem.get? x) → TaskStep it m' s' → y.Good (fun d ↦ EsAt d cp cur) (levelIn cp N) s'.dmem := fun {f' m' s'} h8 hfS k1 f1 q1 hst ↦ by
    have w : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 m' o v := fun ho h ↦ f1.word rfl ho h
    have V1 : LevelEnv m0 q cp N m' := ⟨w (by decide) V.w992, w (by decide) V.w2344, w (by decide) V.w1808, w (by decide) V.w1816, w (by decide) V.w1824, w (by decide) V.w2336, w (by decide) V.w2944, w (by decide) V.w1728, w (by decide) V.w1736⟩
    exact level_good (Sd := Sd) H k1 (by omega) h8 hfS R hT hst hq hc hne iq ic hqn V1 hN (Ag.es hP fun i hi ↦ q1 _ (k0.own_stk H hc (ic _ (inRange_lt' (by rw [← hN]; exact hi)))))
  have dstIn : ∀ x, y.Dst x → InRange bq.1 bq.2 x := iq
  have nr : y.dst.toNat + 24 * y.len < 2 ^ 64 := hqn
  have hFit : y.Fits (levelVals cur y) := NextLevelTramp.fits h4
  have fin : ∀ {cs : List Claim} {d d' : DataMem}, Tiles T 0 y.tasks cs → (∀ x, y.Dst x → d'.get? x = (runClaims (y.eff (levelVals cur y)) cs d).get? x) → EsAt d' q (rowsOf cur) := fun hc h ↦
    chunks_all (m0 := m0) (cp := cp) (by rw [hN]; exact hqn) (by rw [hN]; exact fun t ht ↦ chunks_vals (y := y) hFit nr hc h ht)
  refine task_walk H k0 tw0 it1 X.placed enter_ok (v := 1) (by decide +kernel) (by decide) ⟨rfl, rfl, rfl⟩ hrs (fun r hr ↦ ?_) (List.pairwise_singleton _ _) hpc (fun x hx ↦ ?_) (fun w hw' ↦ ?_) (fun x hx ↦ ?_) hs
    ⟨fun st1 p1 c1 s1 hlv ↦ ?_, fun st1 p1 c1 s1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hr]
    exact ⟨sTopo, fun hx ↦ (H.task_shared VT.reads) (.inl (.inr (.inl hx)))⟩
  · simp only [enter, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (k0.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact rax.trans (ptr0 (i := 0) hrs rfl).symm
  · simp only [enter, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · exact frame_in H hrs (.ofNat w48)
    · exact at_word (i := 1) hrs rfl (by rw [BitVec.add_zero]; exact .ofNat w0) rfl
    · exact at_word (i := 1) hrs rfl (.ofNat w1) rfl
    · exact at_word (i := 1) hrs rfl (ByteWord.of w2 rfl) rfl
  · rw [List.mem_singleton.mp hx]
    exact base_at (i := 1) hrs rfl
  · -- One thread: the trampoline runs all tasks.
    have hT1 : T = 1 := by have := of_decide_eq_false (vtwo c1.1).symm; omega
    obtain ⟨r1, -, i1, z1⟩ := hlv rfl
    obtain ⟨adi, asi, adx, abp, a12, a13, a14, -⟩ := r1
    have iso : (st1.data.dmem.get? it).isSome := by rw [i1]; rfl
    have tw := zeroTwin_twin it st1.data
    obtain ⟨k1, f1, q1⟩ := z1 _ tw
    replace k1 : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) (taken g) (g.regions m0) m0 σ' lines own (zeroTwin it st1.data) := k1
    have P1 := P.twin H k1 ((tw.regs _).trans abp) f1 (by unfold within; rfl) q1
    have hst := (tw.step iso).1
    have G1 := good (f' := depth m0 + 8) (by omega) (by omega) k1 f1 q1 hst
    have hS : Sd + drainFrame + 8 + depth m0 ≤ S := by omega
    have spec := hjob y (addrOf levelSite.vt) (gf m0 2944) (gf m0 1728) cp cur (levelIn cp N) hch (gf_wrap H (by decide)) hnr rfl hq8 h4 (by rw [hN]; exact hsm) T sc.tbs
    have own1 : ∀ {x}, (y.J x ∨ levelIn cp N x) → Mine S (Kit.written g m0) own m0 x ∧ ¬ scratchRet (zeroTwin it st1.data) Sd x := fun {x} hx ↦ by
      obtain ⟨u1, u2, -⟩ := level_mine (Sd := Sd) H k1 hS hq hc iq ic hx
      refine ⟨u1, fun hy ↦ u2 ?_⟩
      have e0 : (rspOf (zeroTwin it st1.data)).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [k1.rsp]; exact H.sub (by omega)
      have e1 : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
      have e2 := H.rsp
      have e3 : (rspOf (zeroTwin it st1.data) - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - (depth m0 + 8) - Sd := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e0]
      unfold scratchRet at hy
      rw [inRange_iff (by rw [e3]; omega), e3] at hy
      omega
    have offM : ∀ {x}, Mine S (Kit.written g m0) own m0 x → OffRt σ' T sc.tbs sc.off lines x := fun {x} hx ↦ by
      obtain ⟨u1, u2, u3, -, -⟩ := k1.mine H (by omega) hx
      exact ⟨fun hy ↦ u2 (.inl hy), fun l hl i hi hy ↦ u3 l hl i hi (BarFix.one hy).symm, fun i hi hy ↦ hy.elim (fun hy ↦ u1 (.inr (.inr ⟨i, hi, hy⟩))) fun hy ↦ u2 (.inr (.inr ⟨i, hi, hy⟩))⟩
    have offR : ∀ {x}, InRegions jobRo x → ¬ scratchRet (zeroTwin it st1.data) Sd x ∧ OffRt σ' T sc.tbs sc.off lines x := fun {x} hx ↦ by
      obtain ⟨-, -, u3, u4, -, u6⟩ := R.now H k1 hx
      refine ⟨fun hy ↦ u6 (stk_ret H (k1.callee_ret H (by omega) (show Sd + (depth m0 + 8) ≤ S by omega) hy)), u3, fun l hl i hi hy ↦ ?_, fun i hi hy ↦ u4 (hy.elim (fun hy ↦ cell_region (sc := { sc with lines := lines }) hi hy) fun hy ↦ line_region (sc := { sc with lines := lines }) hi hy)⟩
      obtain ⟨r, hr, hx⟩ := hx
      exact G r hr l hl i hi (by rwa [BarFix.one hy])
    refine (eventually_reaches (P1.lone H VT hT1 (by omega) tw iso spec (p1 _ rfl).1 (adi.trans (frame_ptr H hrs 992)) (by rw [asi]; rfl) (by rw [adx, vK]; exact nat64 (by omega)) h0t G1 (fun x hx ↦ ?_) (Wr := y.Dst)
      (fun x hx ↦ ChunksView.get?_eff_out hFit nr _ _ fun ⟨t, _, _, ht⟩ ↦ hx (ChunksView.chunkAt_dst ht)) hq hh dstIn)).bind fun st2 ⟨⟨e1, e2, e3, e4, σ1, lines1, e5⟩, hr2⟩ ↦ ?_
    · rcases hx with hx | ⟨r, hr, hx⟩ | hx
      · have := own1 (.inl hx); exact ⟨this.2, offM this.1⟩
      · exact offR ⟨r, List.mem_append_left _ hr, hx⟩
      · have := own1 (.inr hx); exact ⟨this.2, offM this.1⟩
    have tw2 := zeroTwin_twin it st2.data
    obtain ⟨P2, f2, o2⟩ := e5 _ tw2
    have hti : Tiles T 0 y.tasks [⟨0, y.tasks, 0⟩] := ⟨rfl, h0t, Nat.le_refl _, by show 0 < T; omega, Nat.le_refl _⟩
    have hes := fin (d := st1.data.dmem) (d' := (zeroTwin it st2.data).dmem) hti fun x hx ↦ by
      obtain ⟨m1, m2⟩ := own1 (x := x) (.inl (.inl hx))
      exact (tw2.same x (k1.mine H (by omega) m1).2.2.2.2).trans (e4 x m1 fun hy ↦ m2 (by unfold scratch InRange at hy; unfold scratchRet InRange; omega))
    have f12 := f1.trans f2
    refine level_ran X (i := 723) (by decide) (e1.trans (p1 _ rfl).2) tw2 e3 P2 (f12.word rfl (by decide) w72) (s1.trans hr2) fun st3 p3 P3 f3 q3 r3 s3 ↦ ?_
    refine cont st3 σ1 lines1 p3 P3 ((f12.trans f3).mono (by decide)) (fun b hb hbn x hx ↦ ?_) (fun r hr ↦ ?_) (Ag.es hes fun i hi ↦ q3 _ (k0.own_stk H hq (iq _ (inRange_lt' (by rw [length_rowsOf, hN] at hi; exact hi))))) s3
    · exact (q3 x (k0.own_stk H hb hx)).trans ((o2 b hb hbn x hx).trans (q1 x (k0.own_stk H hb hx)))
    · refine (r3 r hr).trans ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [(e2 .r12 rfl).trans a12, (e2 .r13 rfl).trans a13, (e2 .r14 rfl).trans a14]
  · -- The pool.
    have hT2 : 2 ≤ T := of_decide_eq_true (vtwo c1.1).symm
    obtain ⟨r1, -, i1, z1⟩ := hlv rfl
    obtain ⟨a15, abp, a12, a13, a14, -⟩ := r1
    have iso : (st1.data.dmem.get? it).isSome := by rw [i1]; rfl
    have tw := zeroTwin_twin it st1.data
    obtain ⟨k1, f1, q1⟩ := z1 _ tw
    replace k1 : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines own (zeroTwin it st1.data) := k1
    have P1 := P.twin H k1 ((tw.regs _).trans abp) f1 (by unfold within; rfl) q1
    have hst := (tw.step iso).1
    have G1 := good (f' := depth m0) (by omega) (by omega) k1 f1 q1 hst
    have hS : Sd + drainFrame + 8 + depth m0 ≤ S := by omega
    have pt := k1.pt H (C := levelSite) VT hT2 hS rfl rfl hst
    have run := hrun y (addrOf levelSite.vt) (gf m0 2944) (gf m0 1728) cp cur (levelIn cp N) hch (gf_wrap H (by decide)) hnr rfl hq8 h4 (by rw [hN]; exact hsm)
    have hent : VtableSlotAt (topOf m0 (zeroTwin it st1.data)).dmem (addrOf levelSite.vt) vtableCall (Kraken.label! (trampoline 5)) :=
      ⟨VT.ro.word H k1 (r := (addrOf levelSite.vt, vtableCall + 8)) (o := vtableCall) (List.mem_singleton_self _) (Nat.le_refl _) (hVt _ mv).1, (hVt _ mv).2⟩
    have hdat : y.data = gf m0 0 + BitVec.ofNat 64 levelSite.env := by show gf m0 992 = gf m0 0 + BitVec.ofNat 64 992; rw [← gf_add, Nat.zero_add]
    have jt := chunks_job (C := levelSite) (y := y) (i := 5) (vals := levelVals cur y) (stop := fun _ ↦ False) (sc := { sc with lines := lines }) (σ0 := σ') (mE := topOf m0 (zeroTwin it st1.data)) (F := gf m0 0) (S := 3072 + (Sd + drainFrame + 8)) (l := lines)
      (σ := σ') hd run hFit G1 (show 0 < T by omega) h0t hN62 hdat hent (by show y.tasks = (reg st1.data .r15).toNat; rw [a15, vK]; exact (nat64 (by omega)).symm) (level_byte H k1 k1 hS R O G hst hq hc iq ic) fun x hx ↦ own_free H k1 VT hT2 hS hq (iq x hx)
    have hsp : rspOf st1.data = gf m0 0 := tw.rsp.symm.trans (k1.rsp.trans H.gf0.symm)
    refine (eventually_reaches (site_to (stop := fun _ ↦ False) levelSite_ok X.placed pt (p1 _ rfl) hsp (tw.df.symm.trans k1.df) hbud stopsOk_none jt)).bind fun st2 ⟨hx, hr2⟩ ↦ ?_
    obtain ⟨σ1, lines1, E⟩ := hx.resolve_left id
    obtain ⟨t1, t2, t3, -⟩ := task_off H k1 VT (by omega)
    have iso2 : (st2.data.dmem.get? it).isSome := E.kept _ (fun hx ↦ hx.elim t2 fun hx ↦ hx.elim (not_none_of_some iso) fun ⟨i, hi, hx⟩ ↦ t3 (line_region (sc := { sc with lines := lines }) hi hx)) iso
    have tw2 := zeroTwin_twin it st2.data
    obtain ⟨P2, f2, o2⟩ := P1.site H VT levelSite_ok hT2 hS rfl (by simp [levelSite]) hst (tw.regs _).symm E (tw2.step iso2).2 tw2.word tw2.rsp (tw2.df.trans E.df) (tw2.regs _) hq hh dstIn (by decide)
    have hes : EsAt st2.data.dmem q (rowsOf cur) := chunks_all (m0 := m0) (cp := cp) (by rw [hN]; exact hqn) (by rw [hN]; exact fun t ht ↦ chunks_ran (y := y) hFit nr E ht)
    have hes2 : EsAt (zeroTwin it st2.data).dmem q (rowsOf cur) := Ag.es hes fun i hi ↦ tw2.same _ (k1.mine H (by omega) (.inr (.inr ⟨_, hq, iq _ (inRange_lt' (by rw [length_rowsOf, hN] at hi; exact hi))⟩))).2.2.2.2
    have f12 := f1.trans f2
    refine level_ran X (i := 853) (by decide) E.pc tw2 iso2 P2 (f12.word rfl (by decide) w72) (s1.trans hr2) fun st3 p3 P3 f3 q3 r3 s3 ↦ ?_
    refine cont st3 σ1 lines1 p3 P3 ((f12.trans f3).mono (by decide)) (fun b hb hbn x hx ↦ ?_) (fun r hr ↦ ?_) (Ag.es hes2 fun i hi ↦ q3 _ (k0.own_stk H hq (iq _ (inRange_lt' (by rw [length_rowsOf, hN] at hi; exact hi))))) s3
    · exact (q3 x (k0.own_stk H hb hx)).trans ((o2 b hb hbn x hx).trans (q1 x (k0.own_stk H hb hx)))
    · refine (r3 r hr).trans ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (E.regs (.r12, .kept) (by simp [levelSite])).trans a12
      · exact (E.regs (.r13, .kept) (by simp [levelSite])).trans a13
      · refine (E.regs (.r14, .rel 464) (by simp [levelSite])).trans ?_
        have e0 : gf m0 0 + BitVec.ofNat 64 464 = gf m0 464 := by rw [← gf_add, Nat.zero_add]
        have hw : WordAt st1.data.dmem (gf m0 464) 8 P14.toNat := (f1.word rfl (by decide) w464).of_agree fun j hj ↦ by
          have e : gf m0 464 + BitVec.ofNat 64 j = gf m0 (464 + j) := (gf_add m0 464 j).symm
          have hm : Mine S (Kit.written g m0) own m0 (gf m0 (464 + j)) := by
            have e1 := H.gf_nat (o := 464 + j) (by omega)
            have e3 := H.rsp
            refine .inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩
            have := (H.pushes (by omega)).mp hx
            omega
          rw [e]
          exact (tw.same _ (k1.mine H (by omega) hm).2.2.2.2).symm
        show BitVec.ofNat 64 (wordOf st1.data.dmem (gf m0 0 + BitVec.ofNat 64 464) 8) = _
        rw [e0, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq, r14]

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.level_disp
