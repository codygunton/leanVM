module

public import ProverAsm.Bus.X64.Products.Round.Vert.Job
public import ProverAsm.Bus.X64.Products.Round.Vert.Par
public import ProverAsm.Bus.X64.Products.Round.Vert.SumCuts
import ProverAsm.Bus.X64.Products.Round.Vert.Kit
import ProverAsm.Bus.X64.Products.Round.VerticalOk
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.Jobs
import ProverAsm.Bus.X64.Products.Kit.SiteEntry
import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Build.Start
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Runtime.X64.NoStop
import ProverAsm.Runtime.Hole
import ProverAsm.Runtime.OpenSat
import ProverAsm.Heavy

/-!
# The vertical fold on more threads: the dispatch

`fold_disp`: from 8007, where `IN_TASK` is set, over the job to 8130: by the pool with two threads or more (`verticalSite`), by the trampoline itself with one. Then the slots hold the tasks' messages in parts, and the groups are written.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build ProverAsm.Runtime.X64.DispSite
open ProverAsm.Bus.X64.Products.Round.Disp
open ProverAsm.Bus.X64.Products.Two (jobRo jobRo_at leC_eval zeroS_eval)
open ProverAsm.Model.Gkr LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T N : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold rest : List (BitVec 64 × Nat)} {d0 : DataMem} {qs : BitVec 64} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {W : EqBufs} {eq : SplitEq} {c : E} {cs q : Nat → Buf} {p : BitVec 64} {cT : Nat}

local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "it" => tb + addrOf inTaskDtpoffLabel
local notation "yy" => foldView m0 qs T
local notation "inp" => TaskIn m0 (foldB L W cs p cT) (foldF 2128)

set_option maxHeartbeats 3000000 in
/-- **The dispatch of `vertical::fold`**, from the store that sets `IN_TASK`. -/
theorem fold_disp (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (hT : TablesAt m0 S productsRodata) (hVt : VtablesAt m0.dmem gkrVtables) (hd : DrainSpecMachine rt Sd cell sc.off) (hrun : VFoldRunIn VFold.groupEnc rt Sd cell)
    (hjob : VFoldJobSpec VFold.groupEnc rt Sd sc.off cell) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : Sd + drainFrame + 3192 ≤ S) (X : FoldCx ls eq q) (P : Hold' lines (depth m0) own σ' st.data) (ho : own = outBs q ++ (qs, 384 * T) :: rest) (hh : ∀ b ∈ hold, b ∈ rest)
    (hr : ∀ b ∈ foldB L W cs p cT, b ∈ rest) (hpc : st.pc = Host.addrOf (k + 8007)) (rax : reg st.data .rax = it) (r13 : reg st.data .r13 = qs) (r14 : reg st.data .r14 = BitVec.ofNat 64 N) (hN : (vfoldTasks (outN ls)).length = N) (h2 : 2 ≤ N) (hN62 : N < 2 ^ 62)
    (V : ViewAt m0 qs T st.data) (F : FoldIn m0 L ls W eq c cs p cT (fun u ↦ (q u).ptr) st.data) (hw : ∀ i < 7, FW m0 st.data (2128 + 8 * i) (gf m0 (envO.getD i 0)).toNat) (C : Cleared st.data.dmem qs T) (hs : Reaches s0 st)
    (cont : ∀ st1 u σ1 lines1, st1.pc = Host.addrOf (k + 8130) → Twin it st1.data u → (st1.data.dmem.get? it).isSome → Hold' lines1 (depth m0) own σ1 u → FrSame m0 (siteRanges verticalSite) st.data.dmem u.dmem →
      OwnSame rest st.data.dmem u.dmem → reg st1.data .r13 = qs → SlotsDone m0 ls c eq q qs T N u.dmem → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1) : Eventually (step1 Host.exe) Q st := by
  have hdp := H.depth
  have k0 := P.kept
  have hroom := H.room
  have mid : (qs, 384 * T) ∈ own := ho ▸ List.mem_append_right _ List.mem_cons_self
  have ino : ∀ b ∈ outBs q, b ∈ own := fun b hb ↦ ho ▸ List.mem_append_left _ hb
  have inr : ∀ b ∈ rest, b ∈ own := fun b hb ↦ ho ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  obtain ⟨-, hnd, nor⟩ := List.nodup_append.mp (ho ▸ own_nodup k0)
  have nqr : (qs, 384 * T) ∉ rest := (List.nodup_cons.mp hnd).1
  have nqo : (qs, 384 * T) ∉ outBs q := fun h ↦ nor _ h _ List.mem_cons_self rfl
  have nob : ∀ b ∈ outBs q, b ∉ rest := fun b hb hx ↦ nor b hb b (List.mem_cons_of_mem _ hx) rfl
  have hb : ∀ b ∈ (qs, 384 * T) :: outBs q, b ∈ own := fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ mid) (ino b)
  have hnh : ∀ b ∈ (qs, 384 * T) :: outBs q, b ∉ hold := fun b hb hx ↦ (List.mem_cons.mp hb).elim (fun e ↦ nqr (e ▸ hh b hx)) fun h ↦ nob b h (hh b hx)
  have nbr : ∀ b ∈ rest, b ∉ (qs, 384 * T) :: outBs q := fun b hb hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ nqr (e ▸ hb)) fun h ↦ nob b h hb
  have hhB : ∀ b ∈ foldB L W cs p cT, b ∈ own := fun b hb ↦ inr b (hr b hb)
  have sT := task_seen H k0
  have tw0 : Twin it st.data st.data := ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, by
    have h := k0.inTask.byte (i := 0) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h⟩
  have it1 : (st.data.dmem.get? it).isSome := by rw [tw0.zero]; rfl
  obtain ⟨p0, e0, hTe, h1, sTopo, w0, w1, w2⟩ := topo_at H k0
  obtain ⟨R, O, G⟩ := jobRo_at hC
  have mv : (verticalSite.vt, trampoline 0) ∈ gkrVtables := List.mem_cons_self
  have VT := siteHome_of hC mv
  -- The outputs.
  have hwq : qs.toNat + 384 * T < 2 ^ 64 := (own_live k0 mid).2.2.2.2.2
  obtain ⟨hnw, hal, hok, hsp, hOb⟩ := X.outs (c := c) k0 ho yy rfl
  rw [hN] at hok hsp
  have hWs : ∀ x, vfoldW (inps ls) (dstF q) x → ¬ (yy).Slots x := fun x hx hx' ↦ by
    obtain ⟨b, hb, hx⟩ := hOb x hx
    exact nqo (own_eq k0 mid (ino b hb) hx' hx ▸ hb)
  let vs : List (BitVec 64) := [it, addrOf topologyLabel, 0, 0, 0, 0, BitVec.ofNat 64 N] ++ List.replicate 5 0 ++ [BitVec.ofNat 64 p0, BitVec.ofNat 64 e0]
  have hrs : ParW.enter.regions (ghosts m0 vs) = frameReg m0 :: (it, 1) :: [(addrOf topologyLabel, 20)] := rfl
  have b2 : (ParW.enter.envAt k (ghosts m0 vs) st.data).base 2 = addrOf topologyLabel := base_at (i := 1) hrs rfl
  have hfew : T < 2 ^ 56 := hC.threads
  have vT : ParW.thr.eval (ParW.enter.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 T := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 e0) (BitVec.ofNat 64 p0) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add, hTe, Nat.add_comm]
  have v24 : (Sym.var 24).eval (ParW.enter.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 N := rfl
  have vone : ∀ {b : Bool}, ParW.fewT.eval (ParW.enter.envAt k (ghosts m0 vs) st.data) = b → b = decide (T ≤ 1) := fun h ↦ leC_eval vT (by omega) (by decide) h
  have spec := hjob yy (addrOf verticalSite.vt) (inps ls) c eq (dstF q) inp rfl rfl hnw hal (fun t ↦ (X.fits t).1) X.ok (fun t ↦ (X.fits t).2) sc.tbs
  have run := hrun yy (addrOf verticalSite.vt) (inps ls) c eq (dstF q) inp rfl rfl hnw hal (fun t ↦ (X.fits t).1) X.ok fun t ↦ (X.fits t).2
  rw [show (vfoldTasks (vNOut (inps ls))).length = N from hN] at spec run
  -- The job at the twin `m'` of a state `s'` after the store.
  have good : ∀ {f' : Nat} {m' : MachineData} {s' : MachineData}, 8 ≤ f' → f' ≤ S → KeptAt rt S σ T pool wp tb cell sc f' (taken g) (g.regions m0) m0 σ' lines own m' → FrSame m0 [] st.data.dmem m'.dmem →
      (∀ x, ¬ scratchRet m0 S x → m'.dmem.get? x = st.data.dmem.get? x) → TaskStep it m' s' →
      (yy).Good (fun d ↦ VFoldEnvAt inp d (gf m0 2128) (inps ls) c eq (dstF q)) inp (vfoldW (inps ls) (dstF q)) s'.dmem ∧ Cleared s'.dmem qs T := fun {f' m' s'} h8 hfS k1 f1 q1 hst ↦ by
    have V1 : ViewAt m0 qs T m' := ⟨⟨f1.word rfl (by decide) V.data.1, f1.word rfl (by decide) V.data.2⟩, ⟨f1.word rfl (by decide) V.slots.1, f1.word rfl (by decide) V.slots.2.1, f1.word rfl (by decide) V.slots.2.2⟩, f1.word rfl (by decide) V.rc⟩
    have F1 := F.keep f1 (by decide) fun b hb x hx ↦ q1 x (k0.own_stk H (hhB b hb) hx)
    have E1 := fold_env H (hold := foldB L W cs p cT) (fun _ h ↦ h) (o := 2128) (by decide) F1 fun i hi ↦ f1.word rfl (by omega) (hw i hi)
    refine ⟨job_good (Sd := Sd) H k1 (by omega) h8 hfS R hT hC.workerId.1 hst ino hOb mid hhB (fun h ↦ nqr (hr _ h)) (fun b hb h ↦ nob b hb (hr b h)) nqo V1 E1, fun w hw' ↦ (C w hw').of_agree fun i hi ↦ ?_⟩
    have hx : InRange qs (384 * T) (off qs (384 * w) + BitVec.ofNat 64 i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
    exact (hst.same _ (k1.mine H (by omega) (.inr (.inr ⟨_, mid, hx⟩))).2.2.2.2).trans (q1 _ (k0.own_stk H mid hx))
  refine task_walk H k0 tw0 it1 hp ParW.enter_ok.1 (v := 1) ParW.enter_ok.2 (by decide) ⟨rfl, rfl, rfl⟩ hrs (fun r hr ↦ ?_) (List.pairwise_singleton _ _) hpc (fun x hx ↦ ?_) (fun w hw' ↦ ?_) (fun x hx ↦ ?_) hs
    ⟨fun st1 _ c1 _ _ ↦ ?_, fun st1 _ c1 _ _ ↦ ?_, fun st1 p1 c1 s1 hlv ↦ ?_, fun st1 p1 c1 s1 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hr]
    exact ⟨sTopo, fun hx ↦ (H.task_shared VT.reads) (.inl (.inr (.inl hx)))⟩
  · simp only [ParW.enter, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (k0.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact rax.trans (ptr0 (i := 0) hrs rfl).symm
    · exact r14
  · simp only [ParW.enter, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> simp only [b2]
    · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact .ofNat w0
    · exact .ofNat w1
    · exact ByteWord.of w2 rfl
  · simp only [ParW.enter, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]
    exact b2
  · -- There are two tasks.
    exfalso
    have h : CmpOp.ult.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 2) = true := c1.1
    have := of_decide_eq_true (cmp_ult (by omega) (by decide) h).symm
    omega
  · exfalso
    have h : (zero (.var 24)).eval (ParW.enter.envAt k (ghosts m0 vs) st.data) = true := c1.1
    rw [zero_nat v24 (by omega)] at h
    have := of_decide_eq_true h
    omega
  · -- One thread: the trampoline runs all tasks.
    have hT1 : T = 1 := by have := of_decide_eq_true (vone c1.1).symm; omega
    obtain ⟨r1, -, i1, z1⟩ := hlv rfl
    obtain ⟨adi, asi, adx, abp, a13, -⟩ := r1
    have iso : (st1.data.dmem.get? it).isSome := by rw [i1]; rfl
    have tw := zeroTwin_twin it st1.data
    obtain ⟨k1, f1, q1⟩ := z1 _ tw
    replace k1 : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) (taken g) (g.regions m0) m0 σ' lines own (zeroTwin it st1.data) := k1
    have P1 := P.twin H k1 ((tw.regs _).trans abp) f1 (by unfold within; rfl) q1
    have hst := (tw.step iso).1
    obtain ⟨G1, C1⟩ := good (f' := depth m0 + 8) (by omega) (by omega) k1 f1 q1 hst
    have hS : Sd + drainFrame + 8 + depth m0 ≤ S := by omega
    have own1 : ∀ {x}, ((yy).Slots x ∨ (∃ w ∈ (yy).words, InRange w.1 8 x) ∨ inp x ∨ vfoldW (inps ls) (dstF q) x) → Mine S (Kit.written g m0) own m0 x ∧ ¬ scratchRet (zeroTwin it st1.data) Sd x := fun {x} hx ↦ by
      obtain ⟨u1, u2, -⟩ := job_mine (Sd := Sd) H k1 hS ino hOb mid hhB hx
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
    have offC : ∀ {x}, InRange cell 8 x → ¬ scratchRet (zeroTwin it st1.data) Sd x ∧ OffRt σ' T sc.tbs sc.off lines x := fun {x} hx ↦ by
      have hx' : DispatchReads pool wp T cell m0.dmem x := .inr (.inr (.inr (.inl hx)))
      obtain ⟨u1, u2, u3⟩ := H.shared x (.inl hx')
      have hp0 := H.poolByte (.inl hx')
      have nrt : ¬ RtMem σ' T lines (zeroTwin it st1.data).dmem x := fun hy ↦ (k1.back hy).elim hp0.2.1 fun hy ↦ hp0.2.2 (inr_reg hy)
      refine ⟨fun hy ↦ u1 (stk_ret H (k1.callee_ret H (by omega) (show Sd + (depth m0 + 8) ≤ S by omega) hy)), fun hy ↦ nrt (.inl hy), H.got x (.inl hx'), fun i hi hy ↦ hy.elim (fun hy ↦ u3 (inl_reg (cell_region hi hy))) fun hy ↦ nrt (.inr (.inr ⟨i, hi, hy⟩))⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := G1
    have bd : ∀ x, ¬ ((yy).Slots x ∨ vfoldW (inps ls) (dstF q) x) → (slotJobEff yy (flatV ls c eq) (taskW ls c q) ⟨0, N, 0⟩ st1.data.dmem).get? x = st1.data.dmem.get? x := fun x hx ↦
      slotJobEff_same (y := yy) (by decide : 8 + 24 * 12 < 2 ^ 64) hok.loc _ _ fun hy ↦ hx <| hy.imp (SlotView.slotB_in (y := yy) (by decide : 8 + 24 * 12 ≤ 384) (show 0 < T by omega)) fun ⟨i, _, hi, hy⟩ ↦ hok.inW i hi x hy
    refine (eventually_reaches (P1.lones H VT hT1 (by omega) tw iso spec (p1 _ rfl).1 (adi.trans (frame_ptr H hrs 1680)) (by rw [asi]; rfl) (by rw [adx, v24, BitVec.toNat_ofNat]; show N % 2 ^ 64 = N; omega) (show 0 < N by omega)
      ⟨g1, g2, g3, fun x hx ↦ g4 x (hx.elim (fun hx ↦ .inr (.inr (.inr hx))) fun hx ↦ .inr (.inr (.inl hx))), g5, fun x hx ↦ hst.kept x (k1.mine_map H (own1 (.inr (.inr hx))).1)⟩ (fun x hx ↦ ?_)
      (bs := (qs, 384 * T) :: outBs q) bd hb hnh fun x hx ↦ hx.elim (fun hx ↦ ⟨_, List.mem_cons_self, hx⟩) fun hx ↦ let ⟨b, hb, h⟩ := hOb x hx; ⟨b, List.mem_cons_of_mem _ hb, h⟩)).bind fun st2 ⟨⟨e1, e2, e3, e4, σ1, lines1, e5⟩, hr2⟩ ↦ ?_
    · rcases hx with (hx | hx | hx | hx) | hx | hx | hx
      · have := own1 (.inl hx); exact ⟨this.2, offM this.1⟩
      · have := own1 (.inr (.inl hx)); exact ⟨this.2, offM this.1⟩
      · exact offR ⟨(addrOf tlsIndex, 16), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
      · exact offC hx
      · obtain ⟨r, hr, hx⟩ := hx
        exact offR ⟨r, List.mem_append_left _ hr, hx⟩
      · have := own1 (.inr (.inr (.inl hx))); exact ⟨this.2, offM this.1⟩
      · have := own1 (.inr (.inr (.inr hx))); exact ⟨this.2, offM this.1⟩
    have tw2 := zeroTwin_twin it st2.data
    obtain ⟨P2, f2, o2⟩ := e5 _ tw2
    have hti : Tiles T 0 N [⟨0, N, 0⟩] := ⟨rfl, by show 0 < N; omega, Nat.le_refl _, by show 0 < T; omega, Nat.le_refl _⟩
    have hho := claims_done (m0 := m0) (d := st1.data.dmem) (d' := (zeroTwin it st2.data).dmem) hwq hnw hok hsp hWs hti C1 fun x hx ↦ by
      obtain ⟨m1, m2⟩ := own1 (x := x) (hx.imp_right fun h ↦ .inr (.inr h))
      exact (tw2.same x (k1.mine H (by omega) m1).2.2.2.2).trans (e4 x m1 fun hy ↦ m2 (by unfold scratch InRange at hy; unfold scratchRet InRange; omega))
    exact cont st2 _ σ1 lines1 (e1.trans (p1 _ rfl).2) tw2 e3 P2 ((f1.trans f2).mono (by decide)) (fun b hb x hx ↦ (o2 b (inr b hb) (nbr b hb) x hx).trans (q1 x (k0.own_stk H (inr b hb) hx))) (((e2 .r13 rfl).trans a13).trans r13) hho (s1.trans hr2)
  · -- The pool.
    have hT2 : 2 ≤ T := by have := of_decide_eq_false (vone c1.1).symm; omega
    obtain ⟨r1, -, i1, z1⟩ := hlv rfl
    obtain ⟨a14, abp, a13, -⟩ := r1
    have iso : (st1.data.dmem.get? it).isSome := by rw [i1]; rfl
    have tw := zeroTwin_twin it st1.data
    obtain ⟨k1, f1, q1⟩ := z1 _ tw
    replace k1 : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines own (zeroTwin it st1.data) := k1
    have P1 := P.twin H k1 ((tw.regs _).trans abp) f1 (by unfold within; rfl) q1
    have hst := (tw.step iso).1
    obtain ⟨G1, C1⟩ := good (f' := depth m0) (by omega) (by omega) k1 f1 q1 hst
    have hS : Sd + drainFrame + 8 + depth m0 ≤ S := by omega
    have pt := k1.pt H (C := verticalSite) VT hT2 hS rfl rfl hst
    have hhu : HoleUnmapped st1.data.dmem := HoleUnmapped.of_sameOutside (HoleUnmapped.of_kept hC.hole k1.hole) hst.same fun x hx ↦ by
      subst hx
      exact (tw.step iso).2.kept _ iso
    have hent : VtableSlotAt (topOf m0 (zeroTwin it st1.data)).dmem (addrOf verticalSite.vt) vtableCall (Kraken.label! (trampoline 0)) :=
      ⟨VT.ro.word H k1 (r := (addrOf verticalSite.vt, vtableCall + 8)) (o := vtableCall) (List.mem_singleton_self _) (Nat.le_refl _) (hVt _ mv).1, (hVt _ mv).2⟩
    have hnwt : ∀ w < T, NoWrap (sc.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw' ↦ by
      by_cases h0 : w = 0
      · subst h0
        have := H.ready.1.2.2.2.2
        rw [← this.1]
        exact this.2.1
      · exact (H.start hT2).2.1.2 w (by omega) hw'
    have hdat : (yy).data = gf m0 0 + BitVec.ofNat 64 verticalSite.env := by show gf m0 1680 = gf m0 0 + BitVec.ofNat 64 1680; rw [← gf_add, Nat.zero_add]
    have jt := slots_job (C := verticalSite) (y := yy) (i := 0) (tasks := N) (val := flatV ls c eq) (stop := fun _ ↦ False) (sc := { sc with lines := lines }) (σ0 := σ') (mE := topOf m0 (zeroTwin it st1.data)) (F := gf m0 0) (S := 3072 + (Sd + drainFrame + 8)) (l := lines)
      (σ := σ') hd run hok hsp G1 hhu hnwt (show 0 < T by omega) (show 0 < N by omega) hN62
      hdat hent (by show N = (reg st1.data .r14).toNat; rw [a14, v24, BitVec.toNat_ofNat]; omega) (job_byte H k1 k1 hS R O G hst ino hOb mid hhB) fun x hx ↦ hx.elim (fun hx ↦ own_free H k1 VT hT2 hS mid hx) fun hx ↦ let ⟨b, hb, h⟩ := hOb x hx; own_free H k1 VT hT2 hS (ino b hb) h
    have hsp' : rspOf st1.data = gf m0 0 := tw.rsp.symm.trans (k1.rsp.trans H.gf0.symm)
    refine (eventually_reaches (site_to (stop := fun _ ↦ False) verticalSite_ok hp pt (p1 _ rfl) hsp' (tw.df.symm.trans k1.df) hbud stopsOk_none jt)).bind fun st2 ⟨hx, hr2⟩ ↦ ?_
    obtain ⟨σ1, lines1, E⟩ := hx.resolve_left id
    obtain ⟨t1, t2, t3, -⟩ := task_off H k1 VT (by omega)
    have iso2 : (st2.data.dmem.get? it).isSome := E.kept _ (fun hx ↦ hx.elim t2 fun hx ↦ hx.elim (not_none_of_some iso) fun ⟨i, hi, hx⟩ ↦ t3 (line_region (sc := { sc with lines := lines }) hi hx)) iso
    have tw2 := zeroTwin_twin it st2.data
    obtain ⟨P2, f2, o2⟩ := P1.sites H VT verticalSite_ok hT2 hS rfl (by simp [verticalSite]) hst (tw.regs _).symm E (tw2.step iso2).2 tw2.word tw2.rsp (tw2.df.trans E.df) (tw2.regs _) (bs := (qs, 384 * T) :: outBs q) hb hnh
      (fun x hx ↦ hx.elim (fun hx ↦ ⟨_, List.mem_cons_self, hx⟩) fun hx ↦ let ⟨b, hb, h⟩ := hOb x hx; ⟨b, List.mem_cons_of_mem _ hb, h⟩) (by decide)
    obtain ⟨cl, d, hti, hd1, hd2⟩ := slots_ran (y := yy) (inputs := inp) (W := vfoldW (inps ls) (dstF q)) (out := taskW ls c q) E
    have hho := claims_done (m0 := m0) (d := d) (d' := (zeroTwin it st2.data).dmem) hwq hnw hok hsp hWs hti (fun w hw' ↦ (C1 w hw').of_agree fun i hi ↦ hd1 _ (.inl (show InRange qs (384 * T) _ by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_lt' (by omega)))) fun x hx ↦ by
      have hm : Mine S (Kit.written g m0) own m0 x := hx.elim (fun hx ↦ .inr (.inr ⟨_, mid, hx⟩)) fun hx ↦ let ⟨b, hb, h⟩ := hOb x hx; .inr (.inr ⟨b, ino b hb, h⟩)
      exact (tw2.same x (k1.mine H (by omega) hm).2.2.2.2).trans (hd2 x (hx.imp_right .inr))
    exact cont st2 _ σ1 lines1 E.pc tw2 iso2 P2 ((f1.trans f2).mono (by decide)) (fun b hb x hx ↦ (o2 b (inr b hb) (nbr b hb) x hx).trans (q1 x (k0.own_stk H (inr b hb) hx)))
      (((E.regs (.r13, .kept) (by simp [verticalSite])).trans a13).trans r13) hho (s1.trans hr2)

end

end

#guard_axioms fold_disp

end ProverAsm.Bus.X64.Products.Vert
