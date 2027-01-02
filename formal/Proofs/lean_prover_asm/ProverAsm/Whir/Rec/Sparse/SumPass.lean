module

public import ProverAsm.Whir.Rec.Sparse.SumBody
import all ProverAsm.Whir.Rec.Sparse.Walks2
import ProverX64V3Clmul.Whir.SumStrips.Base
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sparse arm: the last passes run (x86-64)

`code63`: the code around the last passes' dispatch. `sum_src`: what the closure finds at the cut. `last_passes`: from directive 6750 to 6910. The table's buffer has the model's elements (`SumData.new`), or a claim's refused allocation
ends the run.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (itAt own_live)
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat)
open ProverX64V3Clmul.Whir.SumStrips
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

theorem ok63 : site63.Ok := site63_ok

/-- **The code around the dispatch.** R14 holds any number `t`: the closure is called with the literal 64. -/
theorem code63 [Kraken.Labels] {t : Nat} : JobCode site63 6750 6763 6767 6910 t 64 sumLabel := by
  refine ⟨⟨jtS, cutsS, _, uS2, fun lf hl ↦ ?_⟩, ⟨jtS, cutsS, _, uC2, fun lf hl ↦ ?_⟩, fun i0 hi ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · refine ⟨site_leaves.2.2.2.2.1, .inr ⟨_, _, rfl, fun {env T} hT e hc ↦ ?_⟩⟩
      have h : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.vars 24) (env.vars 23)) (BitVec.ofNat 64 2)) = true := hc _ List.mem_cons_self
      rw [e, ult_nat (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    · exact ⟨site_leaves.2.2.2.2.1, .inl ⟨_, _, rfl⟩⟩
  · obtain rfl := List.mem_singleton.mp hl
    exact .inr ⟨_, _, _, rfl, site_leaves.2.2.2.2.2.1, rfl, fun _ ↦ rfl⟩
  · rcases hi with rfl | rfl
    · exact ⟨jtS, cutsS, _, uE2, site_leaves.2.2.2.2.2.2.1⟩
    · exact ⟨jtS, cutsS, _, uE3, site_leaves.2.2.2.2.2.2.2⟩

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 own2 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {o v p e b : BitVec 64} {D : SumData} {k ks kr t : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **What the closure finds** at a cut, from the words of the frame and the held blocks' content. -/
theorem sum_src (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hS : recFrame + 8 ≤ S)
    (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data) (ws : Ws m0 (sumWs m0 D o v p e b) st.data) (env : ∀ i < 10, FrWord m0 (3136 + 8 * i) (fr m0 (env2.getD i 0)).toNat st.data)
    (hm : BytesAt st.data.dmem o (D.occ.toList.map fun b ↦ if b then 1 else 0)) (hsm : Mapped st.data.dmem v (24 * D.stage.size))
    (hst : ∀ w < D.occ.size, D.occ.getD w false = true → ∀ c < 64, ∀ e < 16, BytesAt st.data.dmem (v + BitVec.ofNat 64 (24 * D.at' w c e)) (D.stage.getD (D.at' w c e) 0).toBytes) (hpl : BytesAt st.data.dmem p (planBytes D))
    (hen : ∀ i ≤ D.steps.length, WordAt st.data.dmem (e + BitVec.ofNat 64 (8 * i)) 8 (D.first i)) : SumSrc (sumA m0 o v p e b) D st.data.dmem := by
  have L0 : ProverAsm.Whir.Open.Lead m0 recFrame tb st.data st.data := ⟨rfl, h.df, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  have tab : ∀ t ∈ sumTabs, BytesAt st.data.dmem (addrOf t.1) t.2 ∧ (addrOf t.1).toNat % tableAlign t.1 = 0 := fun t ht ↦
    ro_tab (ts := sumRo) hE hI h H L0 (by omega) sumRo_sub (sumTabs_mem t ht) (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have t1 := tab (".LCPI695_0", tab32) (by simp [sumTabs])
  have t2 := tab (".LCPI689_0", over0) (by simp [sumTabs])
  have t3 := tab (".LCPI689_1", over1) (by simp [sumTabs])
  have t4 := tab (".LCPI689_2", over2) (by simp [sumTabs])
  have fo : ∀ x y, fr m0 x + BitVec.ofNat 64 y = fr m0 (x + y) := fun x y ↦ (fr_off (m0 := m0) x y).symm
  have vec : ∀ {x : Nat} {y : BitVec 64} {n : Nat}, (x + 8, y.toNat) ∈ sumWs m0 D o v p e b → (x + 16, n) ∈ sumWs m0 D o v p e b → x + 24 + 48 ≤ recFrame → Mapped st.data.dmem (fr m0 x) 24 ∧ WordAt st.data.dmem (fr m0 x + 8#64) 8 y.toNat ∧ WordAt st.data.dmem (fr m0 x + 16#64) 8 n :=
    fun {x y n} h1 h2 hx ↦ ⟨fun i hi ↦ h.stk_map H (H.stkR.mpr (by
      have hr := H.rsp
      have hrf : recFrame = 7816 := rfl
      have e : (fr m0 x + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - recFrame + (x + i) := by
        rw [fo]; unfold fr
        rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
      omega)), by have := ws.get h1; unfold FrWord at this; rwa [← fo] at this, by have := ws.get h2; unfold FrWord at this; rwa [← fo] at this⟩
  refine ⟨fun i x hi ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ⟨ws.get (o := 288) (v := (fr m0 840).toNat) (by simp [sumWs]), ?_, ?_⟩, hm, hsm, hst, hpl, hen, ⟨t1.1, by have := t1.2; rwa [sumTabs_align] at this⟩, t2.1, t3.1, t4.1⟩
  · have hi10 : i < 10 := (List.getElem?_eq_some_iff.mp hi).1
    have := env i hi10
    unfold FrWord at this
    rw [← fo] at this
    have e : x = fr m0 (env2.getD i 0) := by
      match i, hi10 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact (Option.some.inj hi).symm
    rw [e]
    exact this
  · simp only [sumA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ws.get (by simp [sumWs])
  · simp only [sumA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact vec (x := 376) (by simp [sumWs]) (by simp [sumWs]) (by decide)
    · exact vec (x := 336) (by simp [sumWs]) (by simp [sumWs]) (by decide)
    · exact vec (x := 256) (by simp [sumWs]) (by simp [sumWs]) (by decide)
    · exact vec (x := 136) (by simp [sumWs]) (by simp [sumWs]) (by decide)
  · show WordAt st.data.dmem (fr m0 288 + BitVec.ofNat 64 8) 8 _
    rw [fo]; exact ws.get (o := 288 + 8) (v := (fr m0 256).toNat) (by simp [sumWs])
  · show WordAt st.data.dmem (fr m0 288 + BitVec.ofNat 64 16) 8 _
    rw [fo]; exact ws.get (o := 288 + 16) (v := (fr m0 136).toNat) (by simp [sumWs])

/-- **The last passes**, from 6750 to 6910: the table's buffer has the new elements. -/
theorem last_passes (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8)
    (hp : Placed recCode k) (hpf : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure3.code ks) (hpr : Placed ProverX64V3Clmul.Whir.Closure3Closure0.code kr) (hb : 992 + rt.budget ≤ Sd) (hS : Sd + 768 + recFrame ≤ S)
    (hT0 : 0 < T) (hT : T < 2 ^ 62) (hd : DrainSpecMachine rt Sd cell sc.off) (hlib : LoneLib rt (sc.tbs 0)) (hhole : HoleOff rt)
    (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ' lines own L st.data) (hh : SumHeld own D o v p e b) (hfit : D.Fit) (src : SumSrc (sumA m0 o v p e b) D st.data.dmem)
    (h12 : ∀ b ∈ own1, b ∈ own2) (h2 : ∀ b ∈ own2, b ∈ own) (hoff : ∀ x ∈ own2, x.1 ≠ b) (r14 : reg st.data .r14 = BitVec.ofNat 64 t) (r12 : reg st.data .r12 = b) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (hpc : st.pc = Host.addrOf (k + 6750)) (hr : Reaches s0 st)
    (stopped : ∀ st', ClaimNull (sumCalls ks) st' → Reaches s0 st' → R st')
    (cont : ∀ st' σ2 l2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ2 l2 own (L ++ [(16, 24)]) st'.data → FrSame m0 recFrame frN [(16, 24)] st.data.dmem st'.data.dmem → OwnSame own2 st.data.dmem st'.data.dmem →
      (∀ u < D.keep, BytesAt st'.data.dmem (b + BitVec.ofNat 64 (24 * u)) (D.new u).toBytes) → reg st'.data .r12 = b → st'.pc = Host.addrOf (k + 6910) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hro := (ro_of hE hI).sub sumRo_sub
  refine arm_job (C := site63) (own2 := own2) (stop := ClaimNull (sumCalls ks)) H hAr hp rfl (code63) ok63 rfl (fun _ _ ↦ rfl) (by decide) (by decide) rfl rfl rfl (siteRoS hE hI) hro hS hT0 hT (by omega) hd hlib hhole (claimNull_ok (sumCalls_exits ks)) hM.kept
    (fun hF L0 hf ↦ sum_body H hro hpf hpr hb (fun _ h ↦ h) (by omega) hM.kept hh hfit src L0 hF hf) h2 (fun x hx q hq hv ↦ hoff x hx (congrArg Prod.fst (ProverAsm.Whir.Open.own_eq hM.kept (h2 x hx) hh.kept hq hv))) r14 w8 hpc hr stopped
    fun s1 σ2 l2 cs d hM1 ht hd1 hd2 h12k hpc1 hr1 ↦ ?_
  refine cont s1 σ2 l2 (hM.trans_keep (hM1.less h12)) hM1.frame hM1.same (fun u hu i hi ↦ ?_) ((h12k (by simp [site63])).trans r12) hpc1 hr1
  rw [eBytes_length] at hi
  have hst := own_live hM.kept hh.kept
  have hk63 : 24 * D.keep < 2 ^ 63 := hst.2.2.2.1
  have hK : 24 * D.keep ≤ 18446744073709551616 := by omega
  have e1 : b + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - b = BitVec.ofNat 64 (24 * u + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have e2 : (b + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - b).toNat = 24 * u + i := by rw [e1]; exact nat64 (by omega)
  have hin : InRange b (24 * D.keep) (b + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i) := by unfold InRange; rw [e2]; omega
  rw [hd2 _ ⟨_, hh.kept, hin⟩ (.inr hin)]
  have hwin : SumData.strip u < 64 := by show u % 1024 / 16 < 64; omega
  obtain ⟨c, hc, h3, h4⟩ := Tiles.cover ht (SumData.strip u) (Nat.zero_le _) hwin
  have ed : (24 * u + i) / 24 = u := by omega
  have hW : sumW (sumA m0 o v p e b) D c (b + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i) := by
    refine ⟨hin, ?_⟩
    show c.start ≤ SumData.strip ((b + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - b).toNat / 24) ∧ SumData.strip ((b + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - b).toNat / 24) < c.stop
    rw [e2, ed]; exact ⟨h3, h4⟩
  rw [(elem_claims (b := b) (new := D.new) hK (fun _ _ hq ↦ hq.1) cs d).1 ⟨c, hc, hW⟩, e2]
  unfold elemByte
  rw [ed, show (24 * u + i) % 24 = i by omega, List.getD_eq_getElem _ _ (by rw [eBytes_length]; exact hi)]

end

#guard_axioms code63
#guard_axioms sum_src
#guard_axioms last_passes

end

end ProverAsm.Whir.Rec.Sparse
