module

public import ProverAsm.Whir.Rec.Sparse.FillBody
import all ProverAsm.Whir.Rec.Sparse.Walks2
import ProverX64V3Clmul.Whir.FillStrips.Base
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sparse arm: the first pass runs (x86-64)

`code59`: the code around the first pass's dispatch. `first_pass`: from directive 4949 to 5105. Each element of the buffer whose window holds a nonzero is the model's (`FillData.new`), or a claim's refused allocation ends the run.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (itAt own_live)
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat)
open ProverX64V3Clmul.Whir.FillStrips
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

/-- The window of an element is one of the windows. -/
theorem winOf_lt {D : FillData} {u : Nat} (hu : u < 2 ^ D.dim) : D.winOf u < D.wins := by
  have h1 : 2 ^ D.dim = 2 ^ D.R * (2 ^ D.k * 1024) := by rw [show D.dim = D.R + D.k + 10 from rfl, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  have h2 : u / (2 ^ D.k * 1024) < 2 ^ D.R := by rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.two_pow_pos _) (by decide))]; omega
  have h3 : D.line u % 2 ^ D.k < 2 ^ D.k := Nat.mod_lt _ (Nat.two_pow_pos _)
  show u / (2 ^ D.k * 1024) * 2 ^ D.k + D.line u % 2 ^ D.k < 2 ^ (D.R + D.k)
  rw [Nat.pow_add]
  calc _ < u / (2 ^ D.k * 1024) * 2 ^ D.k + 2 ^ D.k := Nat.add_lt_add_left h3 _
    _ = (u / (2 ^ D.k * 1024) + 1) * 2 ^ D.k := by rw [Nat.succ_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ h2

theorem ok59 : site59.Ok := site59_ok

/-- **The code around the dispatch.** -/
theorem code59 [Kraken.Labels] {t : Nat} (h0 : 0 < t) (ht : t < 2 ^ 62) : JobCode site59 4949 5095 5102 5105 t t fillLabel := by
  refine ⟨⟨jtS, cutsS, _, uS1, fun lf hl ↦ ?_⟩, ⟨jtS, cutsS, _, uC1, fun lf hl ↦ ?_⟩, fun i0 hi ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨site_leaves.1, .inl ⟨_, _, rfl⟩⟩
    · exact ⟨site_leaves.2.1, .inl ⟨_, _, rfl⟩⟩
    · refine ⟨site_leaves.2.1, .inr ⟨_, _, rfl, fun {env T} hT e hc ↦ ?_⟩⟩
      have h : (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.vars 24) (env.vars 23)) (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.vars 24) (env.vars 23)) (BitVec.ofNat 64 1)) = false := hc _ List.mem_cons_self
      rw [e, ult_nat (by omega) (by decide), eq_nat (by omega) (by decide), Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · refine .inl ⟨_, rfl, fun {env} e hc ↦ ?_⟩
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars 20) (env.vars 20)) (BitVec.ofNat 64 0) = true := hc _ List.mem_cons_self
      rw [e, and_same, eq_nat (by omega) (by decide), decide_eq_true_iff] at h
      omega
    · exact .inr ⟨_, _, _, rfl, site_leaves.2.2.1, rfl, fun e ↦ e⟩
  · obtain rfl : i0 = 5102 := hi.elim id id
    exact ⟨jtS, cutsS, _, uE1, site_leaves.2.2.2.1⟩

section
variable [Host] {rt : Runtime} {S Sd Q : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 own2 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {o p ev tb' v : BitVec 64} {D : FillData} {k kf : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **What the closure finds** at a cut, from the words of the frame and the held blocks' content. -/
theorem fill_src (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hS : recFrame + 8 ≤ S)
    (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data) (hocc : D.occ.size = D.wins) (ws : Ws m0 (fillWs D o p v) st.data) (env : ∀ i < 10, FrWord m0 (3136 + 8 * i) (fr m0 (env1.getD i 0)).toNat st.data)
    (hm : BytesAt st.data.dmem o (D.occ.toList.map fun b ↦ if b then 1 else 0)) (hz : BytesAt st.data.dmem p (nzBytes D)) (ntt : NttAt st.data.dmem (fr m0 1168) ev tb' D.dim) : FillSrc (fillA m0 o p ev tb' v) D st.data.dmem := by
  have L0 : ProverAsm.Whir.Open.Lead m0 recFrame tb st.data st.data := ⟨rfl, h.df, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  have tab : ∀ t ∈ fillTabs, BytesAt st.data.dmem (addrOf t.1) t.2 ∧ (addrOf t.1).toNat % tableAlign t.1 = 0 := fun t ht ↦
    ro_tab (ts := fillRo) hE hI h H L0 (by omega) fillRo_sub (fillTabs_mem t ht) (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have t1 := tab (".LCPI688_0", lanes) (by simp [fillTabs])
  have t2 := tab (".LCPI688_6", ProverX64V3Clmul.Whir.SumStrips.tab32) (by simp [fillTabs])
  have fo : ∀ x y, fr m0 x + BitVec.ofNat 64 y = fr m0 (x + y) := fun x y ↦ (fr_off (m0 := m0) x y).symm
  have vec : ∀ {x : Nat} {b : BitVec 64} {n : Nat}, (x + 8, b.toNat) ∈ fillWs D o p v → (x + 16, n) ∈ fillWs D o p v → x + 24 + 48 ≤ recFrame → Mapped st.data.dmem (fr m0 x) 24 ∧ WordAt st.data.dmem (fr m0 x + 8#64) 8 b.toNat ∧ WordAt st.data.dmem (fr m0 x + 16#64) 8 n :=
    fun {x b n} h1 h2 hx ↦ ⟨fun i hi ↦ h.stk_map H (H.stkR.mpr (by
      have hr := H.rsp
      have hrf : recFrame = 7816 := rfl
      have e : (fr m0 x + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - recFrame + (x + i) := by
        rw [fo]; unfold fr
        rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
      omega)), by have := ws.get h1; unfold FrWord at this; rwa [← fo] at this, by have := ws.get h2; unfold FrWord at this; rwa [← fo] at this⟩
  refine ⟨fun i x hi ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, hm, hz, ntt, ⟨t2.1, by have := t2.2; rwa [fillTabs_align.2] at this⟩, ⟨t1.1, by have := t1.2; rwa [fillTabs_align.1] at this⟩,
    fun c hc ↦ (tab (c.1, LeanVM.Protocol.KeccakHash.wordBytes c.2) (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))).1⟩
  · have hi10 : i < 10 := (List.getElem?_eq_some_iff.mp hi).1
    have := env i hi10
    unfold FrWord at this
    rw [← fo] at this
    have e : x = fr m0 (env1.getD i 0) := by
      match i, hi10 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact (Option.some.inj hi).symm
    rw [e]
    exact this
  · simp only [fillA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ws.get (by simp [fillWs])
  · simp only [fillA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hocc]; exact vec (x := 376) (by simp [fillWs]) (by simp [fillWs]) (by decide)
    · exact vec (x := 608) (by simp [fillWs]) (by simp [fillWs]) (by decide)

/-- **The first pass**, from 4949 to 5105. -/
theorem first_pass (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8)
    (hp : Placed recCode k) (hpf : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure1.code kf) (hsort : SortUsizeIn rt Q) (hb : 1136 + rt.budget ≤ Sd) (hQ : 1136 + Q ≤ Sd) (hS : Sd + 768 + recFrame ≤ S)
    (hT0 : 0 < T) (hT : T < 2 ^ 62) (hd : DrainSpecMachine rt Sd cell sc.off) (hlib : LoneLib rt (sc.tbs 0)) (hhole : HoleOff rt)
    (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ' lines own L st.data) (hh : FillHeld own D o p ev tb' v) (hfit : D.Fit) (src : FillSrc (fillA m0 o p ev tb' v) D st.data.dmem)
    (h12 : ∀ b ∈ own1, b ∈ own2) (h2 : ∀ b ∈ own2, b ∈ own) (hoff : ∀ b ∈ own2, b.1 ≠ v) (r14 : reg st.data .r14 = BitVec.ofNat 64 D.wins) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (hpc : st.pc = Host.addrOf (k + 4949)) (hr : Reaches s0 st)
    (stopped : ∀ st', ClaimNull (fillCalls kf) st' → Reaches s0 st' → R st')
    (cont : ∀ st' σ2 l2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ2 l2 own (L ++ [(48, 52), (16, 24)]) st'.data → FrSame m0 recFrame frN [(48, 52), (16, 24)] st.data.dmem st'.data.dmem → OwnSame own2 st.data.dmem st'.data.dmem →
      (∀ u < 2 ^ D.dim, D.occ.getD (D.winOf u) false = true → BytesAt st'.data.dmem (v + BitVec.ofNat 64 (24 * u)) (D.new u).toBytes) → reg st'.data .r12 = reg st.data .r12 → st'.pc = Host.addrOf (k + 5105) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := sizes hfit
  have hpow : 2 ^ D.dim ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) z4
  have hw0 : 0 < D.wins := Nat.two_pow_pos _
  have hw62 : D.wins < 2 ^ 62 := Nat.lt_of_le_of_lt z1 (by decide)
  have hro := (ro_of hE hI).sub fillRo_sub
  refine arm_job (C := site59) (own2 := own2) (stop := ClaimNull (fillCalls kf)) H hAr hp rfl (code59 hw0 hw62) ok59 rfl (fun _ h ↦ h) (by decide) (by decide) rfl rfl rfl (siteRoF hE hI) hro hS hT0 hT (by omega) hd hlib hhole (claimNull_ok (fillCalls_exits kf)) hM.kept
    (fun hF L0 hf ↦ fill_body H hro hpf hsort hb hQ (fun _ h ↦ h) (by omega) hM.kept hh hfit src L0 hF hf) h2 (fun b hb q hq hv ↦ hoff b hb (congrArg Prod.fst (ProverAsm.Whir.Open.own_eq hM.kept (h2 b hb) hh.stage hq hv))) r14 w8 hpc hr stopped
    fun s1 σ2 l2 cs d hM1 ht hd1 hd2 h12k hpc1 hr1 ↦ ?_
  refine cont s1 σ2 l2 (hM.trans_keep (hM1.less h12)) hM1.frame hM1.same (fun u hu ho i hi ↦ ?_) (h12k (by simp [site59])) hpc1 hr1
  rw [eBytes_length] at hi
  have hst := own_live hM.kept hh.stage
  have hK : 24 * 2 ^ D.dim ≤ 18446744073709551616 := by omega
  have e1 : v + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - v = BitVec.ofNat 64 (24 * u + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have e2 : (v + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - v).toNat = 24 * u + i := by rw [e1]; exact nat64 (by omega)
  have hin : InRange v (24 * 2 ^ D.dim) (v + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i) := by unfold InRange; rw [e2]; omega
  rw [hd2 _ ⟨_, hh.stage, hin⟩ (.inr hin)]
  have hwin : D.winOf u < D.wins := winOf_lt hu
  obtain ⟨c, hc, h3, h4⟩ := Tiles.cover ht (D.winOf u) (Nat.zero_le _) hwin
  have ed : (24 * u + i) / 24 = u := by omega
  have hW : fillW (fillA m0 o p ev tb' v) D c (v + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i) := by
    refine ⟨hin, ?_, ?_⟩
    · show c.start ≤ D.winOf ((v + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - v).toNat / 24) ∧ D.winOf ((v + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - v).toNat / 24) < c.stop
      rw [e2, ed]; exact ⟨h3, h4⟩
    · show D.occ.getD (D.winOf ((v + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 i - v).toNat / 24)) false = true
      rw [e2, ed]; exact ho
  rw [(elem_claims (b := v) (new := D.new) hK (fun _ _ hq ↦ hq.1) cs d).1 ⟨c, hc, hW⟩, e2]
  unfold elemByte
  rw [ed, show (24 * u + i) % 24 = i by omega, List.getD_eq_getElem _ _ (by rw [eBytes_length]; exact hi)]

end

#guard_axioms code59
#guard_axioms fill_src
#guard_axioms first_pass

end

end ProverAsm.Whir.Rec.Sparse
