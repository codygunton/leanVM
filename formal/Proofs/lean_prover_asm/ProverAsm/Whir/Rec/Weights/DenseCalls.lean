module

public import ProverAsm.Whir.Rec.Weights.FoldCalls
public import ProverAsm.Whir.Rec.Kit.PowersCall
public import ProverX64V3Clmul.Whir.EvalSk.Contract
public import ProverAsm.Contract.Layout.F64Inv
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the calls of its setup (x86-64)

- `new_swap`: `new_back` for a contract that says the live blocks as a set.
- `sk_mid`: `eval_sk_at_vks`, which writes its `Vec` into the frame and hands out a held block, or ends at a refused allocation.
- `inv_mid`: `F64::inv`, which writes nothing but its stack.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open ProverAsm.Contract.Layout.F64Inv
open ProverX64V3Clmul.Whir.EvalSk (SkSpec SkPre SkPost)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

theorem skTables_sub : ∀ t ∈ ProverX64V3Clmul.Whir.EvalSk.tables, t ∈ recTables ++ calleeTables := by decide +kernel

theorem invTables_sub : ∀ t ∈ invTables, t ∈ recTables ++ calleeTables := fun t ht ↦ by
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_append_left _ (by decide +kernel)
  · exact List.mem_append_right _ (List.mem_append_right _ ht)

section
variable [Kraken.Labels] {rt : Runtime} {S N : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m m' : MachineData}
  {F f' : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

/-- **The cut after a call that hands out one block.** -/
theorem new_swap {G : BitVec 64 → Prop} {new : BitVec 64 × Nat} {L : List (Nat × Nat)} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines own m) (hF : 48 ≤ F) (hn : N + (F + 8) ≤ S) (hp : RtPost rt N σ' σ'' G m m') (hng : NoGift σ' σ'' m) (hdf : m'.df = false)
    (hl : LiveSwap σ' σ'' [] [new]) (h0 : 0 < new.2) (hnew : ∀ q, InRange new.1 new.2 q → σ'.own q ∨ (m.dmem.get? q).isNone) (hG : ∀ q, G q → Mine S ps own m0 q)
    (hGo : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ G q) (hGf : ∀ o < F + 8 + 8, G (slot m0 F o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ'' lines (new :: own) m' ∧ FrSame m0 F (F + 8 + 8) L m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem ∧ new ∉ own := by
  have hno : new ∉ own := fun hm ↦ hk.own_rt hm (inRange_self h0) ((hnew _ (inRange_self h0)).imp_right .inl)
  refine ⟨hk.rtCall (old := []) (new := [new]) H (by omega) hn hp hrsp hdf hl (fun _ h ↦ absurd h List.not_mem_nil) hG (fun q hq ho ↦ ?_) (fun _ h ↦ h.elim) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
      (List.nodup_cons.mpr ⟨hno, own_nodup hk.own hk.la⟩),
    frSame_rt H hA hk hn hp hGf, ownSame_rt H hk (by omega) hn hp (fun _ h ↦ h) hGo, hno⟩
  · have := (hk.mine H (by omega) (hG q hq)).2.1
    exact absurd ((hng q ho).imp_right .inl) this
  · obtain rfl := List.mem_singleton.mp hb
    exact .inr fun q hq ↦ (hnew q hq).imp_right .inl
  · exact (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩

end

section
variable [Host] {rt : Runtime} {S N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **A call of `eval_sk_at_vks`** for `n` variables, its result at the code offset `o`. -/
theorem sk_mid {ks : Nat} (hsk : SkSpec ks rt N) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hn : N + (recFrame + 8) ≤ S) {o n : Nat} (ho : o + 24 + 48 ≤ recFrame) (hn62 : n ≤ 62)
    (hrdi : reg st.data .rdi = slot m0 recFrame o) (hrsi : reg st.data .rsi = BitVec.ofNat 64 n) (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks.entryLabel) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → ProverX64V3Clmul.Runtime.AllocAbort st' → R st')
    (cont : ∀ st' σ'' p, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ'' lines ((p, 8 * (n + 1)) :: own) (L ++ [(o, o + 24)]) st'.data → (p, 8 * (n + 1)) ∉ own →
      st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      VecKAt st'.data.dmem (slot m0 recFrame o) p (ProverAsm.Model.Whir.Induce.evalSkAtVks n).toList → UsizeAt st'.data.dmem (slot m0 recFrame o) (n + 1) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have Ro := ro_of hE hI
  have hk := hM.kept
  have hfr : recFrame = 7816 := rfl
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H hA hk (by decide) hn ho
  have hsub : ∀ r ∈ tableRegions ProverX64V3Clmul.Whir.EvalSk.tables, r ∈ readOnly := fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, skTables_sub t ht, rfl⟩))
  have R' := Ro.sub hsub
  have htab : TablesAt m0 S ProverX64V3Clmul.Whir.EvalSk.tables := fun t ht ↦ hE.pre.2.2.2.2.1.2.2.1 t (skTables_sub t ht)
  have hL : Lent S N a.ps own m0 st.data [(slot m0 recFrame o, 24)] := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨s1, fun q hq ↦ ⟨(s4 q hq).2.2.2.2.1, (s4 q hq).1⟩⟩
  have hreg := hL.regionsRo H hk (by omega) (by omega) hn (fun r hr h0 ↦ by obtain rfl := List.mem_singleton.mp hr; exact absurd h0 (by show ¬ (24 : Nat) = 0; decide)) (List.pairwise_singleton _ _) R'
    (by intro r hr; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact (show ∀ t ∈ ProverX64V3Clmul.Whir.EvalSk.tables, 0 < t.2.length by decide) t ht)
    (fun r hr h0 ↦ by obtain rfl := List.mem_singleton.mp hr; exact absurd h0 (by show ¬ (24 : Nat) = 0; decide))
  have hrt := hk.rtPre H (by omega) hn
  have hru := hk.rule H (by decide) (by omega)
  have htabs := R'.tablesAt H hk (by omega) hn htab
  have al : ∀ t ∈ ProverX64V3Clmul.Whir.EvalSk.tables, (addrOf t.1).toNat % tableAlign t.1 = 0 := fun t ht ↦ (htabs t ht).1.2
  have hpre : SkPre rt N σ' n st.data :=
    { rt := hrt, rule := hru, rsi := hrsi, small := hn62, result := by rw [hrdi]; exact s2, tables := htabs
      align := ⟨al (".LCPI685_0", _) (.head _), al (".LCPI685_8", ProverAsm.Statement.Commit.X64.nibbleReduceBytes) (by decide +kernel)⟩
      apart := by rw [hrdi]; exact hreg }
  refine call_step ((hsk σ' n).orAbort (ProverX64V3Clmul.Whir.allocEnds_ok _ _ _)) hpc hpre hr (fun st' hpc' hsp' hq hr' ↦ ?_) stop
  obtain ⟨σ'', p, hp, hng, hl, hnew, hv, hc, hdf⟩ := hq
  rw [hrdi] at hp hv hc
  obtain ⟨k1, k2, k3, k4⟩ := new_swap (f' := recFrame) (L := [(o, o + 24)]) H hA hk (by decide) hn hp hng hdf hl (by show 0 < 8 * (n + 1); omega) (fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact (hnew.1.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id)
    (fun q hq ↦ (s4 q hq).2.2.2.2.1) (fun b hb q hq hg ↦ (s4 q hg).2.2.2.1 ⟨b, hb, hq⟩)
    (fun i hi hg ↦ ⟨_, List.mem_cons_self, slot_in H hA (by omega) (by omega) hi hg⟩) (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp')
  refine cont st' σ'' p ⟨⟨k1, hM.frame.trans k2, hM.same.trans (k3.sub hM.sub), fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, fun q hq ↦ ?_⟩ k4 hpc' hp.1.1 hv hc hr'
  have := ps_keep_rt H hk (by decide) hn hp fun q hq hg ↦ (s4 q hg).2.1 hq
  rw [← hM.state q hq, ← eq_add_off (a := a.ps) (q := q)]
  exact this _ hq

/-- **A call of `F64::inv`.** -/
theorem inv_mid (hinv : InvTablesSpec N) (hN : ProverX64V3Clmul.Field.Inv.invStack ≤ N) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hn : N + (recFrame + 8) ≤ S)
    (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Field.F64Inv.entryLabel) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines own L st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      reg st'.data .rax = ProverAsm.FieldE.inv64 (reg st.data .rdi) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hA := args_of hE hI
  have Ro := ro_of hE hI
  have hk := hM.kept
  have hsub : ∀ r ∈ tableRegions invTables, r ∈ readOnly := fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, invTables_sub t ht, rfl⟩))
  have htab : TablesAt m0 S invTables := fun t ht ↦ hE.pre.2.2.2.2.1.2.2.1 t (invTables_sub t ht)
  have hfr : recFrame = 7816 := rfl
  refine spec_step hinv hpc ⟨(hk.rtPre H (by omega) hn).1, hN, (hk.rule H (by decide) (by omega)).1, (Ro.sub hsub).tablesAt H hk (by omega) hn htab⟩ hr fun st' hpc' hsp' hq hr' ↦ ?_
  obtain ⟨hsv, hax, hso, hdf⟩ := hq
  have hx := hM.wrote H hA hn hsp' (hdf.trans hk.df) hsv.2 (W := fun _ ↦ False) (L' := []) (hso.mono fun _ h ↦ .inr h) (fun _ h ↦ h.elim) (fun _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim) fun _ _ h ↦ h.elim
  rw [List.append_nil] at hx
  exact cont st' hx hpc' hsv.1 hax hr'

end

#guard_axioms inv_mid

end

end ProverAsm.Whir.Rec.Weights
