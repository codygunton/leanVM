module

public import ProverAsm.Whir.Rec.Rounds.Pre
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.OpenLater.Pre
public import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The rounds of a level: what the folds leave

- `disp_after`: the cut after a call that dispatches, writes a range of the frame and hands out new blocks.
- `round_back`, `fold_back`, `lsb_back`: for the three functions.
- `lsb_pre`: the precondition of `fold_lsb`, which takes the thread's `IN_TASK` among its regions.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Statement.Whir.X64 (recTables calleeTables whirVtables)
open ProverAsm.Model.Whir.Recursive (roundMsgLsb foldAndMsgLsb foldLsb)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open ProverX64V3Clmul.Whir.Rounds (RoundPost FoldPost NewVec)
open ProverX64V3Clmul.Whir.FoldLsbFn (FoldLsbPre FoldLsbPost)

set_option linter.unusedSectionVars false

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' lines'' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
  (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) (hsp : rspOf m' = rspOf m + 8#64)
include H hA h hSr hsp

/-- **The cut after a call that dispatches**, with its result in the frame and the new blocks `new`. -/
theorem disp_after (hD : DispatchRt rt σ' σ'' pool wp cell T { sc with lines := lines' } [] lines'' m m') (hSv : SavedOff (RtMem σ' T lines' m.dmem) m m') (hdf : m'.df = false) {o n : Nat}
    (ho : o + n ≤ recFrame - 48) (hso : SameOutside m.dmem m'.dmem fun p ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m p ∨ InRange (fr m0 o) n p) {new : List (BitVec 64 × Nat)}
    (hnew : ∀ b ∈ new, FreshD Sr σ' σ'' T lines' m m' b.1 b.2 ∧ b ∉ ({ sc with lines := lines'' } : Scratches).blocks T) (hnd : new.Nodup) :
    CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines'' (new ++ own) m' ∧ FrSame m0 recFrame (recFrame + 8 + 8) [(o, o + n)] m.dmem m'.dmem ∧
      OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧ (∀ b ∈ new, b ∉ own) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have hfr : recFrame = 7816 := rfl
  have hS : 48 ≤ S := by omega
  have hr1 := H.rsp
  have hl := fr_lent H h hSr ho
  have e : (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := H.slot_nat hA.wrap (F := recFrame) (by omega) (o := o) (by omega)
  have hold : ∀ b ∈ new, b ∉ own := fun b hb hbo ↦ by
    rcases (hnew b hb).1.2.2 with hx | ⟨i, hi, hx⟩
    · exact hx (h.own.live _ hbo)
    · exact h.offLines _ hbo (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hx.symm⟩)
  refine ⟨h.dispatch (old := []) (W := InRange (fr m0 o) n) H (by omega) hSr hD (fun q hq hm ↦ hSv.2 q (fun hx ↦ hq (.inl hx)) hm) (fun _ hb ↦ absurd hb List.not_mem_nil) hso (fun q hq ↦ (hl.2 q hq).1)
    (rsp_ret h.rsp hsp) hdf (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ .inr ⟨(hnew b hb).1.2.1, fun q hq ↦ .inl ?_, (hnew b hb).2⟩) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩)
    (List.nodup_append.mpr ⟨hnd, own_nodup h.own h.la, fun b hb b' hb' he ↦ hold b hb (he ▸ hb')⟩), frSame_disp H hA h hSr hso (fun x hx hq ↦ ⟨(o, o + n), List.mem_singleton.mpr rfl, ?_⟩), fun b hb q hq ↦ ?_,
    hold, hSv.1⟩
  · have := ((hnew b hb).1.1.2.2 _ hq).1
    rw [eq_add_off] at this
    rcases this with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact hx
  · have e' : (fr m0 x).toNat = (rspOf m0).toNat - recFrame + x := H.slot_nat hA.wrap (F := recFrame) (by omega) (o := x) (by omega)
    have hq : InRange (fr m0 o) n (fr m0 x) := hq
    rw [inRange_iff hl.1, e, e'] at hq
    simp only
    omega
  · have hm : Mine S ps own m0 q ∧ ¬ scratchRet m0 S q := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨.inr (.inl hq), fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩⟩
      · exact ⟨.inr (.inr ⟨b, hb, hq⟩), h.own_stk H hb hq⟩
    refine hso q fun hx ↦ hx.elim (mine_disp H h hS hm.1 fun hx ↦ hm.2 (H.stkR.mpr ?_)) fun hx ↦ hm.2 (hl.2 q hx).2.2
    have := (h.callee_stk H hSr).mp hx
    omega

/-- **At the return of `round_msg_lsb`.** -/
theorem round_back {f b : List E} (hdi : reg m .rdi = fr m0 1168) (hp : RoundPost rt Sr σ' T pool wp cell { sc with lines := lines' } f b m m') :
    ∃ σ'' lines'', CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines'' own m' ∧ FrSame m0 recFrame (recFrame + 8 + 8) [(1168, 1216)] m.dmem m'.dmem ∧
      OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧ EsAt m'.dmem (fr m0 1168) [(roundMsgLsb f.toArray b.toArray).u0, (roundMsgLsb f.toArray b.toArray).u2] ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨σ'', lines'', ⟨hD, hSv, hdf, hso⟩, hv⟩ := hp
  rw [hdi] at hso hv
  obtain ⟨h1, h2, h3, -, h5⟩ := disp_after H hA h hSr hsp hD hSv hdf (o := 1168) (n := 48) (by decide) hso (new := []) (fun _ hb ↦ absurd hb List.not_mem_nil) .nil
  exact ⟨σ'', lines'', h1, h2, h3, hv, h5⟩

/-- **At the return of `fold_and_msg_lsb`.** -/
theorem fold_back {f b : List E} {r : E} (hdi : reg m .rdi = fr m0 3136) (hp : FoldPost rt Sr σ' T pool wp cell { sc with lines := lines' } f b r m m') :
    let v := foldAndMsgLsb f.toArray b.toArray r
    ∃ σ'' lines'' pf pb, CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines'' ((pf, 24 * v.1.size) :: (pb, 24 * v.2.1.size) :: own) m' ∧
      FrSame m0 recFrame (recFrame + 8 + 8) [(3136, 3232)] m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧ VecEAt m'.dmem (fr m0 3136) pf v.1.toList ∧
      UsizeAt m'.dmem (fr m0 3136) v.1.size ∧ VecEAt m'.dmem (fr m0 3160) pb v.2.1.toList ∧ UsizeAt m'.dmem (fr m0 3160) v.2.1.size ∧ EsAt m'.dmem (fr m0 3184) [v.2.2.u0, v.2.2.u2] ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  intro v
  obtain ⟨σ'', lines'', pf, pb, ⟨hD, hSv, hdf, hso⟩, ⟨hf1, hf2, hf3, hf4⟩, ⟨hb1, hb2, hb3, hb4⟩, hne, hmsg⟩ := hp
  rw [hdi] at hso hf1 hf2 hb1 hb2 hmsg
  rw [Array.length_toList] at hf2 hf3 hf4 hb2 hb3 hb4
  obtain ⟨h1, h2, h3, -, h5⟩ := disp_after H hA h hSr hsp hD hSv hdf (o := 3136) (n := 96) (by decide) hso (new := [(pf, 24 * v.1.size), (pb, 24 * v.2.1.size)])
    (fun b hb ↦ by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hf3, hf4⟩
      · obtain rfl := List.mem_singleton.mp hb
        exact ⟨hb3, hb4⟩) (by simpa using hne)
  exact ⟨σ'', lines'', pf, pb, h1, h2, h3, hf1, hf2, by rw [fr_off 3136 24]; exact hb1, by rw [fr_off 3136 24]; exact hb2, by rw [fr_off 3136 48]; exact hmsg, h5⟩

/-- **At the return of `fold_lsb`**, its result at `o`. -/
theorem lsb_back {xs : List E} {r : E} {o : Nat} (ho : o + 24 ≤ recFrame - 48) (hdi : reg m .rdi = fr m0 o) (hl : 0 < xs.length / 2)
    (hp : FoldLsbPost rt Sr σ' T pool wp cell { sc with lines := lines' } xs r m m') :
    ∃ σ'' lines'' ptr, CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines'' ((ptr, 24 * (xs.length / 2)) :: own) m' ∧ (ptr, 24 * (xs.length / 2)) ∉ own ∧
      FrSame m0 recFrame (recFrame + 8 + 8) [(o, o + 24)] m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧ VecEAt m'.dmem (fr m0 o) ptr (foldLsb xs.toArray r).toList ∧
      UsizeAt m'.dmem (fr m0 o) (xs.length / 2) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨σ'', lines'', ptr, hD, hSv, hdf, hso, hv, hu, hf⟩ := hp
  rw [hdi] at hso hv hu
  obtain ⟨hf1, hf2⟩ := hf hl
  obtain ⟨h1, h2, h3, h4, h5⟩ := disp_after H hA h hSr hsp hD hSv hdf (o := o) (n := 24) ho hso (new := [(ptr, 24 * (xs.length / 2))])
    (fun b hb ↦ by
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨hf1, hf2⟩) (List.nodup_singleton _)
  exact ⟨σ'', lines'', ptr, h1, h4 _ (List.mem_singleton_self _), h2, h3, hv, hu, h5⟩

end

/-- **The precondition of `fold_lsb`**, its result at `o`, the challenge at 3136. -/
theorem lsb_pre {a : RecArgs} {W : Array E} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 16) ≤ S) {xs : List E} {r : E} {o : Nat} {p : BitVec 64}
    (ho : o + 24 ≤ 3136) (hdi : reg m .rdi = fr m0 o) (hsi : reg m .rsi = p) (hdx : (reg m .rdx).toNat = xs.length) (hcx : reg m .rcx = fr m0 3136) (hx : EsAt m.dmem p xs)
    (hr : BytesAt m.dmem (fr m0 3136) r.toBytes) (h0 : 0 < xs.length) (hox : ∃ n, 24 * xs.length ≤ n ∧ (p, n) ∈ own) : FoldLsbPre rt Sr σ' T pool wp cell { sc with lines := lines' } xs r m := by
  have hfr0 : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have R0 := ro_of hE hI
  have hS : 48 ≤ S := by omega
  have hSf : Sr + (recFrame + 8) ≤ S := by omega
  have h8 : 8 ≤ recFrame + 8 := by omega
  obtain ⟨hlent, hpos, hpair⟩ := regions_of hE hI htb h hSr (o := o) (n := 24) (by omega) (by decide) (bs := [(p, 24 * xs.length)]) (fun b hb ↦ List.mem_singleton.mp hb ▸ ⟨by show 0 < 24 * xs.length; omega, hox⟩) (List.nodup_singleton _) (xs := [(3136, 24)])
    (fun x hx ↦ List.mem_singleton.mp hx ▸ ⟨by decide, by decide, .inl ho⟩) (List.pairwise_singleton _ _)
  set rs := (fr m0 o, 24) :: ([(p, 24 * xs.length)] ++ [(3136, 24)].map fun x ↦ (fr m0 x.1, x.2)) with hrs
  set t := tb + addrOf inTaskDtpoffLabel with ht
  have hrw : ProverX64V3Clmul.Whir.FoldLsbFn.rw xs { sc with lines := lines' } m = rs ++ [(t, 1)] := by
    unfold ProverX64V3Clmul.Whir.FoldLsbFn.rw
    rw [hdi, hsi, hcx, show Scratches.tbs { sc with lines := lines' } 0 = tb from htb]
    rfl
  have roSub : ∀ r ∈ ProverX64V3Clmul.Whir.FoldLsbFn.ro, r ∈ readOnly := fun r hr ↦ by
    unfold ProverX64V3Clmul.Whir.FoldLsbFn.ro at hr
    unfold readOnly recRo
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, lsbTables_ok.1 t ht, rfl⟩))
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (lsbVt_ok w hw))), rfl⟩, rfl⟩)))
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
      obtain rfl := List.mem_singleton.mp hr
      exact List.mem_cons_self
  have R := R0.sub roSub
  have roPos : ∀ t ∈ ProverX64V3Clmul.Whir.FoldLsbFn.ro, 0 < t.2 := fun r hr ↦ by
    unfold ProverX64V3Clmul.Whir.FoldLsbFn.ro at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact lsbTables_ok.2.1 t ht
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact Nat.succ_pos _
    · obtain rfl := List.mem_singleton.mp hr
      exact Nat.succ_pos 15
  have Rt := R.sub (ts' := tableRegions ProverX64V3Clmul.Whir.FoldLsbFn.tables) fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have Rv := R.sub (ts' := vtableRegions (dispatchVtables ProverX64V3Clmul.Whir.FoldLsbFn.vtables)) fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have idx1 : (addrOf inTaskTlsIndexLabel, 16) ∈ ProverX64V3Clmul.Whir.FoldLsbFn.ro := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨-, -, -, -, ⟨hpf, -, htab, -, -, -, hvt, hix1, hix2, -, -⟩, -⟩ := hE.pre
  have hix : TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel) := ⟨hix1, (R.off _ idx1).1.1, hix2⟩
  have hitd : ¬ DispatchReads pool wp T cell m0.dmem t := fun hx ↦ hI.inTaskOff (.inl hx)
  obtain ⟨t1, t2, t3, t4, t5⟩ := h.task_now H hitd h8 hSf
  rw [← ht] at t1 t2 t3 t4 t5
  have tro : ¬ ThreadRo t := hI.inTaskRo
  have hone : ∀ {q}, InRange t 1 q → q = t := fun hq ↦ eq_one hq
  have hw1 : NoWrap t 1 := by unfold NoWrap; have := t.isLt; omega
  have zero : ∀ r ∈ rs, r.2 ≠ 0 := fun r hr ↦ Nat.ne_of_gt (hpos r hr)
  have hap := hlent.regionsRo H h hS h8 hSf (fun r hr h0 ↦ absurd h0 (zero r hr)) hpair R roPos fun r hr h0 ↦ absurd h0 (zero r hr)
  have hsc := hlent.scratchPre H h hS R
  have hpn := hlent.panicFree H h hS h8 hSf hpf.1.1 R
  have hsh := hlent.sharedApart H h hS h8 hSf R
  have split : ∀ {q} {A B : List (BitVec 64 × Nat)}, InRegions (A ++ [(t, 1)] ++ B) q → InRegions (A ++ B) q ∨ q = t := fun {q A B} ⟨r, hr, hin⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact .inl ⟨r, List.mem_append_left _ hr, hin⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact .inr (hone hin)
    · exact .inl ⟨r, List.mem_append_right _ hr, hin⟩
  refine
    { rt := h.rtPre H h8 hSf
      rule := h.rule H (by decide) (by omega)
      ready := h.ready
      x := hsi ▸ hx
      len := hdx
      r := hcx ▸ hr
      result := fun i hi ↦ by rw [hdi]; exact h.stk_map H (((fr_lent H h hSf (o := o) (n := 24) (by omega)).2 _ (inRange_lt' hi)).2.2)
      tables := Rt.tablesAt H h h8 hSf fun t ht ↦ htab t (lsbTables_ok.1 t ht)
      align := fun t ht ↦ ?_
      vtables := Rv.vtablesAt H h fun v hv ↦ hvt v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (lsbVt_ok v hv))))
      index := R.tlsIndexAt H h idx1 hix
      inTask := by rw [show Scratches.tbs { sc with lines := lines' } 0 = tb from htb]; exact h.inTask
      apart := ?_
      scratches := ?_
      panic := ?_
      rodata := fun r hr ↦ (List.mem_append.mp hr).elim (R.rodataSafe H h r) (h.panicSafe H r)
      shared := ?_
      stack := fun q hq ↦ h.scr_stack H h8 hSf hq }
  · exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero (lsbTables_ok.2.2 t ht)).trans (Nat.dvd_of_mod_eq_zero (htab t (lsbTables_ok.1 t ht)).1.2))
  · rw [hrw]
    refine ⟨⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨hap.1.2, List.pairwise_singleton _ _, fun r hr r' hr' ↦ ?_⟩⟩, hap.2.1, fun u hu r hr ↦ ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hap.1.1 r hr
      · obtain rfl := List.mem_singleton.mp hr
        refine ⟨offStack_of H h h8 hSf hw1 (fun q hq ↦ hone hq ▸ t3) fun h0 ↦ absurd h0 (Nat.succ_ne_zero 0), fun i hi ↦ ?_, hI.inTaskGot⟩
        show ¬ σ'.own (t + BitVec.ofNat 64 i)
        rw [hone (inRange_lt' hi)]
        exact t2
    · obtain rfl := List.mem_singleton.mp hr'
      exact Fragment.apart_of_disjoint (hpos r hr) (Nat.succ_pos 0) (hlent r hr).1 hw1 fun q h1 h2 ↦ (hlent.now H h hS ⟨r, hr, h1⟩).2.2.2.2.1 (hone h2)
    · rcases List.mem_append.mp hr with hr | hr
      · exact hap.2.2 u hu r hr
      · obtain rfl := List.mem_singleton.mp hr
        exact Fragment.apart_of_disjoint (roPos u hu) (Nat.succ_pos 0) (R.off u hu).1.1 hw1 fun q h1 h2 ↦ (R.free q ⟨u, hu, h1⟩).2.2.2 (hone h2)
  · rw [hrw]
    exact fun q hq hx ↦ (split hx).elim (hsc q hq) fun e ↦ t4 (e ▸ hq)
  · rw [hrw, List.append_assoc]
    refine ⟨hpn.1, fun q hq hx ↦ (split hx).elim (fun hx ↦ hpn.2 q hq (by rw [List.append_assoc]; exact hx)) fun e ↦ t5 (.inl ?_)⟩
    obtain ⟨r, hr, hin⟩ := hq
    obtain rfl := List.mem_singleton.mp hr
    exact e ▸ .inr (.inr (.inr (.inr hin)))
  · rw [hrw]
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hsh
    refine ⟨p1, p2, p3, fun q hq ↦ ⟨(p4 q hq).1, (p4 q hq).2.1, (p4 q hq).2.2.1, fun hx ↦ ?_⟩, fun hT q hq ↦ ?_, p6⟩
    · rw [← List.append_assoc, ← List.append_assoc] at hx
      rcases split hx with hx | e
      · exact (p4 q hq).2.2.2 (by rw [← List.append_assoc]; exact hx)
      · exact t5 (e ▸ hq)
    · obtain ⟨k1, k2, k3, k4, k5⟩ := p5 hT q hq
      refine ⟨k1, k2, k3, k4, fun r hr hin ↦ ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact k5 r (List.mem_append_left _ hr) hin
        · obtain rfl := List.mem_singleton.mp hr
          exact absurd (hone hin ▸ hq) tro
      · exact hr

end

end ProverAsm.Whir.Rec.Rounds
