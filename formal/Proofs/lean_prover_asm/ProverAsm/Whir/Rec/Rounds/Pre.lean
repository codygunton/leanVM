module

public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Whir.Rec.Kit.Entry
public import ProverX64V3Clmul.Whir.Rounds.Contract
public import ProverX64V3Clmul.Whir.FoldLsbFn.Contract
import ProverAsm.Whir.Rec.OpenLater.Pre
import ProverAsm.Heavy

/-!
# The rounds of a level: what the folds ask

- `fr_lent`, `buf_lent`: a range of the frame and a held block may be lent to a callee.
- `env_of`: the common part of the preconditions of `round_msg_lsb` and `fold_and_msg_lsb` at a call in the body.
- `round_pre`, `fold_pre`, `lsb_pre`: the preconditions of the three functions.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Statement.Whir.X64 (recTables calleeTables whirVtables)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open ProverX64V3Clmul.Whir.Rounds (Env RoundPre FoldPre roundTables foldTables roundVtables foldVtables roundRo)
open ProverX64V3Clmul.Whir.FoldLsbFn (FoldLsbPre)

set_option linter.unusedSectionVars false

public section

theorem roundTables_ok : (∀ t ∈ roundTables, t ∈ recTables ++ calleeTables) ∧ ∀ t ∈ roundTables, 0 < t.2.length := by decide +kernel
theorem foldTables_ok : (∀ t ∈ foldTables, t ∈ recTables ++ calleeTables) ∧ ∀ t ∈ foldTables, 0 < t.2.length := by decide +kernel
theorem lsbTables_ok : (∀ t ∈ ProverX64V3Clmul.Whir.FoldLsbFn.tables, t ∈ recTables ++ calleeTables) ∧ (∀ t ∈ ProverX64V3Clmul.Whir.FoldLsbFn.tables, 0 < t.2.length) ∧
    ∀ t ∈ ProverX64V3Clmul.Whir.FoldLsbFn.tables, tableAlign t.1 % t.2.length = 0 := by decide +kernel
theorem roundVt_ok : ∀ v ∈ roundVtables, v ∈ whirVtables := by decide +kernel
theorem foldVt_ok : ∀ v ∈ foldVtables, v ∈ whirVtables := by decide +kernel
theorem lsbVt_ok : ∀ v ∈ ProverX64V3Clmul.Whir.FoldLsbFn.vtables, v ∈ whirVtables := by decide +kernel

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

section
variable {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0)
  (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S)
include H h hSr

/-- **A range of the frame below the pushed registers** may be lent, and is data memory. -/
theorem fr_lent {o n : Nat} (ho : o + n ≤ recFrame - 48) : NoWrap (fr m0 o) n ∧ ∀ x, InRange (fr m0 o) n x → Mine S ps own m0 x ∧ ¬ scratchRet m Sr x ∧ scratchRet m0 S x := by
  have hfr0 : recFrame = 7816 := rfl
  have hr1 := H.rsp
  have hrm : (rspOf m).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [h.rsp, H.sub (by omega)]
  have hbase : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (recFrame + 8) - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hrm]
  have e : (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have hw : NoWrap (fr m0 o) n := by unfold NoWrap; rw [e]; omega
  refine ⟨hw, fun x hx ↦ ?_⟩
  rw [inRange_iff hw, e] at hx
  refine ⟨.inl ⟨H.stk.mpr (by omega), fun hp ↦ ?_⟩, fun hx' ↦ ?_, H.stkR.mpr (by omega)⟩
  · have := (H.pushes (by omega)).mp hp
    omega
  · unfold scratchRet at hx'
    rw [inRange_iff (by rw [hbase]; omega), hbase] at hx'
    omega

/-- **A part of a held block** from its start may be lent. -/
theorem buf_lent {r : BitVec 64 × Nat} (hr : ∃ n, r.2 ≤ n ∧ (r.1, n) ∈ own) : NoWrap r.1 r.2 ∧ ∀ x, InRange r.1 r.2 x → Mine S ps own m0 x ∧ ¬ scratchRet m Sr x ∧ ¬ scratchRet m0 S x := by
  obtain ⟨n, hn, hr⟩ := hr
  have hl := h.la.2.2 _ (h.own.live _ hr)
  have hin : ∀ x, InRange r.1 r.2 x → InRange r.1 n x := fun x hx ↦ Nat.lt_of_lt_of_le hx hn
  refine ⟨by have := hl.2.1; unfold NoWrap at this ⊢; simp only at this; omega, fun x hx ↦ ⟨.inr (.inr ⟨_, hr, hin x hx⟩), fun hx' ↦ h.own_stk H hr (hin x hx) (stk_ret H (h.callee_ret H (by omega) hSr hx')), h.own_stk H hr (hin x hx)⟩⟩

end

/-- **The common part** of the preconditions. The first region is the result, in the frame. -/
theorem env_of (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 16) ≤ S)
    {ts : List (Label × List UInt8)} (hts : ∀ t ∈ ts, t ∈ recTables ++ calleeTables) (htp : ∀ t ∈ ts, 0 < t.2.length) {vs : List (Label × Label)} (hvs : ∀ v ∈ vs, v ∈ whirVtables)
    {o n : Nat} (ho : o + n ≤ recFrame - 48) {rs : List (BitVec 64 × Nat)} (hlent : Lent S Sr a.ps own m0 m ((fr m0 o, n) :: rs)) (hpos : ∀ r ∈ (fr m0 o, n) :: rs, 0 < r.2)
    (hpair : ((fr m0 o, n) :: rs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) :
    Env rt Sr σ' T pool wp cell { sc with lines := lines' } ts vs ((fr m0 o, n) :: rs) m := by
  have H := home_of hE hI htb
  have R0 := ro_of hE hI
  have hfr0 : recFrame = 7816 := rfl
  have hS : 48 ≤ S := by omega
  have hSf : Sr + (recFrame + 8) ≤ S := by omega
  have h8 : 8 ≤ recFrame + 8 := by omega
  have R := R0.sub (ts' := tableRegions ts) fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, hts t ht, rfl⟩))
  have roSub : ∀ r ∈ roundRo vs, r ∈ readOnly := fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ (by
    unfold roundRo at hr
    unfold recRo
    rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr.elim .inl (fun h ↦ .inr (.inr h))
    · refine List.mem_append_right _ ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hvs w hw))), rfl⟩, rfl⟩))
  have RO := R0.sub roSub
  have idx1 : (addrOf inTaskTlsIndexLabel, 16) ∈ roundRo vs := List.mem_append_left _ List.mem_cons_self
  have idx2 : (addrOf workerIdTlsIndexLabel, 16) ∈ roundRo vs := List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-, -, -, -, ⟨hpf, -, htab, -, -, -, hvt, hix1, hix2, -, -⟩, -⟩ := hE.pre
  obtain ⟨-, -, -, -, -, -, hwx, -, -, -, -⟩ := hE.jobs
  have hix : TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel) := ⟨hix1, (RO.off _ idx1).1.1, hix2⟩
  have hitd : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ hI.inTaskOff (.inl hx)
  have hit := h.task_now H hitd h8 hSf
  have hfl := fr_lent H h hSf ho
  have vsub : ∀ r ∈ vtableRegions (dispatchVtables vs), r ∈ roundRo vs := fun r hr ↦ List.mem_append_right _ hr
  have zero : ∀ r ∈ (fr m0 o, n) :: rs, r.2 ≠ 0 := fun r hr ↦ Nat.ne_of_gt (hpos r hr)
  exact
    { rt := h.rtPre H h8 hSf
      rule := h.rule H (by decide) (by omega)
      ready := h.ready
      tables := R.tablesAt H h h8 hSf fun t ht ↦ htab t (hts t ht)
      vtables := (RO.sub vsub).vtablesAt H h fun v hv ↦ hvt v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hvs v hv))))
      rodata := fun r hr ↦ (List.mem_append.mp hr).elim (R.rodataSafe H h r) (h.panicSafe H r)
      apart := hlent.regionsRo H h hS h8 hSf (fun r hr h0 ↦ absurd h0 (zero r hr)) hpair R (fun t ht ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact htp u hu) fun r hr h0 ↦ absurd h0 (zero r hr)
      scratches := hlent.scratchPre H h hS R
      panic := hlent.panicFree H h hS h8 hSf hpf.1.1 R
      shared := hlent.sharedApart H h hS h8 hSf R
      dispatch := (R0.sub (ts' := vtableRegions (dispatchVtables vs) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) fun r hr ↦ roSub r ((List.mem_append.mp hr).elim (vsub r) fun hr ↦ by
          obtain rfl := List.mem_singleton.mp hr
          exact idx1)).inlineDispatch H h h8 hSf htb hix
      bytes := fun x hx ↦ by
        have hcell : Scratches.tbs { sc with lines := lines' } 0 + addrOf workerIdDtpoffLabel = cell := h.ready.1.2.2.2.2.1.symm
        have hw48 : ∀ x, InRegions (((fr m0 o, n) :: rs).take 1) x → scratchRet m0 S x ∧ x ≠ tb + addrOf inTaskDtpoffLabel := fun x ⟨r, hr, hx⟩ ↦ by
          obtain rfl := List.mem_singleton.mp hr
          have := hfl.2 x hx
          exact ⟨this.2.2, (h.mine H hS this.1).2.2.2.2⟩
        rw [hcell]
        rcases hx with hx | hx
        · have hx : x = tb + addrOf inTaskDtpoffLabel := by rw [hx]; show sc.tbs 0 + _ = _; rw [htb]
          subst hx
          exact ⟨hit.1, hit.2.1, hI.inTaskGot, hit.2.2.1, hit.2.2.2.1, fun hx ↦ (hw48 _ hx).2 rfl, hit.2.2.2.2⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := RO.now H h hx
          refine ⟨h2, h3, fun l hl i hi hin ↦ ?_, fun hx' ↦ h6 (stk_ret H (h.callee_ret H h8 hSf hx')), h4, fun hx' ↦ h6 (hw48 x hx').1, h5⟩
          obtain ⟨r, hr, hq⟩ := hx
          exact (RO.off r hr).2 l hl i hi (eq_one hin ▸ hq)
      inTask := fun hx ↦ by
        have e : Scratches.tbs { sc with lines := lines' } 0 + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := by show sc.tbs 0 + _ = _; rw [htb]
        rw [e] at hx
        obtain ⟨r, hr, hin⟩ := hx
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact (hlent.now H h hS ⟨r, hr, hin⟩).2.2.2.2.1 rfl
          · exact (R.free _ ⟨r, hr, hin⟩).2.2.2 rfl
        · exact (RO.free _ ⟨r, hr, hin⟩).2.2.2 rfl
      inTaskRo := fun _ ↦ by
        show ¬ ThreadRo (sc.tbs 0 + _)
        rw [htb]
        exact hI.inTaskRo
      index := ⟨RO.tlsIndexAt H h idx1 hix, RO.tlsIndexAt H h idx2 hwx⟩ }

section
variable (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
  (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 16) ≤ S)
include hE hI htb h hSr

/-- The regions of a call: a range of the frame for the result, held blocks, and maybe one more range of the frame. -/
theorem regions_of {o n : Nat} (ho : o + n ≤ recFrame - 48) (hn : 0 < n) {bs : List (BitVec 64 × Nat)} (hb : ∀ b ∈ bs, 0 < b.2 ∧ ∃ n, b.2 ≤ n ∧ (b.1, n) ∈ own) (hnd : (bs.map (·.1)).Nodup) {xs : List (Nat × Nat)}
    (hx : ∀ x ∈ xs, x.1 + x.2 ≤ recFrame - 48 ∧ 0 < x.2 ∧ (o + n ≤ x.1 ∨ x.1 + x.2 ≤ o)) (hxp : xs.Pairwise fun x y ↦ x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) :
    Lent S Sr a.ps own m0 m ((fr m0 o, n) :: (bs ++ xs.map fun x ↦ (fr m0 x.1, x.2))) ∧ (∀ r ∈ (fr m0 o, n) :: (bs ++ xs.map fun x ↦ (fr m0 x.1, x.2)), 0 < r.2) ∧
      ((fr m0 o, n) :: (bs ++ xs.map fun x ↦ (fr m0 x.1, x.2))).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have H := home_of hE hI htb
  have hfr0 : recFrame = 7816 := rfl
  have hSf : Sr + (recFrame + 8) ≤ S := by omega
  have hr1 := H.rsp
  have fl : ∀ {o n : Nat}, o + n ≤ recFrame - 48 → _ := fun {o n} ho ↦ fr_lent H h hSf (o := o) (n := n) ho
  have fnat : ∀ {o : Nat}, o ≤ recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun ho ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have ff : ∀ {o n o' n' : Nat}, o ≤ recFrame → o' ≤ recFrame → (o + n ≤ o' ∨ o' + n' ≤ o) → Apart (fr m0 o) n (fr m0 o') n' := fun h1 h2 h3 ↦ by
    unfold Apart
    rw [fnat h1, fnat h2]
    omega
  have fb : ∀ {o n : Nat}, o + n ≤ recFrame - 48 → 0 < n → ∀ b ∈ bs, Apart (fr m0 o) n b.1 b.2 := fun {o n} ho hn b hb' ↦ by
    have hl := buf_lent H h hSf (hb b hb').2
    exact Fragment.apart_of_disjoint hn (hb b hb').1 (fl ho).1 hl.1 fun q h1 h2 ↦ (hl.2 q h2).2.2 ((fl ho).2 q h1).2.2
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨?_, ?_, fun b hb' r hr ↦ ?_⟩⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨(fl ho).1, fun q hq ↦ ⟨((fl ho).2 q hq).1, ((fl ho).2 q hq).2.1⟩⟩
    · rcases List.mem_append.mp hr with hr | hr
      · have hl := buf_lent H h hSf (hb r hr).2
        exact ⟨hl.1, fun q hq ↦ ⟨(hl.2 q hq).1, (hl.2 q hq).2.1⟩⟩
      · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hr
        have := fl (hx x hx').1
        exact ⟨this.1, fun q hq ↦ ⟨(this.2 q hq).1, (this.2 q hq).2.1⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hn
    · rcases List.mem_append.mp hr with hr | hr
      · exact (hb r hr).1
      · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hr
        exact (hx x hx').2.1
  · rcases List.mem_append.mp hr with hr | hr
    · exact fb ho hn r hr
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hr
      have := hx x hx'
      exact ff (by omega) (by omega) this.2.2
  · refine List.Pairwise.imp_of_mem (fun {b b'} h1 h2 hne ↦ ?_) (List.pairwise_map.mp hnd)
    obtain ⟨-, n, k1, k2⟩ := hb b h1
    obtain ⟨-, n', k3, k4⟩ := hb b' h2
    exact Apart.sub (own_apart (b := (b.1, n)) (b' := (b'.1, n')) h.own k2 k4 fun he ↦ hne (Prod.mk.inj he).1) k1 k3
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} h1 h2 hne ↦ ?_) hxp)
    have := hx x h1
    have := hx y h2
    exact ff (by omega) (by omega) hne
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hr
    exact (fb (hx x hx').1 (hx x hx').2.1 b hb').symm

/-- **The precondition of `round_msg_lsb`.** -/
theorem round_pre {f b : List E} {pf pb : BitVec 64} (hdi : reg m .rdi = fr m0 1168) (hsi : reg m .rsi = pf) (hdx : (reg m .rdx).toNat = f.length) (hcx : reg m .rcx = pb) (h8 : (reg m .r8).toNat = f.length)
    (hl : b.length = f.length) (h0 : 0 < f.length) (h2 : f.length % 2 = 0) (hf : EsAt m.dmem pf f) (hb : EsAt m.dmem pb b) (hof : ∃ n, 24 * f.length ≤ n ∧ (pf, n) ∈ own) (hob : ∃ n, 24 * f.length ≤ n ∧ (pb, n) ∈ own)
    (hne : pf ≠ pb) : RoundPre rt Sr σ' T pool wp cell { sc with lines := lines' } f b m := by
  have H := home_of hE hI htb
  have hx := regions_of hE hI htb h hSr (o := 1168) (n := 48) (by decide) (by decide) (bs := [(pf, 24 * f.length), (pb, 24 * f.length)]) (fun b hb ↦ by
    have h24 : 0 < 24 * f.length := by omega
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨h24, hof⟩
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨h24, hob⟩) (by simpa using hne) (xs := []) (by simp) .nil
  refine ⟨?_, ⟨hdx, h8, hl⟩, ⟨h0, h2⟩, hsi ▸ hf, hcx ▸ hb, fun i hi ↦ ?_⟩
  · rw [hdi, hsi, hcx]
    exact env_of hE hI htb h hSr roundTables_ok.1 roundTables_ok.2 roundVt_ok (by decide) hx.1 hx.2.1 hx.2.2
  · rw [hdi]
    exact h.stk_map H (((fr_lent H h (by omega) (o := 1168) (n := 48) (by decide)).2 _ (inRange_lt' hi)).2.2)

/-- **The precondition of `fold_and_msg_lsb`**, the challenge at `o`. -/
theorem fold_pre {f b : List E} {r : E} {pf pb : BitVec 64} {o : Nat} (hdi : reg m .rdi = fr m0 3136) (hsi : reg m .rsi = pf) (hdx : (reg m .rdx).toNat = f.length) (hcx : reg m .rcx = pb) (h8 : (reg m .r8).toNat = f.length)
    (h9 : reg m .r9 = fr m0 o) (hl : b.length = f.length) (h2 : ∃ k, f.length = 2 ^ (k + 1)) (hf : EsAt m.dmem pf f) (hb : EsAt m.dmem pb b) (hr : EsAt m.dmem (fr m0 o) [r])
    (hof : ∃ n, 24 * f.length ≤ n ∧ (pf, n) ∈ own) (hob : ∃ n, 24 * f.length ≤ n ∧ (pb, n) ∈ own) (hne : pf ≠ pb) (ho : o + 24 ≤ 3136 := by decide) : FoldPre rt Sr σ' T pool wp cell { sc with lines := lines' } f b r m := by
  have H := home_of hE hI htb
  have h0 : 0 < f.length := by obtain ⟨k, h2⟩ := h2; rw [h2]; exact Nat.two_pow_pos _
  have hx := regions_of hE hI htb h hSr (o := 3136) (n := 96) (by decide) (by decide) (bs := [(pf, 24 * f.length), (pb, 24 * f.length)]) (fun b hb ↦ by
    have h24 : 0 < 24 * f.length := by omega
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨h24, hof⟩
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨h24, hob⟩) (by simpa using hne) (xs := [(o, 24)])
    (fun x hx ↦ List.mem_singleton.mp hx ▸ ⟨by show o + 24 ≤ 7816 - 48; omega, by show 0 < 24; omega, .inr ho⟩) (List.pairwise_singleton _ _)
  refine ⟨?_, ⟨hdx, h8, hl⟩, h2, hsi ▸ hf, hcx ▸ hb, h9 ▸ hr, fun i hi ↦ ?_⟩
  · rw [hdi, hsi, hcx, h9]
    exact env_of hE hI htb h hSr foldTables_ok.1 foldTables_ok.2 foldVt_ok (by decide) hx.1 hx.2.1 hx.2.2
  · rw [hdi]
    exact h.stk_map H (((fr_lent H h (by omega) (o := 3136) (n := 96) (by decide)).2 _ (inRange_lt' hi)).2.2)

end

end

end ProverAsm.Whir.Rec.Rounds
