module

public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# A kit dispatch whose inline path has no test of the task count

Lane B's kit (`ProverX64V3Clmul.DispKit`) takes a site's inline path with a test of the task count, true with no task
(`DispSite.cI`, `InlCode`). The memory image's dispatch (D4) calls the job's closure on its inline path with no such
test: it reaches the dispatch only with a memory of at least a block of cells, so with at least one task. This module
gives the kit's dispatch for such a site, from the kit's own steps:

- `inlOkN`, `InlCodeN`: the inline path's leaves, each the trampoline's call on `[0, n)` (`inlOk`'s second case);
- `inl_stepN`: from the inline path's head to the trampoline's entry, with a positive count (`inl_step`'s second
  case);
- `inl_doneN`: from the inline path's head, under the trampoline's contract, to a stop or the dispatch's end
  (`inl_done`'s first case);
- `disp_specN`: from the head, under `drain`'s and the trampoline's contracts, to a stop or the dispatch's end
  (`disp_specKIn` with `InlCodeN` and a positive count for `InlCode` and `Val` with no task).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load apart_of_not_inRange)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The inline path's leaves, with no test**: each the trampoline's call on `[0, n)` (RDI the environment, RSI
`0`, RDX the count `nC`), returning to `tback`, the return address pushed at region `0`'s `8`, `callRegs` and `tr`
kept. -/
def inlOkN (K : DispSite) (tr : List (Reg64 × DVal)) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦
    decide (lf.stop = .call K.tramp K.tback) &&
      decide (lf.S.reg .rdi = some (.ptr 0 K.data)) && decide (lf.S.reg .rsi = some (.lit 0)) &&
      decide (lf.S.reg .rdx = some K.nC) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      decide (lf.S.mem = [⟨0, 8, 8, .retAddr⟩]) && writesIn [0] lf.S &&
      keepsAll lf.S (K.callRegs.map Prod.fst ++ tr.map Prod.fst)

/-- **A site's inline path with no test, and the clear**: `InlCode` but the inline path's leaves `inlOkN` and no
clear from `K.clear`. -/
structure InlCodeN (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) where
  jt : List (Nat × Nat)
  cuts : List Nat
  cutsT : List Nat := cuts
  tr : List (Reg64 × DVal)
  itR : List Reg64
  lvI : List Leaf
  wI : run code jt cuts K.inl (inlS K.fsz) = some lvI
  okI : inlOkN K tr lvI = true
  lvT : List Leaf
  wT : run code jt cutsT K.tback (clrS K itR) = some lvT
  okT : clrOk K tr lvT = true
  okItR : itROk K tr itR = true
  okRs : rsOk K tr rs = true
  okSv : savedOk tr = true
  okLR : K.lockRegs = [] := by rfl

end

section
variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat} {sh : MachineState}

/-- **The inline path with no test**: from its head, a positive count, to the trampoline's entry on `[0, n)`, `tr`
kept. -/
theorem inl_stepN (hp : Placed code k) (hh : AtHeadK K k c σc lines n sh) (hn0 : 0 < n)
    (hsl : slotsOk K = true) (hhs : hslotsOk K = true) (hn : nOk K rs = true)
    (hcr : rsOk K K.callRegs rs = true) {tr : List (Reg64 × DVal)} (htr : rsOk K tr rs = true)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts K.inl (inlS K.fsz) = some lv) (hok : inlOkN K tr lv = true) {st : MachineState}
    (h : AtInl K k c rs sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦
      AtTramp K k c n sh.data st' ∧ ∀ r ∈ tr, reg st'.data r.1 = r.2.eval c sh.data) st := by
  have hI := hh.inv
  have hf := hI.fr
  have := hf.top; have := hf.f16
  have hkd : ∀ q, K.Stk c q → (st.data.dmem.get? q).isSome := fun q hq ↦
    h.keep.kept _ (hI.stkMapped q hq)
  let env : Env := Env.ofMachine st.data [(c.base, K.fsz)] (fun _ ↦ 0)
    (Host.addrOf (k + K.tback)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hkd _ (hf.frame_stack hi), hf.frame_nw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env (inlS K.fsz) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = c.base + BitVec.ofInt 64 16
    exact h.rsp, trivial⟩ trivial trivial trivial
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  simp only [nOk, Bool.and_eq_true, List.all_eq_true] at hn
  have hnS : K.nC.eval env = BitVec.ofNat 64 n :=
    (headSym_eval hI hsl hn.1 h.keep h.regs (fun _ ↦ rfl) (Env.base_eq hb0) rfl).trans hh.cnt
  have hcv := rs_val hcr hh.it h.regs
  have htv := rs_val htr hh.it h.regs
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) h.pc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm', -, hpc'⟩ := h'
  have hl := List.all_eq_true.mp hok lf hlf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨hst, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hmem⟩, hwi⟩, hkeep⟩ := hl
  rw [hst] at hpc'
  obtain ⟨hpc1, hret1⟩ := hpc'
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.base 16) := fun q hq ↦ by
    by_cases hin : InRange c.base K.fsz q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hm'.mem 0 c.base K.fsz hb0 j hj
      unfold memByte at this
      rw [hmem] at this
      have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (inRange_of_lt _ (by omega))
      simp only [findWrite, true_and, hj16, ite_false] at this
      exact this
    · exact get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
  have hret := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm'.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by have := hf.f16; omega)
      (wroteAt_get (by rw [hmem]; decide)))
  have kp : ∀ r ∈ K.callRegs.map Prod.fst ++ tr.map Prod.fst, reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
  refine .done _ ⟨⟨hpc1, (hm'.regs .rsp _ hsp).trans (by
      show c.base + BitVec.ofInt 64 8 = c.base + 8#64; rfl),
    hret, hret1, (hm'.regs .rdi _ hdi).trans (by
      show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
      rw [BitVec.ofInt_natCast]), (hm'.regs .rsi _ hsi).trans rfl,
    (hm'.regs .rdx _ hdx).trans hnS, hn0, hm'.df.trans h.df,
    h.keep.of_low hI hsl (fun s hs' ↦ of_decide_eq_true (List.all_eq_true.mp hhs s hs'))
      (hm'.kept_ro hwf) hs,
    fun q hT hq ↦ (hs q fun h16 ↦ hI.stackX q ((hI.fr.frame_stk (low_frame hI.fr h16)))
      (.inl (.inl ⟨hT, hq⟩))).trans (h.pool q hT hq),
    fun r hr ↦ (kp r.1 (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (hcv r hr)⟩,
    fun r hr ↦ (kp r.1 (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (htv r hr)⟩

/-- **The inline path with no test**: from its head, a positive count, under the trampoline's contract with its
stops in `Stp`, to a stop in `Stp` or the dispatch's end. -/
theorem inl_doneN {Stp : MachineState → Prop} (D : DispCode code K) (I : InlCodeN code K D.rs)
    (hp : Placed code k) (hh : AtHeadK K k c σc lines n sh) (hn0 : 0 < n)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {Si : Nat}
    (hSi : Si + 8 ≤ c.S)
    (htr : CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val))
    (hpre : ∀ st', AtTramp K k c n sh.data st' → PreI σc lines st'.data) {st : MachineState}
    (h : AtInl K k c D.rs sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') st := by
  have hI := hh.inv
  have hsl := D.okSl
  have hf := hI.fr
  have hrs : rsOk K K.callRegs D.rs = true := List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp D.okCR r hr
    simp only [Bool.and_eq_true] at this
    have h2 := this.2
    revert h2
    cases r.2.headSym K with
    | some s => exact id
    | none =>
      intro h2
      have h3 : (decide (r.2 = DVal.lock) && regIn K.lockRegs r.1) = true := h2
      rw [I.okLR] at h3
      simp [regIn] at h3
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8; have := hf.al
  have hS0 : ∀ q, K.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hhs : ∀ s ∈ K.hslots, s ∈ K.slots := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp D.okHs s hs)
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp hsl s hs)
  have hfrIt : ∀ {o : Nat}, o < K.fsz → c.base + BitVec.ofNat 64 o ≠ c.X.it := fun ho e ↦
    hS0 _ (hI.fr.frame_stack ho) (shared_it e)
  have hstat : ∀ {d : DataMem} {sl : List (Nat × Nat × DVal)}, PubKeep K c sl sh.data d →
      ∀ {q : BitVec 64}, 2 ≤ c.X.T → ProverX64V3Clmul.Runtime.Statics q →
        d.get? q = sh.data.dmem.get? q := fun hk _ hT hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hk.shared hI a b e
  refine Eventually.bind (inl_stepN hp hh hn0 hsl D.okHs D.okN hrs I.okRs I.wI I.okI h) fun s1 h1 ↦ ?_
  obtain ⟨ht, htr1⟩ := h1
  have hPre := hpre s1 ht
  obtain ⟨dm, pcm⟩ := s1
  have hpc0 : pcm = Kraken.label! K.tramp := ht.pc
  subst hpc0
  have hkm : Kept sh.data.dmem dm.dmem := ht.keep.kept
  have hcell : WordAt dm.dmem c.X.cell 8 c.X.w0 := hI.pub.cellW.of_agree fun i hi ↦ by
    have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    exact ht.keep.shared hI (.inr (.inr (.inr hin)))
      (fun hm ↦ (hI.pool hm.1).cellApart i hi hm.2) fun he' ↦ hI.pub.itCell (he' ▸ hin)
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine Eventually.bind (htr dm ⟨ht.rdi, ht.rsi, ht.rdx, ht.pos,
    stackOk_of hf ht.rsp hSi (fun q hq ↦ hkm q (hI.stkMapped q hq)),
    by rw [ht.rsp, hbase]; omega, ht.df, hcell, hI.pub.w0, hPre⟩)
    fun s2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
  swap
  · exact .done _ (.inl hstop)
  obtain ⟨hsv, hdf2, σ', lines', hst, hso, hval⟩ := hpost
  have hcallS : ∀ q, scratch dm Si q → K.Stk c q := fun q hq ↦
    (callee_low hf ht.rsp hSi hq).elim (fun h ↦ hf.frame_stk (low_frame hf h))
      fun h ↦ (hf.out_stack h).1
  have hfr2 : ∀ {o : Nat}, 16 ≤ o → o < K.fsz →
      s2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = dm.dmem.get? (c.base + BitVec.ofNat 64 o) :=
    fun h16 ho ↦ by
      obtain ⟨f1, f2, f3⟩ := frame_hi hf h16 ho
      exact call_keeps hh hBf hkm hso (fun q hq ↦ callee_low hf ht.rsp hSi hq)
        (fun _ hq ↦ hq.elim) f1 f2 f3
  have hsl2 : ∀ s ∈ K.hslots, WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
      (s.2.2.eval c sh.data).toNat := fun s hs ↦ (ht.keep.slots s hs).of_agree fun i hi ↦ by
    rw [add_add_ofNat]
    have := hsl8 s (hhs s hs)
    exact hfr2 (by omega) (by omega)
  have hff2 : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      s2.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
        sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hf i hi ↦ by
    have hf' := hf
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    rw [hfr2 (by omega) (by omega)]
    exact frame_same hI ht.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
  have hsl2' : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
      (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl2 s hs
  have hregs2 : ∀ r ∈ I.tr, reg s2.data r.1 = r.2.eval c sh.data := fun r hr ↦
    (hsv.1 r.1 (List.all_eq_true.mp I.okSv r hr)).trans (htr1 r hr)
  have hrsp2' : rspOf s2.data = c.base + 16#64 := by
    rw [hrsp2, ht.rsp, BitVec.add_assoc]
    rfl
  refine Eventually.bind (clear_step hp hh I.okItR I.wT I.okT (hpc2.trans ht.retA) hrsp2'
    (fun q hq ↦ hsv.2 q (hkm q hq)) (fun h ↦ itW_of hh h hsl2' hff2) hregs2 hsl2' hff2)
    fun s3 h3 ↦ .done _ (.inr ⟨σ', lines', ?_⟩)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
  have hpa : 2 ≤ c.X.T → (PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
      ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
    fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
      have PP := hI.pool hT
      rcases hq with hq | hq
      · rw [e6 q fun e ↦ PP.itApart (e ▸ hq),
          call_keeps_fixed hh hBf hkm hso hcallS (.inl ⟨hT, hq⟩) (fun h ↦ h)]
        exact ht.pool q hT hq
      · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq),
          call_keeps_fixed hh hBf hkm hso hcallS (.inr (.inr (.inl hq))) (fun h ↦ h)]
        exact hstat ht.keep hT hq
  exact done_of (sh := sh) hkm ht.keep.same ht.keep.frame hst hsv.2 hso
    (fun q hq ↦ callee_low hf ht.rsp hSi hq) (fun _ hq ↦ hq.elim) hval e5 e6 (fun q hq ↦ .inl hq)
    (fun q hq _ ↦ e6 q fun e ↦ hq (.inl e))
    (fun s hs ↦ (hsl2 s hs).of_agree fun i hi ↦ by
      have := hsl8 s (hhs s hs)
      rw [add_add_ofNat]
      exact e6 _ (hfrIt (by omega)))
    e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf2) e4

/-- **A dispatch whose inline path has no test**, with a positive count: from the head, under `drain`'s and the
trampoline's contracts with their stops in `Stp`, to a stop in `Stp` or the dispatch's end. -/
theorem disp_specN (Stp : MachineState → Prop) (D : DispCode code K) (I : InlCodeN code K D.rs)
    (hp : Placed code k) {Sd Si Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S)
    (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw) (hn0 : 0 < n) {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    (hdrain : CallOrStop Stp (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m'))
    (hpreD : ∀ st', AtDrain K k c n Sd sh.data st' → PreD σc lines st'.data)
    (htr : CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val))
    (hpreI : ∀ st', AtTramp K k c n sh.data st' → PreI σc lines st'.data)
    (hh : AtHeadK K k c σc lines n sh) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') sh := by
  refine Eventually.bind (head_step D.H hp hh) fun s1 h1 ↦ ?_
  rcases h1 with hi | hpl
  · exact inl_doneN D I hp hh hn0 hBf hSi htr hpreI hi
  · exact Eventually.bind (pool_drain D hp hh hSd hSw hwake hpl) fun s2 h2 ↦
      pool_done D hp hh hBf hSd hdrain hpreD h2.1 h2.2.1 h2.2.2

end

end

end ProverAsm.Layout.X64.Build
