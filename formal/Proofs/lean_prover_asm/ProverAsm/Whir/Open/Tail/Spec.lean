module

public import ProverAsm.Whir.Open.Tail.Walks
import all ProverAsm.Whir.Open.Tail.Walks
public import ProverAsm.Whir.Open.Free
public import ProverAsm.Contract.Whir.OpenCut
public import ProverAsm.Whir.Rec.Kit.FrameWalk
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The opening's return (x86-64)

`tail`: from directive 3575 with `AtRecBack` to the return with `OpenReturned`, the result of the recursive prover in AL and its transcript in the `ProverState`. The code frees what `OpenFrees` names. The
stretch allocates nothing and has no other end.
-/

namespace ProverAsm.Whir.Open.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Model.Transcript (ProverState)

set_option Elab.async false

section
variable {m0 : MachineData} {ps : ProverState}

/-- **The transcript** stays where the `ProverState` and its buffers do. -/
theorem transcript_keep {keep : List (BitVec 64 × Nat)} {p : BitVec 64} {m m' : MachineData} (h : TranscriptAt keep p ps m) (hp : ∀ q, InRange p proverStateBytes q → m'.dmem.get? q = m.dmem.get? q)
    (ho : OwnSame keep m.dmem m'.dmem) : TranscriptAt keep p ps m' := by
  obtain ⟨sp, bufs, h1, h2, h3⟩ := h
  exact ⟨sp, bufs, h1, Eqs.proverState (fun i hi ↦ hp _ (inRange_lt' hi)) ho h3 h2, h3⟩

theorem trunc_mod (x : BitVec 64) : (UnOp.trunc.apply .W32 x).toNat % 256 = x.toNat % 256 := by
  show (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat % 256 = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem free_sym : "free" ∈ runtimeSyms := by decide +kernel

theorem ofNat_word {o v : Nat} {m : MachineData} (h : OfrWord m0 o v m) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.2 ▸ wordOf_lt_pow _ _ 8)]

/-- A word that the walk and the call leave. -/
theorem keep_word {L : List (Nat × Nat)} {m m' : MachineData} (h : FrSame m0 openFrame (openFrame + 24) L m.dmem m'.dmem) {o v : Nat} (hc : clear L o = true) (ho : o + 8 ≤ openFrame + 24)
    (hw : OfrWord m0 o v m) : OfrWord m0 o v m' := h.word hc ho hw

theorem eq_zero {x : Nat} (h : (BitVec.ofNat 64 x).toNat = x) {b : Bool} (ht : CmpOp.eq.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 0) = b) : b = decide (x = 0) := by
  rw [← ht]
  show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, h]
  exact Iff.rfl

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k : Nat} {lines' : Nat → BitVec 64 × Nat}
  {own : List (BitVec 64 × Nat)} {ps : ProverState} {al : Nat} {st : MachineState} {R : MachineState → Prop}

/-- The blocks that the call takes. -/
local notation "taken" => a.owned ++ a.psBufs.blocks

/-- The body's state between two steps of this stretch: what the cut keeps, the result in RBX, the transcript. -/
structure Mid (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (own keep : List (BitVec 64 × Nat)) (ps : ProverState) (al : Nat) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m
  sub : ∀ b ∈ keep, b ∈ own
  al : (reg m .rbx).toNat % 256 = al
  transcript : TranscriptAt keep a.ps ps m

/-- The ghosts of this stretch's templates: the GOT slot of `free`, then `vs`. -/
def vals (vs : List (BitVec 64)) : List (BitVec 64) := gotAddr "free" :: vs

variable (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 16) (hg : ∀ i < 16, GotApart (off (off (rspOf m0) 8) i) 1) (hp : Placed code k) (hS : openFrame + 8 ≤ S)
include H hAr hg hp hS

/-- **A walk of this stretch** from a template with the GOT slot and the regions `rs`, each in a held block. At each leaf: no write but of the return address, so the frame and the blocks are the same. -/
theorem walk {A : Cut2} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {i : Nat} {gs : List (Nat × Nat)} {ret : Nat} (hA : A = tmpl i regs words gs ret)
    (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' lines' own st.data) (hrs : A.regions (ghosts m0 openFrame (vals vs)) = frameReg m0 openFrame 16 :: (gotAddr "free", 8) :: rs)
    (hr : ∀ r ∈ rs, ∃ b ∈ own, r.1 = b.1 ∧ r.2 ≤ b.2 ∧ 0 < r.2) (h1 : rs.length ≤ 1) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval (A.envAt k (ghosts m0 openFrame (vals vs)) st.data))
    (hwords : ∀ w ∈ words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (ghosts m0 openFrame (vals vs)) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (ghosts m0 openFrame (vals vs)) st.data)).toNat)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (ghosts m0 openFrame (vals vs)) st.data) k) lv)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (ghosts m0 openFrame (vals vs)) st.data) k st' →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = openFrame + 8 → writesWithin lf.S lim = true → frameLim openFrame lim = true →
        CallKept rt S σ T pool wp tb cell sc f' taken a.ps m0 σ' lines' own st'.data ∧ FrSame m0 openFrame (openFrame + 24) (frOf lim) st.data.dmem st'.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hrs' : ∀ r ∈ (gotAddr "free", 8) :: rs, Seen S m0 16 st.data.dmem r := fun r hr' ↦ by
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact got_seen H hg hk free_sym
    · obtain ⟨b, hb, e, hle, h0⟩ := hr r hr'
      rw [show r = (b.1, r.2) from Prod.ext e rfl]
      exact own_seen H hAr hk hb hle h0
  have hpw : ((gotAddr "free", 8) :: rs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, ?_⟩
    · obtain ⟨b, hb, e, hle, h0⟩ := hr r hr'
      rw [e]
      exact got_own_apart hk free_sym hb hle h0
    · match rs, h1 with
      | [], _ => exact .nil
      | [_], _ => exact List.pairwise_singleton _ _
  have hfm := frameReg_map H hAr hk hS
  subst hA
  refine tmpl_walk (s0 := st) H hAr hS hfm hp hw ⟨rfl, rfl, rfl⟩ hrs hrs' hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) hret (.refl _)
    (allOf_of_forall fun lf hlf st' hl _ ↦ mem_of_allOf cont hlf st' hl fun lim hsp ho hwr hlim ↦ ?_)
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact hk.rsp.trans (body_rsp openFrame)
    · exact hregs p hp'
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · refine ⟨rfl, ?_⟩
      show WordAt _ (gotAddr "free" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact ((got_at hk).1 _ free_sym).1
    · exact hwords w hw'
  · obtain rfl := List.mem_singleton.mp hp'
    rfl
  · have hl' := List.all_eq_true.mp hlim
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hl'
    obtain ⟨h1, h2, h3⟩ := tmpl_leaf H hAr hk (by decide) hS hrs hrs' hpw hl hsp ho hwr fun p hp' ↦ .inl (hl' p hp')
    exact ⟨h1, h2, fun q hq ↦ h3 q hq fun p hp' h0 ↦ absurd (hl' p hp').1 h0⟩

/-- **The last directives**: the caller's registers and the return. -/
theorem leave {keep : List (BitVec 64 × Nat)} (h : Mid rt S σ T pool wp tb cell sc a m0 σ' lines' own keep ps al st.data) (hpc : st.pc = Host.addrOf (k + 3604)) :
    Eventually (step1 Host.exe) (OpenReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  have hF := H.sub (n := openFrame) (by omega)
  have hR := H.rsp
  have push : ∀ x ≤ openFrame, slot m0 openFrame (openFrame - x) = rspOf m0 - BitVec.ofNat 64 x := fun x hx ↦ by
    have hx' := H.sub (n := x) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [slot, toNat_add_ofNat _ _ (by omega), hF, hx']
    omega
  have hw : ∀ {o x : Nat} {r : Reg64}, (r, rspOf m0 - BitVec.ofNat 64 x) ∈ pushed m0 → o = openFrame - x → x ≤ openFrame →
      WordAt st.data.dmem ((frameReg m0 openFrame 16).1 + BitVec.ofNat 64 (o + 8)) 8 (reg m0 r).toNat := fun hm e hx ↦ by
    rw [frame_slot, e, push _ hx]
    exact h.kept.saved _ hm
  -- The return address.
  have hra : Mapped st.data.dmem (rspOf m0) 8 := fun i hi ↦ h.kept.stk_map H (H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, WordAt st.data.dmem (rspOf m0) 8 v.toNat := ⟨word st.data.dmem (rspOf m0), ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun i hi ↦ by
    rw [get?_of_word hra hi]
    unfold NativeRustcX64.Sym.byteOf
    rw [Nat.pow_mul]⟩
  have hret : retOf m0 = Int64.ofBitVec v := by
    rw [← h.kept.ret]
    exact LibcWitness.retOf_word (m := {st.data with regs := m0.regs}) hv
  refine walk (rs := []) (vs := [reg st.data .rbx, reg m0 .rbx, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, reg m0 .rbp, v]) H hAr hg hp hS (A := atR) rfl h.kept rfl (fun _ hr ↦ by cases hr)
    (Nat.zero_le _) wR hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) ⟨trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, hw (o := 18008) (x := 48) (r := .rbx) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hw (o := 18016) (x := 40) (r := .r12) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hw (o := 18024) (x := 32) (r := .r13) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hw (o := 18032) (x := 24) (r := .r14) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hw (o := 18040) (x := 16) (r := .r15) (by simp [pushed]) rfl (by decide)⟩
    · exact ⟨rfl, hw (o := 18048) (x := 8) (r := .rbp) (by simp [pushed]) rfl (by decide)⟩
    · refine ⟨rfl, ?_⟩
      show WordAt _ ((frameReg m0 openFrame 16).1 + BitVec.ofNat 64 (18056 + 8)) 8 v.toNat
      have := push 0 (by decide)
      rw [frame_slot, show (18056 : Nat) = openFrame - 0 from rfl, this, show rspOf m0 - BitVec.ofNat 64 0 = rspOf m0 from BitVec.sub_zero _]
      exact hv
  · have hfm := frameReg_map H hAr h.kept hS
    have hwf : (atR.envAt k (ghosts m0 openFrame (vals [reg st.data .rbx, reg m0 .rbx, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, reg m0 .rbp, v])) st.data).WFRo :=
      tmpl_wf (rs := [(gotAddr "free", 8)]) H hAr hS hfm rfl (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H hg h.kept free_sym) (List.pairwise_singleton _ _)
    have same : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hl.1.sameOutside_within hwf (show writesWithin wR.S0 [] = true by decide +kernel) q fun ⟨_, hp', _⟩ ↦ by cases hp'
    have rg : ∀ {r : Reg64} {x : Sym}, wR.S0.reg r = some x → reg st'.data r = x.eval (atR.envAt k (ghosts m0 openFrame (vals [reg st.data .rbx, reg m0 .rbx, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, reg m0 .rbp, v])) st.data) := fun h ↦
      tmpl_reg (st := st) hl h
    obtain ⟨freed, hfr, hD, hK⟩ := h.kept.run
    have hsame : SameOutside st.data.dmem st'.data.dmem fun _ ↦ False := fun q _ ↦ same q
    have hkept : Kept st.data.dmem st'.data.dmem := fun q hq ↦ by rw [same q]; exact hq
    refine .done _ ⟨hl.2.2.trans hret.symm, (rg (r := .rsp) (x := .ptr 0 18072) (by decide +kernel)).trans ?_, ?_, ⟨fun r hr ↦ ?_, fun q hq hm ↦ hkept q (hK q (fun hx ↦ hq (hx.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, hfr r hr, hin⟩)) hm)⟩,
      hl.1.df.trans h.kept.df, h.kept.inTask.of_agree fun i _ ↦ same _, fun q hq ↦ (same q).trans (h.kept.mem q hq),
      ⟨σ', lines', keep, (hD.keep hkept hsame (fun _ hx ↦ hx.elim) (fun _ _ _ _ hx ↦ hx) fun _ _ hx ↦ hx).freed_mono hfr, transcript_keep h.transcript (fun q _ ↦ same q) fun _ _ q _ ↦ same q,
        fun b hb ↦ h.kept.own.live b (h.sub b hb)⟩⟩
    · show rspOf m0 - BitVec.ofNat 64 18064 + BitVec.ofNat 64 18072 = _
      rw [show (18072 : Nat) = 18064 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    · rw [rg (r := .rax) (x := .un .trunc .W32 (.var 19)) (by decide +kernel)]
      exact (trunc_mod _).trans h.al
    · cases r <;> try exact absurd hr (by decide)
      · exact rg (r := .rbx) (x := .var 20) (by decide +kernel)
      · exact rg (r := .rbp) (x := .var 25) (by decide +kernel)
      · exact rg (r := .r12) (x := .var 21) (by decide +kernel)
      · exact rg (r := .r13) (x := .var 22) (by decide +kernel)
      · exact rg (r := .r14) (x := .var 23) (by decide +kernel)
      · exact rg (r := .r15) (x := .var 24) (by decide +kernel)

omit hg hp hS in
/-- **A freed block**, from the leaf `st1` of a walk that calls `free`: the cut's state at the return, without the block. -/
theorem freed {keep : List (BitVec 64 × Nat)} (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : Mid rt S σ T pool wp tb cell sc a m0 σ' lines' own keep ps al st.data) {st1 : MachineState} {i : Nat}
    (hpc : st1.pc = Kraken.label! "free") (hret : retOf st1.data = Host.addrOf (k + i)) (hk : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) taken a.ps m0 σ' lines' own st1.data)
    (hfr : FrSame m0 openFrame (openFrame + 24) [(0, 0)] st.data.dmem st1.data.dmem) (hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) (hbx : reg st1.data .rbx = reg st.data .rbx)
    {b : BitVec 64 × Nat} (hb : b ∈ own) (hnk : b ∉ keep) (hdi : reg st1.data .rdi = b.1)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + i) → Mid rt S σ T pool wp tb cell sc a m0 σ'' lines' (own.filter (· ≠ b)) keep ps al st'.data →
      FrSame m0 openFrame (openFrame + 24) [] st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st1 := by
  refine free_step (F := openFrame) H hAr hfree hSr (by decide) (by decide) hk hb hpc hdi fun st' σ'' hpc' hk' hsv hfr' ho hps ↦ cont st' σ'' (hpc'.trans hret) ⟨hk', fun c hc ↦ ?_, ?_, ?_⟩ ((hfr.trans hfr').mono rfl) hsv
  · exact List.mem_filter.mpr ⟨h.sub c hc, decide_eq_true fun e ↦ hnk (e ▸ hc)⟩
  · rw [hsv .rbx rfl, hbx]
    exact h.al
  · have hold : ∀ c ∈ keep, ∀ q, InRange c.1 c.2 q → ¬ scratchRet m0 S q := fun c hc q hq' ↦ hk.own_stk H (h.sub c hc) hq'
    refine transcript_keep h.transcript (fun q hq' ↦ (hps q hq').trans (hq q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq'⟩)) fun c hc q hq' ↦ (ho c ?_ q hq').trans (hq q (hold c hc q hq'))
    exact List.mem_filter.mpr ⟨h.sub c hc, decide_eq_true fun e ↦ hnk (e ▸ hc)⟩

/-- **The drop of the powers.** -/
theorem drop_powers {keep : List (BitVec 64 × Nat)} {pw : BitVec 64 × Nat} {cw : Nat} (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : Mid rt S σ T pool wp tb cell sc a m0 σ' lines' own keep ps al st.data) (hpc : st.pc = Host.addrOf (k + 3599)) (w1 : OfrWord m0 344 cw st.data) (w2 : OfrWord m0 352 pw.1.toNat st.data)
    (hb : cw ≠ 0 → pw ∈ own ∧ pw ∉ keep) : Eventually (step1 Host.exe) (OpenReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  refine walk (rs := []) (vs := [reg st.data .rbx, BitVec.ofNat 64 cw, pw.1]) H hAr hg hp hS (A := atP) rfl h.kept rfl (fun _ hr ↦ by cases hr) (Nat.zero_le _) wP hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl hk ↦ ?_, fun st1 hl hk ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, word_in (n := 16) w1 (ofNat_word w1)⟩
    · exact ⟨rfl, word_in (n := 16) w2 rfl⟩
  · obtain ⟨hk1, -, hq⟩ := hk (o := 8) (f' := openFrame) [] (by decide +kernel) (by omega) (by decide +kernel) rfl
    have hbx : reg st1.data .rbx = reg st.data .rbx := tmpl_reg (st := st) hl (r := .rbx) (v := .var 19) (by decide +kernel)
    exact leave H hAr hg hp hS ⟨hk1, h.sub, by rw [hbx]; exact h.al, transcript_keep h.transcript (fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq'⟩)
      fun c hc q hq' ↦ hq q (h.kept.own_stk H (h.sub c hc) hq')⟩ hl.2.2
  · have h0 := eq_zero (ofNat_word w1) hl.2.1.1
    have h0 : cw ≠ 0 := of_decide_eq_false h0.symm
    obtain ⟨hk1, hfr, hq⟩ := hk (o := 0) (f' := openFrame + 8) [(0, 0, 8)] (by decide +kernel) (by omega) (by decide +kernel) rfl
    have hbx : reg st1.data .rbx = reg st.data .rbx := tmpl_reg (st := st) hl (r := .rbx) (v := .var 19) (by decide +kernel)
    have hdi : reg st1.data .rdi = pw.1 := tmpl_reg (st := st) hl (r := .rdi) (v := .var 21) (by decide +kernel)
    exact freed H hAr hfree hSr h hl.2.2.1 hl.2.2.2 hk1 hfr hq hbx (hb h0).1 (hb h0).2 hdi fun st' σ'' hpc' h' _ _ ↦ leave H hAr hg hp hS h' hpc'

/-- **The drop of the claims' block**, then the powers. -/
theorem drop_block {keep : List (BitVec 64 × Nat)} {e pw : BitVec 64 × Nat} {n cw : Nat} (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : Mid rt S σ T pool wp tb cell sc a m0 σ' lines' own keep ps al st.data) (hpc : st.pc = Host.addrOf (k + 3594)) (w1 : OfrWord m0 136 n st.data) (hn : n ≠ 0) (w2 : OfrWord m0 40 e.1.toNat st.data)
    (w3 : OfrWord m0 344 cw st.data) (w4 : OfrWord m0 352 pw.1.toNat st.data) (he : e ∈ own ∧ e ∉ keep) (hb : cw ≠ 0 → pw ∈ own ∧ pw ∉ keep ∧ pw ≠ e) :
    Eventually (step1 Host.exe) (OpenReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  refine walk (rs := []) (vs := [reg st.data .rbx, BitVec.ofNat 64 n, e.1]) H hAr hg hp hS (A := atC) rfl h.kept rfl (fun _ hr ↦ by cases hr) (Nat.zero_le _) wC hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl hk ↦ ?_, fun st1 hl hk ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, word_in (n := 16) w1 (ofNat_word w1)⟩
    · exact ⟨rfl, word_in (n := 16) w2 rfl⟩
  · have h0 := eq_zero (ofNat_word w1) hl.2.1.1
    exact absurd (of_decide_eq_true h0.symm) hn
  · obtain ⟨hk1, hfr, hq⟩ := hk (o := 0) (f' := openFrame + 8) [(0, 0, 8)] (by decide +kernel) (by omega) (by decide +kernel) rfl
    have hbx : reg st1.data .rbx = reg st.data .rbx := tmpl_reg (st := st) hl (r := .rbx) (v := .var 19) (by decide +kernel)
    have hdi : reg st1.data .rdi = e.1 := tmpl_reg (st := st) hl (r := .rdi) (v := .var 21) (by decide +kernel)
    exact freed H hAr hfree hSr h hl.2.2.1 hl.2.2.2 hk1 hfr hq hbx he.1 he.2 hdi fun st' σ'' hpc' h' hfr' _ ↦ drop_powers H hAr hg hp hS hfree hSr h' hpc' (keep_word hfr' rfl (by decide) w3)
      (keep_word hfr' rfl (by decide) w4) fun hc ↦ ⟨List.mem_filter.mpr ⟨(hb hc).1, decide_eq_true (hb hc).2.2⟩, (hb hc).2.1⟩

/-- **The loop's count**: no claim is left. -/
theorem drop_next {keep : List (BitVec 64 × Nat)} {e pw : BitVec 64 × Nat} {n cw : Nat} (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : Mid rt S σ T pool wp tb cell sc a m0 σ' lines' own keep ps al st.data) (hpc : st.pc = Host.addrOf (k + 3584)) (h15 : reg st.data .r15 = (Kraken.label! "free").toBitVec) (w0 : OfrWord m0 216 1 st.data)
    (w1 : OfrWord m0 136 n st.data) (hn : n ≠ 0) (w2 : OfrWord m0 40 e.1.toNat st.data)
    (w3 : OfrWord m0 344 cw st.data) (w4 : OfrWord m0 352 pw.1.toNat st.data) (he : e ∈ own ∧ e ∉ keep) (hb : cw ≠ 0 → pw ∈ own ∧ pw ∉ keep ∧ pw ≠ e) :
    Eventually (step1 Host.exe) (OpenReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  refine walk (rs := []) (vs := [reg st.data .rbx, reg st.data .r14]) H hAr hg hp hS (A := atN) rfl h.kept rfl (fun _ hr ↦ by cases hr) (Nat.zero_le _) wN hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    ⟨trivial, trivial⟩ ⟨fun st1 hl hk ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · rfl
    · rfl
    · exact h15
  · rw [List.mem_singleton.mp hw']
    exact ⟨rfl, word_in (n := 16) (x := BitVec.ofNat 64 1) w0 rfl⟩
  · obtain ⟨hk1, hfr, hq⟩ := hk (o := 8) (f' := openFrame) [(0, 224, 232)] (by decide +kernel) (by omega) (by decide +kernel) rfl
    have hbx : reg st1.data .rbx = reg st.data .rbx := tmpl_reg (st := st) hl (r := .rbx) (v := .var 19) (by decide +kernel)
    exact drop_block H hAr hg hp hS hfree hSr ⟨hk1, h.sub, by rw [hbx]; exact h.al, transcript_keep h.transcript (fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq'⟩)
      fun c hc q hq' ↦ hq q (h.kept.own_stk H (h.sub c hc) hq')⟩ hl.2.2 (keep_word hfr rfl (by decide) w1) hn (keep_word hfr rfl (by decide) w2) (keep_word hfr rfl (by decide) w3)
      (keep_word hfr rfl (by decide) w4) he hb

/-- **The drop of the claim.** -/
theorem drop_claim {keep : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {n ct cw : Nat} (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : Mid rt S σ T pool wp tb cell sc a m0 σ' lines' own keep ps al st.data) (hpc : st.pc = Host.addrOf (k + 3588)) (h14 : reg st.data .r14 = e.1 + BitVec.ofNat 64 8)
    (h15 : reg st.data .r15 = (Kraken.label! "free").toBitVec) (w0 : OfrWord m0 216 1 st.data) (w1 : OfrWord m0 136 n st.data) (hn : n ≠ 0) (w2 : OfrWord m0 40 e.1.toNat st.data)
    (w3 : OfrWord m0 344 cw st.data) (w4 : OfrWord m0 352 pw.1.toNat st.data) (w5 : WordAt st.data.dmem e.1 8 ct) (w6 : WordAt st.data.dmem (off e.1 8) 8 pt.1.toNat) (he : e ∈ own ∧ e ∉ keep)
    (h16 : 16 ≤ e.2) (ht : ct ≠ 0 → pt ∈ own ∧ pt ∉ keep ∧ pt ≠ e) (hb : cw ≠ 0 → pw ∈ own ∧ pw ∉ keep ∧ pw ≠ e) (htb : ct ≠ 0 → cw ≠ 0 → pw ≠ pt) :
    Eventually (step1 Host.exe) (OpenReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  have hct : (BitVec.ofNat 64 ct).toNat = ct := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w5.2 ▸ wordOf_lt_pow _ _ 8)]
  refine walk (rs := [(e.1, 16)]) (vs := [reg st.data .rbx, e.1, BitVec.ofNat 64 ct, pt.1]) H hAr hg hp hS (A := atD) rfl h.kept rfl
    (fun r hr ↦ ⟨e, he.1, by rw [List.mem_singleton.mp hr], by rw [List.mem_singleton.mp hr]; exact h16, by rw [List.mem_singleton.mp hr]; exact Nat.zero_lt_succ _⟩) le_rfl wD hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
    ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl hk ↦ ?_, fun st1 hl hk ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · rfl
    · exact h14
    · exact h15
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · refine ⟨rfl, ?_⟩
      show WordAt _ (e.1 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 ct).toNat
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hct]
      exact w5
    · exact ⟨rfl, w6⟩
  · obtain ⟨hk1, hfr, hq⟩ := hk (o := 8) (f' := openFrame) [] (by decide +kernel) (by omega) (by decide +kernel) rfl
    have hbx : reg st1.data .rbx = reg st.data .rbx := tmpl_reg (st := st) hl (r := .rbx) (v := .var 19) (by decide +kernel)
    exact drop_next H hAr hg hp hS hfree hSr ⟨hk1, h.sub, by rw [hbx]; exact h.al, transcript_keep h.transcript (fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq'⟩)
      fun c hc q hq' ↦ hq q (h.kept.own_stk H (h.sub c hc) hq')⟩ hl.2.2 (tmpl_reg (st := st) hl (r := .r15) (v := .label "free") (by decide +kernel)) (keep_word hfr rfl (by decide) w0) (keep_word hfr rfl (by decide) w1) hn
      (keep_word hfr rfl (by decide) w2) (keep_word hfr rfl (by decide) w3) (keep_word hfr rfl (by decide) w4) he hb
  · have h0 := eq_zero hct hl.2.1.1
    have h0 : ct ≠ 0 := of_decide_eq_false h0.symm
    obtain ⟨t1, t2, t3⟩ := ht h0
    obtain ⟨hk1, hfr, hq⟩ := hk (o := 0) (f' := openFrame + 8) [(0, 0, 8)] (by decide +kernel) (by omega) (by decide +kernel) rfl
    have hbx : reg st1.data .rbx = reg st.data .rbx := tmpl_reg (st := st) hl (r := .rbx) (v := .var 19) (by decide +kernel)
    have hdi : reg st1.data .rdi = pt.1 := tmpl_reg (st := st) hl (r := .rdi) (v := .var 22) (by decide +kernel)
    have h15' : reg st1.data .r15 = (Kraken.label! "free").toBitVec := tmpl_reg (st := st) hl (r := .r15) (v := .label "free") (by decide +kernel)
    refine freed H hAr hfree hSr h hl.2.2.1 hl.2.2.2 hk1 hfr hq hbx t1 t2 hdi fun st2 σ'' hpc2 h2 hfr2 hsv ↦ ?_
    have u0 := keep_word hfr2 rfl (by decide) w0
    have u1 := keep_word hfr2 rfl (by decide) w1
    have u2 := keep_word hfr2 rfl (by decide) w2
    have u3 := keep_word hfr2 rfl (by decide) w3
    have u4 := keep_word hfr2 rfl (by decide) w4
    refine walk (rs := []) (vs := [reg st2.data .rbx, reg st2.data .r14]) H hAr hg hp hS (A := atM) rfl h2.kept rfl (fun _ hr ↦ by cases hr) (Nat.zero_le _) wM hpc2 (fun p hp' ↦ ?_) (fun w hw' ↦ by cases hw')
      ⟨trivial, trivial⟩ ⟨fun st3 hl3 hk3 ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · rfl
      · rfl
      · exact (hsv .r15 rfl).trans h15'
    · obtain ⟨hk4, hfr3, hq3⟩ := hk3 (o := 8) (f' := openFrame) [] (by decide +kernel) (by omega) (by decide +kernel) rfl
      have hbx3 : reg st3.data .rbx = reg st2.data .rbx := tmpl_reg (st := st2) hl3 (r := .rbx) (v := .var 19) (by decide +kernel)
      exact drop_next H hAr hg hp hS hfree hSr ⟨hk4, h2.sub, by rw [hbx3]; exact h2.al, transcript_keep h2.transcript (fun q hq' ↦ hq3 q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq'⟩)
        fun c hc q hq' ↦ hq3 q (h2.kept.own_stk H (h2.sub c hc) hq')⟩ hl3.2.2 (tmpl_reg (st := st2) hl3 (r := .r15) (v := .label "free") (by decide +kernel)) (keep_word hfr3 rfl (by decide) u0)
        (keep_word hfr3 rfl (by decide) u1) hn (keep_word hfr3 rfl (by decide) u2) (keep_word hfr3 rfl (by decide) u3) (keep_word hfr3 rfl (by decide) u4)
        ⟨List.mem_filter.mpr ⟨he.1, decide_eq_true t3.symm⟩, he.2⟩ fun hc ↦ ⟨List.mem_filter.mpr ⟨(hb hc).1, decide_eq_true (htb h0 hc)⟩, (hb hc).2⟩

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k : Nat} {lines' : Nat → BitVec 64 × Nat}
  {own : List (BitVec 64 × Nat)} {ps : ProverState} {al : Nat} {st : MachineState} {e pt pw : BitVec 64 × Nat} {ct cw : Nat}

/-- **The opening's return**, from the return of the recursive prover. -/
public theorem tail (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 16)
    (hg : ∀ i < 16, GotApart (off (off (rspOf m0) 8) i) 1) (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : AtRecBack rt S σ T pool wp tb cell sc a m0 σ' own st.data lines' e pt pw ct cw ps al) (hpc : st.pc = Host.addrOf (k + 3575)) :
    Eventually (step1 Host.exe) (OpenReturned rt S σ T pool wp tb cell sc a m0 ps al) st := by
  obtain ⟨hk0, hf, hal, htr⟩ := h
  obtain ⟨n, hn, w1⟩ := hf.cap
  obtain ⟨x, y, hxy, wx, wy⟩ := hf.one
  have hd := hf.distinct
  have hh := hf.held
  refine walk (rs := []) (vs := [reg st.data .rax, BitVec.ofNat 64 x, BitVec.ofNat 64 y, e.1]) H hAr hg hp (by omega) (A := atB) rfl hk0 rfl (fun _ hr ↦ by cases hr) (Nat.zero_le _) wB hpc (fun p hp' ↦ ?_)
    (fun w hw' ↦ ?_) ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl hk ↦ ?_, fun st1 hl hk ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, word_in (n := 16) wx (ofNat_word wx)⟩
    · exact ⟨rfl, word_in (n := 16) wy (ofNat_word wy)⟩
    · exact ⟨rfl, word_in (n := 16) hf.claims rfl⟩
  · -- There is a claim to free.
    exfalso
    have ht : CmpOp.eq.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true := hl.2.1.1
    have ht : (BitVec.setWidth 64 (BitVec.ofNat 64 x) == BitVec.setWidth 64 (BitVec.ofNat 64 y)) = true := ht
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, beq_iff_eq, ← BitVec.toNat_inj, ofNat_word wx, ofNat_word wy] at ht
    exact hxy ht
  · obtain ⟨hk1, hfr, hq⟩ := hk (o := 8) (f' := openFrame) [] (by decide +kernel) (by omega) (by decide +kernel) rfl
    have hbx : reg st1.data .rbx = UnOp.trunc.apply .W32 (reg st.data .rax) := tmpl_reg (st := st) hl (r := .rbx) (v := .un .trunc .W32 (.var 19)) (by decide +kernel)
    have h14 : reg st1.data .r14 = e.1 + BitVec.ofNat 64 8 := by
      refine (tmpl_reg (st := st) hl (r := .r14) (v := .bin .add .W64 (.var 22) (.lit 8)) (by decide +kernel)).trans ?_
      show BitVec.setWidth 64 (BitVec.setWidth 64 e.1 + BitVec.setWidth 64 (BitVec.ofNat 64 8)) = _
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
    have hmem : ∀ b, b ∈ own.filter (fun b ↦ b ∉ openFreed e pt pw ct cw) ↔ b ∈ own ∧ b ∉ openFreed e pt pw ct cw := fun b ↦ by simp [List.mem_filter]
    have inE : e ∈ openFreed e pt pw ct cw := List.mem_cons_self
    have inT : ct ≠ 0 → pt ∈ openFreed e pt pw ct cw := fun hc ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [ite_eq_right hc]; exact List.mem_singleton_self _))
    have inW : cw ≠ 0 → pw ∈ openFreed e pt pw ct cw := fun hc ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (by rw [ite_eq_right hc]; exact List.mem_singleton_self _))
    have off' : ∀ b ∈ openFreed e pt pw ct cw, b ∈ own ∧ b ∉ own.filter fun b ↦ b ∉ openFreed e pt pw ct cw := fun b hb ↦ ⟨hh b hb, fun hx ↦ ((hmem b).mp hx).2 hb⟩
    have tne : ct ≠ 0 → pt ≠ e := fun hc he ↦ (List.nodup_cons.mp hd).1 (by rw [← he, ite_eq_right hc]; exact List.mem_cons_self)
    have wne : cw ≠ 0 → pw ≠ e := fun hc he ↦ (List.nodup_cons.mp hd).1 (by rw [← he, ite_eq_right (c := cw = 0) hc]; exact List.mem_append_right _ (List.mem_singleton_self _))
    have twne : ct ≠ 0 → cw ≠ 0 → pw ≠ pt := fun hc hc' he ↦ by
      have := (List.nodup_cons.mp hd).2
      rw [ite_eq_right hc, ite_eq_right hc'] at this
      exact (List.nodup_cons.mp this).1 (by rw [he]; exact List.mem_singleton_self _)
    have hsub : ∀ b ∈ own.filter (fun b ↦ b ∉ openFreed e pt pw ct cw), b ∈ own := fun b hb ↦ ((hmem b).mp hb).1
    have heq : ∀ i < 16, st1.data.dmem.get? (e.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (e.1 + BitVec.ofNat 64 i) := fun i hi ↦
      hq _ (hk0.own_stk H (hh e inE) (inRange_lt' (Nat.lt_of_lt_of_le hi hf.size)))
    refine drop_claim H hAr hg hp (by omega) hfree hSr (keep := own.filter fun b ↦ b ∉ openFreed e pt pw ct cw) ⟨hk1, hsub, ?_, transcript_keep htr
        (fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq'⟩) fun c hc q hq' ↦ hq q (hk0.own_stk H (hsub c hc) hq')⟩ hl.2.2 h14
      (tmpl_reg (st := st) hl (r := .r15) (v := .label "free") (by decide +kernel)) (keep_word hfr rfl (by decide) hf.count) (keep_word hfr rfl (by decide) w1) hn (keep_word hfr rfl (by decide) hf.claims)
      (keep_word hfr rfl (by decide) hf.powers.1) (keep_word hfr rfl (by decide) hf.powers.2) (hf.point.1.of_agree fun i hi ↦ heq i (by omega)) (hf.point.2.of_agree fun i hi ↦ ?_) (off' e inE) hf.size
      (fun hc ↦ ⟨(off' pt (inT hc)).1, (off' pt (inT hc)).2, tne hc⟩) (fun hc ↦ ⟨(off' pw (inW hc)).1, (off' pw (inW hc)).2, wne hc⟩) twne
    · rw [hbx]
      exact (trunc_mod _).trans hal
    · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact heq _ (by omega)

end

end ProverAsm.Whir.Open.Tail

#guard_axioms ProverAsm.Whir.Open.Tail.tail
