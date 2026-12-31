module

public import ProverAsm.Runtime.X64.Eprint.NumTo
public import ProverAsm.Runtime.X64.Eprint.Ends
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
import all ProverAsm.Runtime.X64.Eprint.PadToWalks
import ProverAsm.Heavy

/-!
# `Formatter::pad_integral` for the writer of `stderr`, and a `usize` as an argument

- `WriterBase.jump`: a function that ends with a jump to another one, on its caller's stack.
- `prefix_ok`: `write_prefix` with no sign and no prefix returns `0` and writes its stack only.
- `padInt_through`: `pad_integral` for a number with no sign and no prefix, and a `Formatter` without options, writes the digits.
- **`usize_argOk`**: a `usize` is an argument of a message (`ArgOk`), for the code placed and the contracts of the C library.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverAsm.Runtime.X64.Fmt.Disp (padIntSym)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

/-- `write_prefix`, a function of `pad_integral`. -/
@[expose] public def writePrefixLabel : Label := "_RNvNvMsa_NtCskADBYZwJmSU_4core3fmtNtB7_9Formatter12pad_integral12write_prefix"

public section

variable [Host] {rt : Runtime} {S Sa : Nat} {σ0 σ : RtState} {a e : BitVec 64} {m0 m1 : MachineData} {F : Kept}

omit [Host] in
private theorem base0 : base 0 m0 = rspOf m0 := BitVec.sub_zero _

/-- **A jump to another function**, with the caller's stack and registers: its return is this function's. -/
theorem WriterBase.jump (H : WriterBase rt S σ0 a m0) (hS : Sa ≤ S) (hr : Run rt σ0 σ (WrF S a m0) m0 m1) (hsp : rspOf m1 = rspOf m0)
    (hrt : retOf m1 = retOf m0) (hs : ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r) (hd : m1.df = false) {r : MachineState}
    (hb : BackFrom m1 r) (hq : WriterPost rt Sa σ e a F m1 r.data) :
    WriterBase rt Sa σ a m1 ∧ BackFrom m0 r ∧ WriterPost rt S σ0 e a F m0 r.data := by
  obtain ⟨⟨σ', q1, q2, q3, q4⟩, q5, q6, q7, q8⟩ := hq
  have h0 := base0 (m0 := m0)
  refine ⟨H.callee (B := 0) (by omega) rfl hr (hsp.trans h0.symm) hd, ⟨hb.1.trans hrt, by rw [hb.2, hsp]⟩, ?_⟩
  have h1 := (H.back (B := 0) (by omega) (hsp.trans h0.symm) (fun _ h ↦ h) q1 q2 q3 q4 q6).2
  exact WriterBase.post (hr.trans h1) (fun r hr ↦ (q1.1.1 r hr).trans (hs r hr)) q5 q7 q8

/-- **`write_prefix` with no sign and no prefix**: it returns `0` and leaves the writer. -/
theorem prefix_ok {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtWritePrefix.code k) (hS : 40 ≤ S) {m : MachineData}
    (H : WriterBase rt S σ a m) (hdx : reg m .rdx = 4294967295#64) (hcx : reg m .rcx = 0#64) :
    Eventually (step1 Host.exe) (fun st ↦ BackFrom m st ∧ reg st.data .rax = 0#64 ∧ RtPost rt S σ σ (InRegions (writerRegions a)) m st.data ∧
      NoGift σ σ m ∧ HoleKept m st.data ∧ OsStep m.dmem st.data.dmem ∧ KeepW a m.dmem st.data.dmem ∧ st.data.df = false) ⟨m, Kraken.label! writePrefixLabel⟩ := by
  rw [show Kraken.label! writePrefixLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have h0 := H.start hS
  refine H.walk (st := ⟨m, Host.addrOf (k + 0)⟩) (fl := [(0, 40)]) (ws := []) (rs := []) (wl := []) hS (by decide) h0 hp PadTo.p0 rfl
    (List.nil_sublist _) nofun (fun _ ↦ 0) 0 rfl nofun (by decide +kernel) rfl ⟨by
      show rspOf m = rspOf m - 40#64 + 40#64
      rw [BitVec.sub_add_cancel], hdx, hcx, trivial⟩ trivial trivial trivial trivial fun lf hlf st1 h1 hs hr ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hr' := hr (H.step_os hS (by decide) hs (List.nil_sublist _) nofun)
  have hst := H.step (sv' := []) hS (by decide) h0 (List.nil_sublist _) hr' (h1.1.df.trans h0.df) nofun
  refine .done _ ⟨h0.back h1 rfl rfl (.head _), h1.1.regs .rax _ rfl, hst.run.post (fun r hr ↦ ?_) fun _ hp ↦ hp, hst.run.gift, hst.run.hole, hst.run.osf,
    H.step_keep hS (by decide) h0 (List.nil_sublist _) hr' nofun, hst.df⟩
  cases r <;> cases hr
  · exact h1.1.regs .rbx _ rfl
  · exact h1.1.regs .rbp _ rfl
  · exact h1.1.regs .r12 _ rfl
  · exact h1.1.regs .r13 _ rfl
  · exact h1.1.regs .r14 _ rfl
  · exact h1.1.regs .r15 _ rfl

namespace PadTo

/-- The words on the frame of `pad_integral`. -/
@[expose] def svs (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(80, reg m0 .rbx), (88, reg m0 .r12), (96, reg m0 .r13), (104, reg m0 .r14), (112, reg m0 .r15), (120, reg m0 .rbp), (128, (retOf m0).toBitVec)]

omit [Host] in
private theorem svs_off [Kraken.Labels] : ∀ q ∈ svs m0, q.1 ≤ 128 ∧ 80 ≤ q.1 := fun q hq ↦ by
  simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- The regions that the walks read. -/
@[expose] def rsR [Kraken.Labels] (f : BitVec 64) : List (BitVec 64 × Nat) := [(addrOf adapterVtable + 24#64, 8), (f, 24)]

/-- The `Formatter`'s words, as the walks know them. -/
private theorem known {sv : List (Nat × BitVec 64)} {f : BitVec 64} {m : MachineData} (H : WriterBase rt S σ0 a m0) (h : St 128 sv rt S σ0 a m0 σ m)
    (hf : FormatterAt σ0 S a m0 f) {ret : BitVec 64} :
    AllOf (fun w : Write ↦ ∀ i < w.n, m.dmem.get? ((envS 128 m0 [] (rsR f) m (fun _ ↦ a) ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envS 128 m0 [] (rsR f) m (fun _ ↦ a) ret)) i)) fmtK := by
  have hv : (addrOf adapterVtable + 24#64, addrOf adapterWriteStr) ∈ writerWords := by simp [writerWords]
  have ht := hf.text.2
  have hT : addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24) = addrOf adapterVtable := by
    rw [BitVec.add_assoc, show (24#64 + BitVec.ofInt 64 (-24) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have hw : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 24 → WordAt m0.dmem (f + BitVec.ofNat 64 o) 8 v.toNat →
      ∀ i < 8, m.dmem.get? (f + BitVec.ofNat 64 (o + i)) = some (byteOf v i) := fun {o v} ho hw ↦
    WordAt.bytes (H.read_word h.run hw fun i hi ↦ by rw [addr_add]; exact ht _ (by omega))
  have k1 : ∀ i < 8, m.dmem.get? (addrOf adapterVtable + 24#64 + BitVec.ofNat 64 (0 + i)) = some (byteOf (addrOf adapterWriteStr) i) :=
    WordAt.bytes (x := addrOf adapterWriteStr) (by
      rw [show addrOf adapterVtable + 24#64 + BitVec.ofNat 64 0 = addrOf adapterVtable + 24#64 from BitVec.add_zero _]
      exact H.read_word h.run (H.words _ hv).1 (H.words _ hv).2)
  have k2 := hw (o := 0) (v := a) (by decide) (by rw [show f + BitVec.ofNat 64 0 = f from BitVec.add_zero _]; exact hf.writer)
  have k3 := hw (o := 8) (v := addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24)) (by decide) (by rw [hT]; exact hf.table)
  have k4 := hw (o := 16) (v := 1610612768#64) (by decide) (by
    rw [show (1610612768#64).toNat = 0x60000020 by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]]
    exact hf.options)
  have b5 : ∀ i < 2, byteOf 1610612768#64 (4 + i) = byteOf 0#64 i := by decide +kernel
  have k5 : ∀ i < 2, m.dmem.get? (f + BitVec.ofNat 64 (20 + i)) = some (byteOf 0#64 i) := fun i hi ↦ by
    rw [← b5 i hi]
    have := k4 (4 + i) (by omega)
    rwa [← Nat.add_assoc] at this
  exact ⟨k1, k2, k3, fun i hi ↦ k4 i (Nat.lt_of_lt_of_le hi (by decide)), k5, trivial⟩

private theorem reads {sv : List (Nat × BitVec 64)} {f : BitVec 64} {m : MachineData} (H : WriterBase rt S σ0 a m0) (hz : WriterImage)
    (h : St 128 sv rt S σ0 a m0 σ m) (hf : FormatterAt σ0 S a m0 f) : ∀ r ∈ rsR f, ReadAt S a m0 m r := fun r hr ↦ by
  have hv : (addrOf adapterVtable + 24#64, addrOf adapterWriteStr) ∈ writerWords := by simp [writerWords]
  simp only [rsR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact WriterBase.read_text h.run (by decide) ⟨hz.words _ hv, (H.words _ hv).2⟩
  · exact WriterBase.read_text h.run (by decide) hf.text

end PadTo

/-- **`Formatter::pad_integral`** gives `WriterPost`, if `write_str` does. -/
theorem padInt_through {k kp : Nat} {top : Nat} {E : Nat → Kept → MachineState → Prop} (hz : WriterImage) (hS : 168 ≤ S) (hSa : Sa ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPadIntegral.code k)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtWritePrefix.code kp)
    (hws : ∀ σ, Through E adapterWriteStr (fun m ↦ WriterAt rt Sa σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = a ∧
      TextAt σ Sa a m (reg m .rsi) (reg m .rdx).toNat) (WriterPost rt Sa σ e a)) :
    Through E padIntSym (PadIntPre rt S σ a top) (WriterPost rt S σ e a) := fun m ⟨HA, htop, hf, hsi, hcx, htx⟩ n F hret ↦ by
  have H := HA.toWriterBase
  have hS' : 128 ≤ S := by omega
  have h0 := H.start hS'
  have hz0 : ∀ {p : BitVec 64}, p = p + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  have hT : addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24) = addrOf adapterVtable := by
    rw [BitVec.add_assoc, show (24#64 + BitVec.ofInt 64 (-24) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  rw [show Kraken.label! padIntSym = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine H.walk (st := ⟨m, Host.addrOf (k + 0)⟩) (fl := [(0, 128)]) (ws := []) (rs := PadTo.rsR (reg m .rdi)) (wl := []) hS' (by decide) h0 hp PadTo.w0 rfl
    (List.nil_sublist _) (PadTo.reads H hz h0 hf) (fun _ ↦ a) 51 rfl nofun (by decide +kernel) rfl ⟨by
      show rspOf m = rspOf m - 128#64 + 128#64
      rw [BitVec.sub_add_cancel], hz0 (p := reg m .rdi), hsi, hcx, trivial⟩ trivial trivial trivial (PadTo.known H h0 hf) fun lf hlf st1 h1 hs hr ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  swap
  · have h2 := eval_of_not_false h1.2.1.1
    rw [ult64, decide_eq_true_eq] at h2
    exact absurd h2 (Nat.not_lt_zero _)
  have hr' := hr (H.step_os hS' (by decide) hs (List.nil_sublist _) nofun)
  have hk := H.step_keep hS' (by decide) h0 (List.nil_sublist _) hr' nofun
  have hd1 := h1.1.df.trans h0.df
  have w1 : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 136 → (∀ i < 8, findWrite 0 (o + i) PadTo.w0.S0.mem = some (.reg r, i)) →
      WordAt st1.data.dmem (base 128 m + BitVec.ofNat 64 o) 8 (reg m r).toNat := fun o r ho hw ↦
    word_written h1.1 (r := 0) (o := o) (n := 8) (b := base 128 m) (sz := 136) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hst1 : St 128 (PadTo.svs m) rt S σ a m σ st1.data := H.step hS' (by decide) h0 (List.nil_sublist _) hr' hd1 fun q hq ↦ by
    simp only [PadTo.svs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (w1 80 .rbx (by decide) (by decide +kernel))
    · exact .inr (w1 88 .r12 (by decide) (by decide +kernel))
    · exact .inr (w1 96 .r13 (by decide) (by decide +kernel))
    · exact .inr (w1 104 .r14 (by decide) (by decide +kernel))
    · exact .inr (w1 112 .r15 (by decide) (by decide +kernel))
    · exact .inr (w1 120 .rbp (by decide) (by decide +kernel))
    · exact .inl ⟨.head _, above (Nat.le_refl _), Nat.le_refl _⟩
  have hsp : reg st1.data .rsp = base 128 m := (h1.1.regs .rsp _ rfl).trans hz0.symm
  have h14 : reg st1.data .r14 = addrOf adapterVtable := (h1.1.regs .r14 (.ptr 1 (-24)) rfl).trans hT
  have hS2 : 128 + 40 ≤ S := hS
  rw [show st1 = ⟨st1.data, Kraken.label! writePrefixLabel⟩ from congrArg (fun q ↦ (⟨st1.data, q⟩ : MachineState)) h1.2.2.1]
  refine (prefix_ok hpp (Nat.le_refl 40) (H.callee hS2 (by decide) hst1.run hsp hd1) (h1.1.regs .rdx _ rfl) (h1.1.regs .rcx _ rfl)).bind
    fun r ⟨hr1, hax, q1, q2, q4, q6, q7, q5⟩ ↦ ?_
  have hst2 := H.called hS2 hst1 hsp (fun _ h ↦ h) q1 q2 rfl q4 q6 q5 fun q hq ↦ (PadTo.svs_off q hq).1
  have hreg := q1.1.1
  refine H.walk (fl := [(0, 80)]) (ws := []) (rs := PadTo.rsR (reg m .rdi)) (wl := []) hS' (by decide) hst2 hp PadTo.w51 (hr1.1.trans h1.2.2.2)
    (List.nil_sublist _) (PadTo.reads H hz hst2 hf) (fun _ ↦ a) 0 rfl nofun (by decide +kernel) rfl ⟨hr1.2.trans (by
      rw [show rspOf st1.data = _ from hsp]
      rfl), hax, ((hreg .r14 rfl).trans h14).trans hT.symm, trivial⟩ trivial trivial trivial (PadTo.known H hst2 hf) fun lf hlf st3 h3 hs3 hr3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hr3' := hr3 (H.step_os hS' (by decide) hs3 (List.nil_sublist _) nofun)
  have hk3 := H.step_keep hS' (by decide) hst2 (List.nil_sublist _) hr3' nofun
  have hd3 := h3.1.df.trans q5
  have hst3 : St 128 (PadTo.svs m) rt S σ a m σ st3.data := H.step hS' (by decide) hst2 (List.nil_sublist _) hr3' hd3 fun q hq ↦
    .inl ⟨hq, above (PadTo.svs_off q hq).2, (PadTo.svs_off q hq).1⟩
  have hsp3 : rspOf st3.data = rspOf m := (h3.1.regs .rsp _ rfl).trans (by
    show rspOf m - 128#64 + 128#64 = _
    rw [BitVec.sub_add_cancel])
  have hrt : retOf st3.data = retOf m := by
    have h4 := hst3.saved (128, (retOf m).toBitVec) (by simp [PadTo.svs])
    rw [show base 128 m + BitVec.ofNat 64 128 = rspOf st3.data from (BitVec.sub_add_cancel _ _).trans hsp3.symm] at h4
    have h5 := wordAt_ret h4.1
    exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (h5.2.symm.trans h4.2))
  have hcs : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = m.regs.get64 r := fun r hr ↦ by
    cases r <;> cases hr
    · exact (h3.1.regs .rbx _ rfl).trans (hst2.load (q := (80, reg m .rbx)) (by simp [PadTo.svs]))
    · exact (h3.1.regs .rbp _ rfl).trans (hst2.load (q := (120, reg m .rbp)) (by simp [PadTo.svs]))
    · exact (h3.1.regs .r12 _ rfl).trans (hst2.load (q := (88, reg m .r12)) (by simp [PadTo.svs]))
    · exact (h3.1.regs .r13 _ rfl).trans (hst2.load (q := (96, reg m .r13)) (by simp [PadTo.svs]))
    · exact (h3.1.regs .r14 _ rfl).trans (hst2.load (q := (104, reg m .r14)) (by simp [PadTo.svs]))
    · exact (h3.1.regs .r15 _ rfl).trans (hst2.load (q := (112, reg m .r15)) (by simp [PadTo.svs]))
  have hC := H.callee (B := 0) (Sf := Sa) (by omega) rfl hst3.run (hsp3.trans base0.symm) hd3
  have hrs : reg st3.data .rsi = reg m .r8 := (h3.1.regs .rsi _ rfl).trans ((hreg .r12 rfl).trans (h1.1.regs .r12 _ rfl))
  have hrd : reg st3.data .rdx = reg m .r9 := (h3.1.regs .rdx _ rfl).trans ((hreg .r13 rfl).trans (h1.1.regs .r13 _ rfl))
  rw [show st3 = ⟨st3.data, Kraken.label! adapterWriteStr⟩ from congrArg (fun q ↦ (⟨st3.data, q⟩ : MachineState)) h3.2.2]
  refine hws σ st3.data ⟨⟨hC, hk3.1 _ (q7.1 _ (hk.1 _ HA.error)), hk3.2 _ (q7.2 _ (hk.2 _ HA.borrow))⟩, by rw [hsp3]; exact htop,
    (h3.1.regs .rdi _ rfl).trans ((hreg .rbx rfl).trans (h1.1.regs .rbx _ rfl)), by
      rw [hrs, hrd]
      exact H.callee_text (B := 0) (by omega) hst3.run (hsp3.trans base0.symm) htx⟩ n F fun n1 F1 r2 hF hb hq ↦ ?_
  obtain ⟨-, h4, h5⟩ := H.jump hSa hst3.run hsp3 hrt hcs hd3 hb hq
  exact hret n1 F1 r2 hF h4 h5

/-- **The code that formats a `usize`.** -/
structure UsizeCode (kn kg kp : Nat) : Prop where
  num : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtUsize.code kn
  pad : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPadIntegral.code kg
  pre : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtWritePrefix.code kp

/-- **A `usize` is an argument of a message**: its function returns without an error, or with the writer's after a failed `write`. -/
theorem usize_argOk {S0 kf ks ka ki kn kg kp : Nat} {Cm : Hrk.CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} (W : WriteCalls rt Cm U S0 e)
    (hC : WriterCode kf ks ka ki) (hU : UsizeCode kn kg kp) (hS : 216 + S0 ≤ S) (p : BitVec 64) : ArgOk rt Cm U I S e (usizeArg p) := fun _ _ _ _ K ↦
  usize_argSpec (Sa := 168 + S0) (by omega) hU.num fun _ ↦ padInt_through (Sa := 112 + S0) hC.image (by omega) (by omega) hU.pad hU.pre fun _ ↦
    writeStr_through K W hC.image (Nat.le_refl _) hC.str hC.all hC.intr

end

#guard_axioms padInt_through
#guard_axioms usize_argOk

end ProverAsm.Runtime.Eprint
