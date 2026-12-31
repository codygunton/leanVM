module

public import ProverAsm.Runtime.X64.Eprint.PadTo
public import ProverAsm.Runtime.X64.Fmt.Disp
import all ProverAsm.Runtime.X64.Eprint.StrToWalks
import ProverAsm.Heavy

/-!
# `Display` of `String` and `str` for the writer of `stderr`

- `pad_through`: `Formatter::pad` with a `Formatter` without options writes the text with `write_str` and gives its result.
- `textArg`: a text as an argument of a message, its address and length in the value from the byte `o` on: `8` for a `String`, `0` for a `str`.
- **`string_argOk`**, **`strCore_argOk`**, **`strVerifier_argOk`**: the three functions of `Fmt/Disp.lean` as arguments (`ArgOk`).
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverAsm.Runtime.X64.Fmt.Disp (padSym)

@[expose] public section

/-- **The entry of `Formatter::pad`**: the `Formatter` at RDI, the text at RSI, RDX bytes. -/
def PadStrPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (top : Nat) (m : MachineData) : Prop :=
  WriterAt rt S σ a m ∧ (rspOf m).toNat ≤ top ∧ FormatterAt σ S a m (reg m .rdi) ∧ TextAt σ S a m (reg m .rsi) (reg m .rdx).toNat

/-- **A text as an argument**, for the function `f`: the value at `p` has the text's address `q` at `o` and its length `n` at `o + 8`. -/
def textArg (f : Label) (o : Nat) (p q n : BitVec 64) : Arg where
  val := p
  fn := f
  foot x := InRange p (o + 16) x ∨ InRange q n.toNat x
  Is d := (Mapped d p (o + 16) ∧ NoWrap p (o + 16) ∧ WordAt d (p + BitVec.ofNat 64 o) 8 q.toNat ∧ WordAt d (p + BitVec.ofNat 64 (o + 8)) 8 n.toNat) ∧
    Mapped d q n.toNat ∧ NoWrap q n.toNat
  frame d d' h hf := by
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
    have hp : ∀ i < o + 16, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ hf _ (.inl (inRange_at h2 hi))
    refine ⟨⟨fun i hi ↦ ?_, h2, h3.of_agree fun i hi ↦ ?_, h4.of_agree fun i hi ↦ ?_⟩, fun i hi ↦ ?_, h6⟩
    · rw [hp i hi]
      exact h1 i hi
    · rw [addr_add]
      exact hp _ (by omega)
    · rw [addr_add]
      exact hp _ (by omega)
    · rw [hf _ (.inr (inRange_at h6 hi))]
      exact h5 i hi

end

public section

variable [Host] {rt : Runtime} {S Sa S0 : Nat} {σ : RtState} {a e : BitVec 64} {top : Nat} {E : Nat → Kept → MachineState → Prop}

/-- **`Formatter::pad`** gives `WriterPost`, if `write_str` does. -/
theorem pad_through {k : Nat} (hz : WriterImage) (hS : 88 ≤ S) (hSa : Sa ≤ S) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code k)
    (hws : ∀ σ, Through E adapterWriteStr (fun m ↦ WriterAt rt Sa σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = a ∧
      TextAt σ Sa a m (reg m .rsi) (reg m .rdx).toNat) (WriterPost rt Sa σ e a)) :
    Through E padSym (PadStrPre rt S σ a top) (WriterPost rt S σ e a) := fun m ⟨HA, htop, hf, htx⟩ n F hret ↦ by
  have H := HA.toWriterBase
  have h0 := H.start hS
  have hz0 : ∀ {p : BitVec 64}, p = p + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  have b0 : base 0 m = rspOf m := BitVec.sub_zero _
  have hv : (addrOf adapterVtable + 24#64, addrOf adapterWriteStr) ∈ writerWords := by simp [writerWords]
  have hT : addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24) = addrOf adapterVtable := by
    rw [BitVec.add_assoc, show (24#64 + BitVec.ofInt 64 (-24) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have k1 : ∀ i < 8, m.dmem.get? (addrOf adapterVtable + 24#64 + BitVec.ofNat 64 (0 + i)) = some (byteOf (addrOf adapterWriteStr) i) :=
    WordAt.bytes (x := addrOf adapterWriteStr) (by
      rw [show addrOf adapterVtable + 24#64 + BitVec.ofNat 64 0 = addrOf adapterVtable + 24#64 from BitVec.add_zero _]
      exact (H.words _ hv).1)
  have k2 : ∀ i < 8, m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) = some (byteOf a i) := WordAt.bytes (x := a) (by
    rw [show reg m .rdi + BitVec.ofNat 64 0 = reg m .rdi from BitVec.add_zero _]
    exact hf.writer)
  have k3 : ∀ i < 8, m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (8 + i)) = some (byteOf (addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24)) i) := by
    rw [hT]
    exact WordAt.bytes hf.table
  have k4 : ∀ i < 8, m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (16 + i)) = some (byteOf 1610612768#64 i) := WordAt.bytes (x := 1610612768#64) (by
    rw [show (1610612768#64).toNat = 0x60000020 by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]]
    exact hf.options)
  rw [show Kraken.label! padSym = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine H.walk (st := ⟨m, Host.addrOf (k + 0)⟩) (fl := [(0, 88)]) (ws := []) (rs := [(addrOf adapterVtable + 24#64, 8), (reg m .rdi, 24)]) (wl := []) hS (by decide) h0 hp
    StrTo.p0 rfl (List.nil_sublist _) (fun r hr ↦ ?_) (fun _ ↦ a) 0 rfl nofun (by decide +kernel) rfl ⟨by
      show rspOf m = rspOf m - 88#64 + 88#64
      rw [BitVec.sub_add_cancel], hz0 (p := reg m .rdi), trivial⟩ trivial trivial trivial
    ⟨k1, k2, k3, fun i hi ↦ k4 i (Nat.lt_of_lt_of_le hi (by decide)), trivial⟩ fun lf hlf st1 h1 hs hr ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact WriterBase.read_text h0.run (by decide) ⟨hz.words _ hv, (H.words _ hv).2⟩
    · exact WriterBase.read_text h0.run (by decide) hf.text
  obtain rfl := List.mem_singleton.mp hlf
  have hr' := hr (H.step_os hS (by decide) hs (List.nil_sublist _) nofun)
  have hk := H.step_keep hS (by decide) h0 (List.nil_sublist _) hr' nofun
  have hd1 := h1.1.df.trans h0.df
  have hst := H.step (sv' := [(88, (retOf m).toBitVec)]) hS (by decide) h0 (List.nil_sublist _) hr' hd1 fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    exact .inl ⟨.head _, above (Nat.le_refl _), Nat.le_refl _⟩
  have hsp : rspOf st1.data = rspOf m := (h1.1.regs .rsp _ rfl).trans (by
    show rspOf m - 88#64 + 88#64 = _
    rw [BitVec.sub_add_cancel])
  have hrt : retOf st1.data = retOf m := by
    have h4 := hst.saved (88, (retOf m).toBitVec) (.head _)
    rw [show base 88 m + BitVec.ofNat 64 88 = rspOf st1.data from (BitVec.sub_add_cancel _ _).trans hsp.symm] at h4
    exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ((wordAt_ret h4.1).2.symm.trans h4.2))
  have hcs : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = m.regs.get64 r := fun r hr ↦ by
    cases r <;> cases hr
    · exact h1.1.regs .rbx _ rfl
    · exact h1.1.regs .rbp _ rfl
    · exact h1.1.regs .r12 _ rfl
    · exact h1.1.regs .r13 _ rfl
    · exact h1.1.regs .r14 _ rfl
    · exact h1.1.regs .r15 _ rfl
  have hrs : reg st1.data .rsi = reg m .rsi := h1.1.regs .rsi _ rfl
  have hrd : reg st1.data .rdx = reg m .rdx := h1.1.regs .rdx _ rfl
  rw [show st1 = ⟨st1.data, Kraken.label! adapterWriteStr⟩ from congrArg (fun q ↦ (⟨st1.data, q⟩ : MachineState)) h1.2.2]
  refine hws σ st1.data ⟨⟨H.callee (B := 0) (Sf := Sa) (by omega) rfl hst.run (hsp.trans b0.symm) hd1, hk.1 _ HA.error, hk.2 _ HA.borrow⟩, by rw [hsp]; exact htop,
    h1.1.regs .rdi _ rfl, by
      rw [hrs, hrd]
      exact H.callee_text (B := 0) (by omega) hst.run (hsp.trans b0.symm) htx⟩ n F fun n1 F1 r2 hF hb hq ↦ ?_
  obtain ⟨-, h4, h5⟩ := H.jump hSa hst.run hsp hrt hcs hd1 hb hq
  exact hret n1 F1 r2 hF h4 h5

/-- A leaf of a text's function: the text in RSI and RDX, the `Formatter` in RDI, no memory written. -/
private def okS (S1 : SState) : Bool :=
  decide (S1.reg .rsp = some (.ptr 0 0)) && decide (S1.reg .rdi = some (.reg .rsi)) && decide (S1.reg .rsi = some (.var 0)) &&
    decide (S1.reg .rdx = some (.var 1)) && [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun r ↦ decide (S1.reg r = some (.reg r))) &&
      writesWithin S1 []

/-- **A text's function** that jumps to `pad`. -/
private theorem text_argSpec {k o : Nat} {code : List Directive} {jt : List (Nat × Nat)} {S1 : SState} {f : Label} (hp : NativeRustcX64.Placed code k)
    (hf : Kraken.label! f = Host.addrOf (k + 0)) (hw : run code jt [] 0 (StrTo.txt o) = some [⟨[], S1, .out padSym⟩]) (hok : okS S1 = true) {p q l : BitVec 64}
    (hpad : ∀ σ, Through E padSym (PadStrPre rt S σ a top) (WriterPost rt S σ e a)) : ArgSpec E rt S e a top (textArg f o p q l) :=
  fun σ m ⟨HA, htop, hdi, hfm, ⟨⟨hm1, hn1, hq, hl⟩, hm2, hn2⟩, hfoot⟩ n F hret ↦ by
  have H := HA.toWriterBase
  have b0 : base 0 m = rspOf m := BitVec.sub_zero _
  have hz0 : ∀ {p : BitVec 64}, p = p + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  have h0 := H.start (B := 0) (Nat.zero_le _)
  have htv : TextAt σ S a m p (o + 16) := ⟨hn1, fun i hi ↦ hfoot _ (.inl (inRange_at hn1 hi))⟩
  simp only [okS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hok
  rw [show Kraken.label! (textArg f o p q l).fn = Host.addrOf (k + 0) from hf]
  refine H.walk (st := ⟨m, Host.addrOf (k + 0)⟩) (B := 0) (fl := []) (ws := []) (rs := [(p, o + 16)]) (wl := []) (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) h0 hp hw rfl (List.nil_sublist _)
    (fun r hr ↦ ?_) (fun j ↦ if j = 0 then q else l) 0 rfl nofun (by simp [g6, limS]) rfl ⟨b0.symm.trans hz0, hdi.trans hz0, trivial⟩ trivial trivial trivial
    ⟨WordAt.bytes hq, WordAt.bytes hl, trivial⟩ fun lf hlf st1 h1 hs hr ↦ ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact WriterBase.read_text h0.run (Nat.zero_lt_succ _) htv
  obtain rfl := List.mem_singleton.mp hlf
  have hr' := hr (H.step_os (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) hs (List.nil_sublist _) nofun)
  have hk := H.step_keep (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) h0 (List.nil_sublist _) hr' nofun
  have hd1 := h1.1.df.trans h0.df
  have hst := H.step (sv' := [(0, (retOf m).toBitVec)]) (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) h0 (List.nil_sublist _) hr' hd1 fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    exact .inl ⟨.head _, fun _ h ↦ absurd h List.not_mem_nil, Nat.le_refl _⟩
  have hsp : rspOf st1.data = rspOf m := ((h1.1.regs .rsp _ g1).trans hz0.symm).trans b0
  have hrt : retOf st1.data = retOf m := by
    have h4 := hst.saved (0, (retOf m).toBitVec) (.head _)
    rw [show base 0 m + BitVec.ofNat 64 0 = rspOf st1.data from (BitVec.add_zero _).trans (b0.trans hsp.symm)] at h4
    exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ((wordAt_ret h4.1).2.symm.trans h4.2))
  have hcs : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = m.regs.get64 r := fun r hr ↦ by
    refine h1.1.regs r (.reg r) (g5 r ?_)
    cases r <;> first | exact absurd hr (by decide) | simp
  have hrd : reg st1.data .rdi = reg m .rsi := h1.1.regs .rdi _ g2
  have hrs : reg st1.data .rsi = q := h1.1.regs .rsi _ g3
  have hrx : reg st1.data .rdx = l := h1.1.regs .rdx _ g4
  have hsp0 := hsp.trans b0.symm
  rw [show st1 = ⟨st1.data, Kraken.label! padSym⟩ from congrArg (fun q ↦ (⟨st1.data, q⟩ : MachineState)) h1.2.2]
  have ht := hfm.text
  refine hpad σ st1.data ⟨⟨H.callee (B := 0) (Sf := S) (by omega) rfl hst.run hsp0 hd1, hk.1 _ HA.error, hk.2 _ HA.borrow⟩, by rw [hsp]; exact htop, ?_, ?_⟩ n F
    fun n1 F1 r2 hF hb hq ↦ ?_
  · rw [hrd]
    refine ⟨H.read_word hst.run hfm.writer fun i hi ↦ ht.2 i (by omega), H.read_word hst.run hfm.table fun i hi ↦ ?_,
      H.read_word hst.run hfm.options fun i hi ↦ ?_, H.callee_text (B := 0) (by omega) hst.run hsp0 ht⟩
    · rw [show reg m .rsi + 8#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
      exact ht.2 (8 + i) (by omega)
    · rw [show reg m .rsi + 16#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
      exact ht.2 (16 + i) (by omega)
  · rw [hrs, hrx]
    exact H.callee_text (B := 0) (by omega) hst.run hsp0 ⟨hn2, fun i hi ↦ hfoot _ (.inr (inRange_at hn2 hi))⟩
  · obtain ⟨-, h4, h5⟩ := H.jump (Nat.le_refl _) hst.run hsp hrt hcs hd1 hb hq
    exact hret n1 F1 r2 hF h4 h5

/-- `<String as Display>::fmt`, and `<str as Display>::fmt` in `lean_vm_core` and in `verifier`. -/
@[expose] def stringFmtLabel : Label := "_RNvXsq_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt7Display3fmt.294"
@[expose, inherit_doc stringFmtLabel] def strCoreFmtLabel : Label := "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"
@[expose, inherit_doc stringFmtLabel] def strVerifierFmtLabel : Label := "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier"

section
variable {kf ks ka ki kg k : Nat} {Cm : Hrk.CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} (W : WriteCalls rt Cm U S0 e)
  (hC : WriterCode kf ks ka ki) (hg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code kg) (hS : 112 + S0 ≤ S) (p q n : BitVec 64)
include W hC hg hS

private theorem pad_all {D : Nat → Kept → MachineState → Prop} (K : Keeps rt Cm U I e top E D) (σ : RtState) :
    Through E padSym (PadStrPre rt S σ a top) (WriterPost rt S σ e a) :=
  pad_through (Sa := 112 + S0) hC.image (by omega) hS hg fun _ ↦ writeStr_through K W hC.image (Nat.le_refl _) hC.str hC.all hC.intr

/-- **A `String` is an argument of a message.** -/
theorem string_argOk (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code k) : ArgOk rt Cm U I S e (textArg stringFmtLabel 8 p q n) :=
  fun _ _ _ _ K ↦ text_argSpec hp (hp.label (j := 0) rfl) StrTo.s0 (by decide +kernel) (pad_all W hC hg hS K)

/-- **A `str` is an argument of a message**, with the function of `lean_vm_core`. -/
theorem strCore_argOk (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtStrCore.code k) : ArgOk rt Cm U I S e (textArg strCoreFmtLabel 0 p q n) :=
  fun _ _ _ _ K ↦ text_argSpec hp (hp.label (j := 0) rfl) StrTo.c0 (by decide +kernel) (pad_all W hC hg hS K)

/-- **A `str` is an argument of a message**, with the function of `verifier`. -/
theorem strVerifier_argOk (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtStrVerifier.code k) :
    ArgOk rt Cm U I S e (textArg strVerifierFmtLabel 0 p q n) :=
  fun _ _ _ _ K ↦ text_argSpec hp (hp.label (j := 0) rfl) StrTo.v0 (by decide +kernel) (pad_all W hC hg hS K)

end

end

#guard_axioms pad_through
#guard_axioms string_argOk
#guard_axioms strCore_argOk
#guard_axioms strVerifier_argOk

end ProverAsm.Runtime.Eprint
