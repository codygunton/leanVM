module

public import ProverAsm.Runtime.X64.Eprint.StrTo
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtRefString
import all ProverAsm.Runtime.X64.Eprint.RefStrWalks
import ProverAsm.Heavy

/-!
# `Display` of `&String` for the writer of `stderr`

- `refStringArg`: a `&String` as an argument of a message: the value at `p` holds the address `r` of a `String`, whose text is at `q` and `n` bytes long.
- **`refString_argOk`**: it is an argument of a message (`ArgOk`), like `string_argOk`.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverAsm.Runtime.X64.Fmt.Disp (padSym)

@[expose] public section

/-- `<&String as Display>::fmt` in `lean_vm_core`. -/
def refStringFmtLabel : Label :=
  "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtRNtNtCsgFX3jaOk65H_5alloc6string6StringNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- **A `&String` as an argument**: the value at `p` holds the address `r` of a `String`, which holds its text's address `q` at `8` and its length `n` at `16`. -/
def refStringArg (p r q n : BitVec 64) : Arg where
  val := p
  fn := refStringFmtLabel
  foot x := InRange p 8 x ∨ InRange r (8 + 16) x ∨ InRange q n.toNat x
  Is d := (Mapped d p 8 ∧ NoWrap p 8 ∧ WordAt d p 8 r.toNat) ∧
    ((Mapped d r (8 + 16) ∧ NoWrap r (8 + 16) ∧ WordAt d (r + BitVec.ofNat 64 8) 8 q.toNat ∧ WordAt d (r + BitVec.ofNat 64 (8 + 8)) 8 n.toNat) ∧
      Mapped d q n.toNat ∧ NoWrap q n.toNat)
  frame d d' h hf := by
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩, h8, h9⟩ := h
    have hp : ∀ i < 8, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ hf _ (.inl (inRange_at h2 hi))
    have hr : ∀ i < 8 + 16, d'.get? (r + BitVec.ofNat 64 i) = d.get? (r + BitVec.ofNat 64 i) := fun i hi ↦ hf _ (.inr (.inl (inRange_at h5 hi)))
    refine ⟨⟨fun i hi ↦ ?_, h2, h3.of_agree fun i hi ↦ ?_⟩, ⟨fun i hi ↦ ?_, h5, h6.of_agree fun i hi ↦ ?_, h7.of_agree fun i hi ↦ ?_⟩, fun i hi ↦ ?_, h9⟩
    · rw [hp i hi]
      exact h1 i hi
    · exact hp _ hi
    · rw [hr i hi]
      exact h4 i hi
    · rw [addr_add]
      exact hr _ (by omega)
    · rw [addr_add]
      exact hr _ (by omega)
    · rw [hf _ (.inr (.inr (inRange_at h9 hi)))]
      exact h8 i hi

end

public section

variable [Host] {rt : Runtime} {S Sa S0 : Nat} {S1 : SState} {a e : BitVec 64} {top : Nat} {E : Nat → Kept → MachineState → Prop}

/-- A leaf of the function: the text in RSI and RDX, the `Formatter` in RDI, no memory written. -/
private def okR (S1 : SState) : Bool :=
  decide (S1.reg .rsp = some (.ptr 0 0)) && decide (S1.reg .rdi = some (.reg .rsi)) && decide (S1.reg .rsi = some (.var 1)) &&
    decide (S1.reg .rdx = some (.var 2)) && [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun r ↦ decide (S1.reg r = some (.reg r))) &&
      writesWithin S1 []

/-- **`<&String as Display>::fmt`** jumps to `pad` with the text, from a `Formatter` without options. -/
private theorem ref_argSpec {k : Nat} {p r q l : BitVec 64} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtRefString.code k)
    (hf : Kraken.label! refStringFmtLabel = Host.addrOf (k + 0))
    (hw : run ProverX64V3Clmul.Runtime.FmtRefString.code ProverX64V3Clmul.Runtime.FmtRefString.jumpTargets [] 0 RefStr.entry = some [⟨[], S1, .out padSym⟩])
    (hok : okR S1 = true)
    (hpad : ∀ σ, Through E padSym (PadStrPre rt S σ a top) (WriterPost rt S σ e a)) : ArgSpec E rt S e a top (refStringArg p r q l) :=
  fun σ m ⟨HA, htop, hdi, hfm, ⟨⟨hm1, hn1, hw1⟩, ⟨hm2, hn2, hq, hl⟩, hm3, hn3⟩, hfoot⟩ n F hret ↦ by
  have H := HA.toWriterBase
  have b0 : base 0 m = rspOf m := BitVec.sub_zero _
  have hz0 : ∀ {p : BitVec 64}, p = p + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  have h0 := H.start (B := 0) (Nat.zero_le _)
  have htc : TextAt σ S a m p 8 := ⟨hn1, fun i hi ↦ hfoot _ (.inl (inRange_at hn1 hi))⟩
  have hts : TextAt σ S a m r (8 + 16) := ⟨hn2, fun i hi ↦ hfoot _ (.inr (.inl (inRange_at hn2 hi)))⟩
  simp only [okR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hok
  rw [show Kraken.label! (refStringArg p r q l).fn = Host.addrOf (k + 0) from hf]
  refine H.walk (st := ⟨m, Host.addrOf (k + 0)⟩) (B := 0) (fl := []) (ws := []) (rs := [(p, 8), (r, 8 + 16)]) (wl := []) (Nat.zero_le _)
    (fun _ h ↦ absurd h List.not_mem_nil) h0 hp hw rfl (List.nil_sublist _) (fun r' hr' ↦ ?_) (fun j ↦ if j = 0 then r else if j = 1 then q else l) 0 rfl nofun
    (by simp [g6, limS]) rfl ⟨b0.symm.trans hz0, hdi.trans hz0, trivial⟩ trivial trivial ⟨hz0 (p := r), trivial⟩
    ⟨WordAt.bytes (by rw [BitVec.add_zero]; exact hw1), WordAt.bytes hq, WordAt.bytes hl, trivial⟩ fun lf hlf st1 h1 hs hr ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact WriterBase.read_text h0.run (Nat.zero_lt_succ _) htc
    · exact WriterBase.read_text h0.run (Nat.zero_lt_succ _) hts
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
    exact H.callee_text (B := 0) (by omega) hst.run hsp0 ⟨hn3, fun i hi ↦ hfoot _ (.inr (.inr (inRange_at hn3 hi)))⟩
  · obtain ⟨-, h4, h5⟩ := H.jump (Nat.le_refl _) hst.run hsp hrt hcs hd1 hb hq
    exact hret n1 F1 r2 hF h4 h5

section
variable {kf ks ka ki kg k : Nat} {Cm : Hrk.CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} (W : WriteCalls rt Cm U S0 e)
  (hC : WriterCode kf ks ka ki) (hg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code kg) (hS : 112 + S0 ≤ S) (p r q n : BitVec 64)
include W hC hg hS

/-- **A `&String` is an argument of a message.** -/
theorem refString_argOk (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtRefString.code k) : ArgOk rt Cm U I S e (refStringArg p r q n) :=
  fun _ _ _ _ K ↦ ref_argSpec hp (hp.label (j := 0) rfl) RefStr.r0 (by decide +kernel) fun σ ↦
    pad_through (Sa := 112 + S0) hC.image (by omega) hS hg fun _ ↦ writeStr_through K W hC.image (Nat.le_refl _) hC.str hC.all hC.intr

end

end

#guard_axioms refString_argOk

end ProverAsm.Runtime.Eprint
