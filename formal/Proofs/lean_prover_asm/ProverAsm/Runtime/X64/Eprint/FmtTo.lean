module

public import ProverAsm.Runtime.X64.Eprint.WriteStr
public import ProverAsm.Runtime.X64.Fmt.Spec
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
import ProverAsm.Runtime.X64.Fmt.Write
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Eprint.FmtToWalks

/-!
# `core::fmt::write` with the writer for `stderr`

`Fmt/Write.lean` has the function for a `String`. Here its writer is the one for `stderr`, whose `write_str` can fail: the function then
returns the error at once. The message is a template of literals and of arguments without options, and each argument's function is a
premise (`ArgSpec`). `fmtTo_through`: the function gives `WriterPost`.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- **An argument of a message**: the address of its value and the function that formats it. `Is d` says that the memory `d` has the value,
with all that the function reads, and `foot` are the bytes that `Is` depends on. -/
structure Arg where
  val : BitVec 64
  fn : Label
  foot : BitVec 64 → Prop
  Is : DataMem → Prop
  frame : ∀ d d', Is d → (∀ p, foot p → d'.get? p = d.get? p) → Is d'

/-- **The `Formatter` at `f`** for the writer at `a`, without options: no width, no precision, a space to fill. -/
structure FormatterAt [Kraken.Labels] (σ : RtState) (S : Nat) (a : BitVec 64) (m : MachineData) (f : BitVec 64) : Prop where
  writer : WordAt m.dmem f 8 a.toNat
  table : WordAt m.dmem (f + 8#64) 8 (addrOf adapterVtable).toNat
  options : WordAt m.dmem (f + 16#64) 8 0x60000020
  text : TextAt σ S a m f 24

/-- **The entry of an argument's function**: the value at RDI, the `Formatter` at RSI. -/
def ArgPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (top : Nat) (x : Arg) (m : MachineData) : Prop :=
  WriterAt rt S σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = x.val ∧ FormatterAt σ S a m (reg m .rsi) ∧ x.Is m.dmem ∧
    ∀ p, x.foot p → Unwritten σ S (writerRegions a) m p

/-- **The contract of an argument's function**, for the ends `E`. -/
def ArgSpec [Host] (E : Nat → Kept → MachineState → Prop) (rt : Runtime) (S : Nat) (e a : BitVec 64) (top : Nat) (x : Arg) : Prop :=
  ∀ σ, Through E x.fn (ArgPre rt S σ a top x) (WriterPost rt S σ e a)

/-- The address of the argument `i`. -/
def argAt (A : BitVec 64) (i : Nat) : BitVec 64 := A + BitVec.ofNat 64 (16 * i)

/-- **What is left of a message**: the template's pieces `ps` from `q`, and the arguments `xs`, the first of them the argument `i` of the
arguments at `A`. -/
structure Rest [Kraken.Labels] (σ : RtState) (S : Nat) (a : BitVec 64) (m : MachineData) (A q : BitVec 64) (i : Nat) (ps : List FmtPiece)
    (xs : List Arg) : Prop where
  tpl : BytesAt m.dmem q (fmtTemplate ps)
  tplText : TextAt σ S a m q (fmtTemplate ps).length
  ok : ∀ p ∈ ps, p.ok = true
  count : fmtArgCount ps ≤ xs.length
  words : ∀ j x, xs[j]? = some x → WordAt m.dmem (argAt A (i + j)) 8 x.val.toNat ∧ WordAt m.dmem (argAt A (i + j) + 8#64) 8 (addrOf x.fn).toNat ∧
    TextAt σ S a m (argAt A (i + j)) 16
  is : ∀ x ∈ xs, x.Is m.dmem ∧ ∀ p, x.foot p → Unwritten σ S (writerRegions a) m p

/-- **The entry of `core::fmt::write`** for the writer at `a`, with the pieces `ps` and the arguments `xs`. -/
def FmtToPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (top : Nat) (ps : List FmtPiece) (xs : List Arg)
    (m : MachineData) : Prop :=
  WriterAt rt S σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = a ∧ reg m .rsi = addrOf adapterVtable ∧ (reg m .rcx).toNat % 2 = 0 ∧
    Rest σ S a m (reg m .rcx) (reg m .rdx) 0 ps xs

end

namespace FmtTo

open ProverX64V3Clmul.Runtime.FmtWrite (code jumpTargets)
open ProverAsm.Runtime.X64.Fmt.Write (fst fst_eq fst_zero bytes_drop bytes_arg bytes_take)

public section

/-- The words on the frame, `i` arguments written. -/
@[expose] def svs [Kraken.Labels] (m0 : MachineData) (i : Nat) : List (Nat × BitVec 64) :=
  [(64, reg m0 .rbx), (72, reg m0 .r12), (80, reg m0 .r13), (88, reg m0 .r14), (96, reg m0 .r15), (104, reg m0 .rbp), (112, (retOf m0).toBitVec),
    (16, addrOf adapterWriteStr), (48, addrOf adapterVtable), (56, BitVec.ofNat 64 i)]

variable [Host] {rt : Runtime} {S Sa : Nat} {σ0 σ : RtState} {a e A : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The state in the function's body**, `i` arguments written. -/
structure At (rt : Runtime) (S : Nat) (σ0 : RtState) (a : BitVec 64) (m0 : MachineData) (A : BitVec 64) (i : Nat) (σ : RtState) (m : MachineData) :
    Prop where
  st : St 112 (svs m0 i) rt S σ0 a m0 σ m
  rsp : reg m .rsp = base 112 m0 + 8#64
  rbp : reg m .rbp = base 112 m0 + 104#64
  r14 : reg m .r14 = a
  rbx : reg m .rbx = A

/-- The writer has no error, and `stderr` is not borrowed. -/
@[expose] def Clean [Kraken.Labels] (a : BitVec 64) (d : DataMem) : Prop := WordAt d (a + 8#64) 8 0 ∧ WordAt d (addrOf stderrLabel + 16#64) 8 0

/-! ## Values -/

omit [Host] in
private theorem byte_word {d : DataMem} {q : BitVec 64} {u : UInt8} (h : d.get? q = some u) : WordAt d q 1 u.toNat := by
  have hu := UInt8.toNat_lt u
  have hx : (BitVec.ofNat 64 u.toNat).toNat = u.toNat := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [← hx]
  refine wordAt_of_bytes (by rw [hx]; omega) fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero _, h]
  simp [byteOf, hx]

omit [Host] in
private theorem zx8 [Kraken.Labels] {env : Env} {x : Sym} {b : Nat} (h : x.eval env = BitVec.ofNat 64 b) (hb : b < 256) :
    (Sym.un (.zext .W8) .W32 x).eval env = BitVec.ofNat 64 b := by
  show (((((x.eval env).setWidth 8).setWidth 32).setWidth 64) : BitVec 64) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The first byte of a template, loaded. -/
private theorem first {d : DataMem} {q : BitVec 64} {ps : List FmtPiece} (h : BytesAt d q (fmtTemplate ps)) : WordAt d q 1 (fst ps).toNat := by
  obtain ⟨l, hl⟩ := fst_eq ps
  rw [hl] at h
  have := h 0 (Nat.zero_lt_succ _)
  rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero _] at this
  exact byte_word this

omit [Host] in
private theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' → AllOf P (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

omit [Host] in
private theorem svs_off [Kraken.Labels] {i : Nat} : ∀ q ∈ svs m0 i, q.1 ≤ 112 ∧ 16 ≤ q.1 ∧ (q.1 = 16 ∨ 48 ≤ q.1) ∧ (q.1 ≠ 56 → ∀ i', q ∈ svs m0 i') ∧
    (q.1 = 56 → q.2 = BitVec.ofNat 64 i) ∧ (q.1 ≤ 48 ∨ q.1 = 56 ∨ 64 ≤ q.1) := fun q hq ↦ by
  simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [svs]

omit [Host] in
/-- Part of a text. -/
private theorem text_sub [Kraken.Labels] {m : MachineData} {q : BitVec 64} {n o j : Nat} (h : TextAt σ0 S a m q n) (ho : o + j ≤ n) :
    TextAt σ0 S a m (q + BitVec.ofNat 64 o) j := by
  refine ⟨?_, fun i hi ↦ by rw [addr_add]; exact h.2 _ (by omega)⟩
  have h1 := h.1
  unfold NoWrap at h1 ⊢
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0]
    exact Nat.le_of_lt (BitVec.isLt _)
  · rw [toNat_add_of_lt (by omega)]
    omega

section
variable (H : WriterBase rt S σ0 a m0) (hz : WriterImage) (hS : 112 ≤ S)
include H hS

/-- The state after a walk that left the function's words. -/
private theorem At.leaf {i : Nat} {m m1 : MachineData} {fl : List (Nat × Nat)} (h : At rt S σ0 a m0 A i σ m)
    (hr : Run rt σ σ (StepW 112 fl [] [] m0) m m1) (hfl : ∀ r ∈ fl, r.2 ≤ 8 ∨ 24 ≤ r.1 ∧ r.2 ≤ 48) (hd : m1.df = false)
    (h1 : reg m1 .rsp = base 112 m0 + 8#64) (h2 : reg m1 .rbp = base 112 m0 + 104#64) (h3 : reg m1 .r14 = a) (h4 : reg m1 .rbx = A) :
    At rt S σ0 a m0 A i σ m1 :=
  ⟨H.step hS (fun r hr ↦ by have := hfl r hr; omega) h.st (List.nil_sublist _) hr hd fun q hq ↦
    .inl ⟨hq, fun r hr ↦ by have := hfl r hr; have := svs_off q hq; omega, (svs_off q hq).1⟩, h1, h2, h3, h4⟩

include hz in
/-- **A walk of the body.** -/
private theorem awalk (hp : NativeRustcX64.Placed code k) {i : Nat} {st : MachineState} (h : At rt S σ0 a m0 A i σ st.data)
    {rs : List (BitVec 64 × Nat)} {szs cuts : List Nat} {fl : List (Nat × Nat)} {n : Nat} {regs : List (Reg64 × Sym)} {als : List (Sym × Nat × Int)}
    {kn : List Write} {lv : List Leaf} (hw : run code jumpTargets cuts n (cut szs (bodyR ++ regs) als (body ++ kn)) = some lv)
    (hpc : st.pc = Host.addrOf (k + n)) (hrs : ∀ r ∈ rs, ReadAt S a m0 st.data r) (hszs : szs = rs.map (·.2)) (hfl : ∀ r ∈ fl, r.2 ≤ 112)
    (vs : Nat → BitVec 64) (hvs : vs 0 = BitVec.ofNat 64 i) (j : Nat) (hret : rets j lv = true)
    (hlim : lv.all (fun lf ↦ writesWithin lf.S (limS fl [])) = true)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ st.data.regs.get64 p.1 = p.2.eval (envS 112 m0 [] ((addrOf adapterVtable + 24#64, 8) :: rs) st.data vs (Host.addrOf (k + j)).toBitVec)) regs)
    (hals : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (envS 112 m0 [] ((addrOf adapterVtable + 24#64, 8) :: rs) st.data vs (Host.addrOf (k + j)).toBitVec) =
      (envS 112 m0 [] ((addrOf adapterVtable + 24#64, 8) :: rs) st.data vs (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) als)
    (hkn : AllOf (fun w : Write ↦ ∀ i < w.n, st.data.dmem.get? ((envS 112 m0 [] ((addrOf adapterVtable + 24#64, 8) :: rs) st.data vs (Host.addrOf (k + j)).toBitVec).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (envS 112 m0 [] ((addrOf adapterVtable + 24#64, 8) :: rs) st.data vs (Host.addrOf (k + j)).toBitVec)) i)) kn)
    {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (envS 112 m0 [] ((addrOf adapterVtable + 24#64, 8) :: rs) st.data vs (Host.addrOf (k + j)).toBitVec) k st' →
      Run rt σ σ (StepW 112 fl [] [] m0) st.data st'.data → KeepW a st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hv : (addrOf adapterVtable + 24#64, addrOf adapterWriteStr) ∈ writerWords := by simp [writerWords]
  have hT : addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24) = addrOf adapterVtable := by
    rw [BitVec.add_assoc, show (24#64 + BitVec.ofInt 64 (-24) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have k1 : ∀ i < 8, st.data.dmem.get? (addrOf adapterVtable + 24#64 + BitVec.ofNat 64 (0 + i)) = some (byteOf (addrOf adapterWriteStr) i) :=
    WordAt.bytes (x := addrOf adapterWriteStr) (by
      rw [show addrOf adapterVtable + 24#64 + BitVec.ofNat 64 0 = addrOf adapterVtable + 24#64 from BitVec.add_zero _]
      exact H.read_word h.st.run (H.words _ hv).1 (H.words _ hv).2)
  have k2 : ∀ i < 8, st.data.dmem.get? (base 112 m0 + BitVec.ofNat 64 (16 + i)) = some (byteOf (addrOf adapterWriteStr) i) :=
    WordAt.bytes (h.st.saved (16, addrOf adapterWriteStr) (by simp [svs]))
  have k3 : ∀ i < 8, st.data.dmem.get? (base 112 m0 + BitVec.ofNat 64 (48 + i)) = some (byteOf (addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24)) i) := by
    rw [hT]
    exact WordAt.bytes (h.st.saved (48, addrOf adapterVtable) (by simp [svs]))
  have k4 : ∀ i < 8, st.data.dmem.get? (base 112 m0 + BitVec.ofNat 64 (56 + i)) = some (byteOf (vs 0) i) := by
    rw [hvs]
    exact WordAt.bytes (h.st.saved (56, BitVec.ofNat 64 i) (by simp [svs]))
  refine H.walk (fl := fl) (ws := []) (rs := (addrOf adapterVtable + 24#64, 8) :: rs) (wl := []) hS hfl h.st hp hw hpc (List.nil_sublist _)
    (fun r hr ↦ ?_) vs j hret nofun hlim (by rw [hszs]; rfl) ⟨h.rsp, h.rbp, hregs⟩ trivial trivial hals ⟨k1, k2, k3, k4, hkn⟩ fun lf hlf st' h1 h2 h3 ↦ ?_
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact WriterBase.read_text h.st.run (by decide) ⟨hz.words _ hv, (H.words _ hv).2⟩
    · exact hrs r hr
  · have h4 := h3 (H.step_os hS hfl h2 (List.nil_sublist _) nofun)
    exact cont lf hlf st' h1 h4 (H.step_keep hS hfl h.st (List.nil_sublist _) h4 nofun)

omit H hS in
/-- What a leaf that pops the caller's registers has. -/
private theorem done {i : Nat} {F : Kept} {st st1 : MachineState} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {lf : Leaf}
    (h : At rt S σ0 a m0 A i σ st.data) (hl : lf.Holds (envS 112 m0 [] rs st.data vs ret) k st1)
    (hr : Run rt σ0 σ (WrF S a m0) m0 st1.data)
    (h1 : lf.S.reg .rbx = some (.load 0 64 8) ∧ lf.S.reg .r12 = some (.load 0 72 8) ∧ lf.S.reg .r13 = some (.load 0 80 8) ∧
      lf.S.reg .r14 = some (.load 0 88 8) ∧ lf.S.reg .r15 = some (.load 0 96 8) ∧ lf.S.reg .rbp = some (.load 0 104 8) ∧
      lf.S.reg .rsp = some (.ptr 0 (112 + 8 : Nat))) (hs : lf.stop = .ret (.load 0 112 8))
    (hb : WordAt st1.data.dmem (addrOf stderrLabel + 16#64) 8 0)
    (hx : (reg st1.data .rax).setWidth 8 = 0#8 ∧ WordAt st1.data.dmem (a + 8#64) 8 0 ∨
      (reg st1.data .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt st1.data.dmem (a + 8#64) 8 w.toNat) ∧ FailedWrite e F) :
    BackFrom m0 st1 ∧ WriterPost rt S σ0 e a F m0 st1.data := by
  refine ⟨h.st.back hl h1.2.2.2.2.2.2 hs (by simp [svs]), WriterBase.post hr (fun r hr ↦ ?_) (hl.1.df.trans h.st.df) hb hx⟩
  have hm := hl.1
  cases r <;> cases hr
  · exact (hm.regs .rbx _ h1.1).trans (h.st.load (q := (64, reg m0 .rbx)) (by simp [svs]))
  · exact (hm.regs .rbp _ h1.2.2.2.2.2.1).trans (h.st.load (q := (104, reg m0 .rbp)) (by simp [svs]))
  · exact (hm.regs .r12 _ h1.2.1).trans (h.st.load (q := (72, reg m0 .r12)) (by simp [svs]))
  · exact (hm.regs .r13 _ h1.2.2.1).trans (h.st.load (q := (80, reg m0 .r13)) (by simp [svs]))
  · exact (hm.regs .r14 _ h1.2.2.2.1).trans (h.st.load (q := (88, reg m0 .r14)) (by simp [svs]))
  · exact (hm.regs .r15 _ h1.2.2.2.2.1).trans (h.st.load (q := (96, reg m0 .r15)) (by simp [svs]))

variable {E : Kept → MachineState → Prop} {F : Kept} (hp : NativeRustcX64.Placed code k)
  (hret : ∀ r, BackFrom m0 r → WriterPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E F) r)
include hz hp hret

/-- **The next piece, or the end.** -/
private theorem next25 {i : Nat} {st : MachineState} {q : BitVec 64} {ps : List FmtPiece} {xs : List Arg} (hpc : st.pc = Host.addrOf (k + 25))
    (h : At rt S σ0 a m0 A i σ st.data) (hc : Clean a st.data.dmem) (hq : reg st.data .r12 = q) (hR : Rest σ0 S a m0 A q i ps xs)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 30) → At rt S σ0 a m0 A i σ st'.data → Clean a st'.data.dmem → reg st'.data .r13 = q →
      reg st'.data .rax = BitVec.ofNat 64 (fst ps).toNat → ps ≠ [] → Eventually (step1 Host.exe) (E F) st') :
    Eventually (step1 Host.exe) (E F) st := by
  have hb := UInt8.toNat_lt (fst ps)
  have ht : TextAt σ0 S a m0 q 1 := by
    obtain ⟨l, hl⟩ := fst_eq ps
    have := text_sub (o := 0) (j := 1) hR.tplText (by rw [hl, List.length_cons]; omega)
    rwa [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero _] at this
  have hw1 : WordAt st.data.dmem q 1 (fst ps).toNat := H.read_word h.st.run (first hR.tpl) ht.2
  have hv : ∀ ret, (Sym.load 2 0 1).eval (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8), (q, 1)] st.data (fun _ ↦ BitVec.ofNat 64 i) ret) =
      BitVec.ofNat 64 (fst ps).toNat := fun ret ↦ load_eval (a := q) (BitVec.add_zero _) hw1
  refine awalk H hz hS hp h (rs := [(q, 1)]) (fl := [(0, 8)]) (kn := []) w25 hpc (fun r hr ↦ ?_) rfl (by decide)
    (fun _ ↦ BitVec.ofNat 64 i) rfl 0 rfl (by decide +kernel) ⟨hq.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial fun lf hlf st1 h1 hr hk ↦ ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact WriterBase.read_text h.st.run (by decide) ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · obtain ⟨g1, g2⟩ := done (e := e) (F := F) h h1 (h.st.run.trans (hr.mono fun p ↦ H.step_wr hS (by decide) (List.nil_sublist _)))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (hk.2 _ hc.2) (.inl ⟨by rw [show reg st1.data .rax = 0#64 from h1.1.regs .rax _ rfl]; rfl, hk.1 _ hc.1⟩)
    exact hret st1 g1 g2
  · have h2 := h1.2.1.1
    beta_reduce at h2
    rw [zero8, zx8 (hv _) hb, decide_eq_false_iff_not] at h2
    refine cont st1 h1.2.2 (At.leaf H hS h hr (by decide) (h1.1.df.trans h.st.df) (h1.1.regs .rsp _ rfl) (h1.1.regs .rbp _ rfl)
      ((h1.1.regs .r14 _ rfl).trans h.r14) ((h1.1.regs .rbx _ rfl).trans h.rbx)) ⟨hk.1 _ hc.1, hk.2 _ hc.2⟩
      ((h1.1.regs .r13 _ rfl).trans (BitVec.add_zero _)) ((h1.1.regs .rax _ rfl).trans (zx8 (hv _) hb)) ?_
    rintro rfl
    exact h2 rfl

end

/-! ## The pieces -/

omit [Host] in
/-- The message after a literal. -/
private theorem rest_lit [Kraken.Labels] {q : BitVec 64} {i : Nat} {bs : List UInt8} {ps : List FmtPiece} {xs : List Arg}
    (h : Rest σ0 S a m0 A q i (.lit bs :: ps) xs) : Rest σ0 S a m0 A (q + BitVec.ofNat 64 (1 + bs.length)) i ps xs := by
  have e : fmtTemplate (.lit bs :: ps) = (UInt8.ofNat bs.length :: bs) ++ fmtTemplate ps := rfl
  have hl : (UInt8.ofNat bs.length :: bs).length = 1 + bs.length := by rw [List.length_cons, Nat.add_comm]
  have h1 := h.tpl
  have h2 := h.tplText
  rw [e] at h1 h2
  rw [List.length_append, hl] at h2
  have h3 := bytes_drop h1
  rw [hl] at h3
  exact ⟨h3, text_sub h2 (Nat.le_refl _), fun p hp ↦ h.ok p (.tail _ hp), h.count, h.words, h.is⟩

omit [Host] in
/-- The message after an argument. -/
private theorem rest_arg [Kraken.Labels] {q : BitVec 64} {i : Nat} {ps : List FmtPiece} {x : Arg} {xs : List Arg}
    (h : Rest σ0 S a m0 A q i (.arg :: ps) (x :: xs)) : Rest σ0 S a m0 A (q + BitVec.ofNat 64 1) (i + 1) ps xs := by
  have h2 := h.tplText
  rw [show (fmtTemplate (.arg :: ps)).length = 1 + (fmtTemplate ps).length by
    rw [show fmtTemplate (.arg :: ps) = 0xc0 :: fmtTemplate ps from rfl, List.length_cons, Nat.add_comm]] at h2
  refine ⟨bytes_arg h.tpl, text_sub h2 (Nat.le_refl _), fun p hp ↦ h.ok p (.tail _ hp), Nat.le_of_succ_le_succ h.count, fun j y hy ↦ ?_,
    fun y hy ↦ h.is y (.tail _ hy)⟩
  have := h.words (j + 1) y (by rwa [List.getElem?_cons_succ])
  rwa [show i + (j + 1) = i + 1 + j by omega] at this

omit [Host] in
private theorem msb8 [Kraken.Labels] {env : Env} {b : Nat} (h : (Sym.reg .rax).eval env = BitVec.ofNat 64 b) (hb : b < 128) :
    (SBool.msb .W8 (.bin .and .W8 (.reg .rax) (.reg .rax))).eval env = false := by
  have h1 : (SBool.msb .W8 (.bin .and .W8 (.reg .rax) (.reg .rax))).eval env =
      ((((((Sym.reg .rax).eval env).setWidth 8 &&& ((Sym.reg .rax).eval env).setWidth 8).setWidth 64).setWidth 8 : BitVec 8)).msb := rfl
  rw [h1, h, BitVec.and_self, BitVec.msb_eq_decide, decide_eq_false_iff_not]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section
variable {E : Nat → Kept → MachineState → Prop} {top : Nat} (H : WriterBase rt S σ0 a m0) (hz : WriterImage) (hS : 112 + Sa ≤ S)
  (hp : NativeRustcX64.Placed code k) {F0 : Kept}
include H hz hS hp

/-- **After `write_str`**: its error, or the next piece. -/
private theorem from39 {i n1 : Nat} {F1 : Kept} {σ' : RtState} {r : MachineState} (hle : F0.Le F1)
    (hret : ∀ n F r, F0.Le F → BackFrom m0 r → WriterPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E n F) r)
    (hpc : r.pc = Host.addrOf (k + 39)) (hA2 : At rt S σ0 a m0 A i σ' r.data)
    (q7 : WordAt r.data.dmem (addrOf stderrLabel + 16#64) 8 0)
    (q8 : (reg r.data .rax).setWidth 8 = 0#8 ∧ WordAt r.data.dmem (a + 8#64) 8 0 ∨
      (reg r.data .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt r.data.dmem (a + 8#64) 8 w.toNat) ∧ FailedWrite e F1)
    (after : ∀ st', st'.pc = Host.addrOf (k + 25) → At rt S σ0 a m0 A i σ' st'.data → Clean a st'.data.dmem →
      reg st'.data .r12 = reg r.data .r15 + reg r.data .r12 → Eventually (step1 Host.exe) (E n1 F1) st') :
    Eventually (step1 Host.exe) (E n1 F1) r := by
  have hS' : 112 ≤ S := by omega
  refine awalk H hz hS' hp hA2 (rs := []) (fl := [(0, 8)]) (regs := []) (kn := []) w39 hpc nofun rfl (by decide)
    (fun _ ↦ BitVec.ofNat 64 i) rfl 0 rfl (by decide +kernel) trivial trivial trivial fun lf hlf st3 h3 hr3 hk3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h4 := eval_of_not_true h3.2.1.1
    rw [zero8, decide_eq_false_iff_not] at h4
    obtain ⟨g1, ⟨w, g2, g3⟩, g4⟩ := q8.resolve_left fun h ↦ h4 h.1
    obtain ⟨g5, g6⟩ := done (e := e) (F := F1) hA2 h3 (hA2.st.run.trans (hr3.mono fun p ↦ H.step_wr hS' (by decide) (List.nil_sublist _)))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (hk3.2 _ q7) (.inr ⟨by
        rw [show reg st3.data .rax = (Sym.bin .merge .W8 (.reg .rax) (.lit 1)).eval _ from h3.1.regs .rax _ rfl, merge8]
        decide, ⟨w, g2, hk3.1 _ g3⟩, g4⟩)
    exact hret _ _ st3 hle g5 g6
  · have h4 := eval_of_not_false h3.2.1.1
    rw [zero8, decide_eq_true_eq] at h4
    have g1 := (q8.resolve_right fun h ↦ h.1 h4).2
    exact after st3 h3.2.2 (At.leaf H hS' hA2 hr3 (by decide) (h3.1.df.trans hA2.st.df) (h3.1.regs .rsp _ rfl) (h3.1.regs .rbp _ rfl)
      ((h3.1.regs .r14 _ rfl).trans hA2.r14) ((h3.1.regs .rbx _ rfl).trans hA2.rbx)) ⟨hk3.1 _ g1, hk3.2 _ q7⟩ ((h3.1.regs .r12 _ rfl).trans add64)

/-- **After an argument's function**: its error, or the next piece, one more argument written. -/
private theorem from120 {i n1 : Nat} {F1 : Kept} {σ' : RtState} {r : MachineState} (hle : F0.Le F1)
    (hret : ∀ n F r, F0.Le F → BackFrom m0 r → WriterPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E n F) r)
    (hpc : r.pc = Host.addrOf (k + 120)) (hA2 : At rt S σ0 a m0 A i σ' r.data) (h15 : reg r.data .r15 = BitVec.ofNat 64 i)
    (q7 : WordAt r.data.dmem (addrOf stderrLabel + 16#64) 8 0)
    (q8 : (reg r.data .rax).setWidth 8 = 0#8 ∧ WordAt r.data.dmem (a + 8#64) 8 0 ∨
      (reg r.data .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt r.data.dmem (a + 8#64) 8 w.toNat) ∧ FailedWrite e F1)
    (after : ∀ st', st'.pc = Host.addrOf (k + 25) → At rt S σ0 a m0 A (i + 1) σ' st'.data → Clean a st'.data.dmem →
      reg st'.data .r12 = reg r.data .r12 → Eventually (step1 Host.exe) (E n1 F1) st') :
    Eventually (step1 Host.exe) (E n1 F1) r := by
  have hS' : 112 ≤ S := by omega
  refine awalk H hz hS' hp hA2 (rs := []) (fl := [(56, 64)]) (regs := []) (kn := []) w120 hpc nofun rfl (by decide)
    (fun _ ↦ BitVec.ofNat 64 i) rfl 0 rfl (by decide +kernel) trivial trivial trivial fun lf hlf st3 h3 hr3 hk3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h4 := eval_of_not_true h3.2.1.1
    rw [zero8, decide_eq_false_iff_not] at h4
    obtain ⟨g1, ⟨w, g2, g3⟩, g4⟩ := q8.resolve_left fun h ↦ h4 h.1
    obtain ⟨g5, g6⟩ := done (e := e) (F := F1) hA2 h3 (hA2.st.run.trans (hr3.mono fun p ↦ H.step_wr hS' (by decide) (List.nil_sublist _)))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (hk3.2 _ q7) (.inr ⟨by
        rw [show reg st3.data .rax = (Sym.bin .merge .W8 (.reg .rax) (.lit 1)).eval _ from h3.1.regs .rax _ rfl, merge8]
        decide, ⟨w, g2, hk3.1 _ g3⟩, g4⟩)
    exact hret _ _ st3 hle g5 g6
  · have h4 := eval_of_not_false h3.2.1.1
    rw [zero8, decide_eq_true_eq] at h4
    have g1 := (q8.resolve_right fun h ↦ h.1 h4).2
    have hc3 : WordAt st3.data.dmem (base 112 m0 + BitVec.ofNat 64 56) 8 (BitVec.ofNat 64 (i + 1)).toNat := by
      have := word_written h3.1 (r := 0) (o := 56) (n := 8) (b := base 112 m0) (sz := 120) (v := .bin .add .W64 (.reg .r15) (.lit 1)) rfl (by decide)
        (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rw [add64] at this
      have h5 : WordAt st3.data.dmem (base 112 m0 + BitVec.ofNat 64 56) 8 (reg r.data .r15 + 1#64).toNat := this
      rwa [h15, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add _ _).symm] at h5
    have hst4 : St 112 (svs m0 (i + 1)) rt S σ0 a m0 σ' st3.data := H.step hS' (by decide) hA2.st (List.nil_sublist _) hr3 (h3.1.df.trans hA2.st.df) fun q hq ↦ by
      have h5 := svs_off q hq
      by_cases h6 : q.1 = 56
      · refine .inr ?_
        rw [h6, h5.2.2.2.2.1 h6]
        exact hc3
      · refine .inl ⟨h5.2.2.2.1 h6 i, fun r hr ↦ ?_, h5.1⟩
        rw [List.mem_singleton.mp hr]
        show q.1 + 8 ≤ 56 ∨ 64 ≤ q.1
        omega
    exact after st3 h3.2.2 ⟨hst4, h3.1.regs .rsp _ rfl, h3.1.regs .rbp _ rfl,
      (h3.1.regs .r14 _ rfl).trans hA2.r14, (h3.1.regs .rbx _ rfl).trans hA2.rbx⟩ ⟨hk3.1 _ g1, hk3.2 _ q7⟩ (h3.1.regs .r12 _ rfl)

/-- **A literal**: the call of `write_str` for its bytes. -/
private theorem stepLit (hws : ∀ σ, Through E adapterWriteStr (fun m ↦ WriterAt rt Sa σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = a ∧
      TextAt σ Sa a m (reg m .rsi) (reg m .rdx).toNat) (WriterPost rt Sa σ e a)) {bs : List UInt8}
    (htop : (rspOf m0).toNat ≤ top) {i n : Nat} {ps : List FmtPiece} {xs : List Arg} {q : BitVec 64} {F : Kept} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 30)) (h : At rt S σ0 a m0 A i σ st.data) (hc : Clean a st.data.dmem) (hq : reg st.data .r13 = q)
    (hax : reg st.data .rax = BitVec.ofNat 64 (fst (.lit bs :: ps)).toNat) (hR : Rest σ0 S a m0 A q i (.lit bs :: ps) xs)
    (cont : ∀ n1 F1 σ' r, F.Le F1 → r.pc = Host.addrOf (k + 39) → At rt S σ0 a m0 A i σ' r.data →
      WordAt r.data.dmem (addrOf stderrLabel + 16#64) 8 0 →
      ((reg r.data .rax).setWidth 8 = 0#8 ∧ WordAt r.data.dmem (a + 8#64) 8 0 ∨
        (reg r.data .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt r.data.dmem (a + 8#64) 8 w.toNat) ∧ FailedWrite e F1) →
      reg r.data .r15 = BitVec.ofNat 64 bs.length → reg r.data .r12 = q + 1#64 → Eventually (step1 Host.exe) (E n1 F1) r) :
    Eventually (step1 Host.exe) (E n F) st := by
  have hS' : 112 ≤ S := by omega
  have hR0 := H.call.1.1.1
  refine awalk H hz hS' hp h (rs := []) (fl := [(0, 8), (40, 48)]) (regs := []) (kn := []) w30 hpc nofun rfl (by decide)
    (fun _ ↦ BitVec.ofNat 64 i) rfl 39 rfl (by decide +kernel) trivial trivial trivial fun lf hlf st1 h1 hr hk ↦ ?_
  have hd1 := h1.1.df.trans h.st.df
  have hc1 : Clean a st1.data.dmem := ⟨hk.1 _ hc.1, hk.2 _ hc.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have hb := of_decide_eq_true (hR.ok (.lit bs) (.head _))
  have hbn : (fst (.lit bs :: ps)).toNat = bs.length := by
    show (UInt8.ofNat bs.length).toNat = _
    rw [UInt8.toNat_ofNat']
    omega
  rw [hbn] at hax
  have hm := msb8 (env := envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8)] st.data (fun _ ↦ BitVec.ofNat 64 i) (Host.addrOf (k + 39)).toBitVec) hax hb.2
  rcases hlf with rfl | rfl | rfl | rfl
  · exact absurd (hm.symm.trans h1.2.1.2.1) Bool.false_ne_true
  · exact absurd (hm.symm.trans h1.2.1.2.2.1) Bool.false_ne_true
  · exact absurd (hm.symm.trans h1.2.1.2.2.1) Bool.false_ne_true
  have hsp : reg st1.data .rsp = base 112 m0 := (h1.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hst1 : St 112 (svs m0 i) rt S σ0 a m0 σ st1.data := H.step hS' (by decide) h.st (List.nil_sublist _) hr hd1 fun q hq ↦
    .inl ⟨hq, fun r hr ↦ by
      have := svs_off q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only <;> omega, (svs_off q hq).1⟩
  have hzx := zx8 (env := envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8)] st.data (fun _ ↦ BitVec.ofNat 64 i) (Host.addrOf (k + 39)).toBitVec) (x := .reg .rax) hax (by omega)
  have hdi : reg st1.data .rdi = a := (h1.1.regs .rdi _ rfl).trans h.r14
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 bs.length := (h1.1.regs .rdx _ rfl).trans hzx
  have h15 : reg st1.data .r15 = BitVec.ofNat 64 bs.length := (h1.1.regs .r15 _ rfl).trans hzx
  have hsi : reg st1.data .rsi = q + 1#64 := ((h1.1.regs .rsi _ rfl).trans add64).trans (congrArg (· + 1#64) hq)
  have h12 : reg st1.data .r12 = q + 1#64 := ((h1.1.regs .r12 _ rfl).trans add64).trans (congrArg (· + 1#64) hq)
  have hbl : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat]
    omega
  have htx : TextAt σ0 S a m0 (q + BitVec.ofNat 64 1) bs.length := text_sub hR.tplText (by
    rw [show (fmtTemplate (.lit bs :: ps)).length = bs.length + (fmtTemplate ps).length + 1 by
      rw [show fmtTemplate (.lit bs :: ps) = UInt8.ofNat bs.length :: (bs ++ fmtTemplate ps) from rfl, List.length_cons, List.length_append]]
    omega)
  have hsp1 : (rspOf st1.data).toNat = (rspOf m0).toNat - 112 := by
    rw [show rspOf st1.data = _ from hsp]
    exact toNat_sub_of_le (Nat.le_trans hS' hR0)
  rw [show st1 = ⟨st1.data, Kraken.label! adapterWriteStr⟩ from congrArg (fun p ↦ (⟨st1.data, p⟩ : MachineState)) h1.2.2.1]
  refine hws σ st1.data ⟨⟨H.callee hS (by decide) hst1.run hsp hd1, hc1.1, hc1.2⟩, by omega, hdi, by
    rw [hsi, hdx, hbl]
    exact H.callee_text hS hst1.run hsp htx⟩ n F fun n1 F1 r hF hr1 ⟨⟨σ', q1, q2, q3, q4⟩, q5, q6, q7, q8⟩ ↦ ?_
  have hst2 := H.called hS hst1 hsp (fun _ h ↦ h) q1 q2 q3 q4 q6 q5 fun q hq ↦ (svs_off q hq).1
  have hreg := q1.1.1
  have hA2 : At rt S σ0 a m0 A i σ' r.data := ⟨hst2, by rw [show reg r.data .rsp = _ from hr1.2, show rspOf st1.data = _ from hsp],
    (hreg .rbp rfl).trans (h1.1.regs .rbp _ rfl), (hreg .r14 rfl).trans ((h1.1.regs .r14 _ rfl).trans h.r14),
    (hreg .rbx rfl).trans ((h1.1.regs .rbx _ rfl).trans h.rbx)⟩
  exact cont n1 F1 σ' r hF (hr1.1.trans h1.2.2.2) hA2 q7 q8 ((hreg .r15 rfl).trans h15) ((hreg .r12 rfl).trans h12)

/-- **An argument**: the way to the call. -/
private theorem step113 {i n : Nat} {q : BitVec 64} {F : Kept} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 30)) (h : At rt S σ0 a m0 A i σ st.data) (hc : Clean a st.data.dmem) (hq : reg st.data .r13 = q)
    (hax : reg st.data .rax = 192#64)
    (cont : ∀ st1, st1.pc = Host.addrOf (k + 113) → At rt S σ0 a m0 A i σ st1.data → Clean a st1.data.dmem → reg st1.data .r12 = q + 1#64 →
      reg st1.data .r15 = BitVec.ofNat 64 i → reg st1.data .rax = BitVec.ofNat 64 (16 * i) →
      WordAt st1.data.dmem (base 112 m0 + BitVec.ofNat 64 40) 8 (1610612768#64).toNat → Eventually (step1 Host.exe) (E n F) st1) :
    Eventually (step1 Host.exe) (E n F) st := by
  have hS' : 112 ≤ S := by omega
  refine awalk H hz hS' hp h (rs := []) (fl := [(0, 8), (40, 48)]) (regs := []) (kn := []) w30 hpc nofun rfl (by decide)
    (fun _ ↦ BitVec.ofNat 64 i) rfl 39 rfl (by decide +kernel) trivial trivial trivial fun lf hlf st1 h1 hr hk ↦ ?_
  have hd1 := h1.1.df.trans h.st.df
  have hc1 : Clean a st1.data.dmem := ⟨hk.1 _ hc.1, hk.2 _ hc.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have hvb : ∀ {vs : Nat → BitVec 64} {ret : BitVec 64}, (Sym.reg .rax).eval (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8)] st.data vs ret) = 192#64 := hax
  have c1 : (SBool.msb .W8 (.bin .and .W8 (.reg .rax) (.reg .rax))).eval
      (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8)] st.data (fun _ ↦ BitVec.ofNat 64 i) (Host.addrOf (k + 39)).toBitVec) = true := by
    show ((((((Sym.reg .rax).eval _).setWidth 8 &&& ((Sym.reg .rax).eval _).setWidth 8).setWidth 64).setWidth 8 : BitVec 8)).msb = _
    rw [hvb]
    decide
  have c2 : (SBool.cmp .eq .W8 (.reg .rax) (.lit 18446744073709551488)).eval
      (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8)] st.data (fun _ ↦ BitVec.ofNat 64 i) (Host.addrOf (k + 39)).toBitVec) = false := by
    show (((Sym.reg .rax).eval _).setWidth 8 == (BitVec.ofNat 64 18446744073709551488).setWidth 8) = _
    rw [hvb]
    decide
  have c3 : (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.reg .rax)) (.lit 192)).eval
      (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8)] st.data (fun _ ↦ BitVec.ofNat 64 i) (Host.addrOf (k + 39)).toBitVec) = true := by
    show ((((((Sym.reg .rax).eval _).setWidth 8).setWidth 32).setWidth 64).setWidth 32 == (BitVec.ofNat 64 192).setWidth 32) = _
    rw [hvb]
    decide
  rcases hlf with rfl | rfl | rfl | rfl
  · exact absurd (c2.symm.trans h1.2.1.1) Bool.false_ne_true
  · exact absurd (c3.symm.trans (eval_of_not_true h1.2.1.1)) Bool.false_ne_true.symm
  swap
  · exact absurd (c1.symm.trans h1.2.1.1) Bool.false_ne_true.symm
  have hA1 := At.leaf H hS' h hr (by decide) hd1 (h1.1.regs .rsp _ rfl) (h1.1.regs .rbp _ rfl) ((h1.1.regs .r14 _ rfl).trans h.r14)
    ((h1.1.regs .rbx _ rfl).trans h.rbx)
  have h12 : reg st1.data .r12 = q + 1#64 := ((h1.1.regs .r12 _ rfl).trans add64).trans (congrArg (· + 1#64) hq)
  have h15 : reg st1.data .r15 = BitVec.ofNat 64 i := h1.1.regs .r15 _ rfl
  have hax1 : reg st1.data .rax = BitVec.ofNat 64 (16 * i) := by
    refine (h1.1.regs .rax _ rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide]
    show BitVec.ofNat 64 i <<< 4 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have ho : WordAt st1.data.dmem (base 112 m0 + BitVec.ofNat 64 40) 8 (1610612768#64).toNat :=
    word_written h1.1 (r := 0) (o := 40) (n := 8) (b := base 112 m0) (sz := 120) (v := .lit 1610612768) rfl (by decide) (by decide +kernel)
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  exact cont st1 h1.2.2 hA1 hc1 h12 h15 hax1 ho

/-- **An argument**: to the entry of its function, the `Formatter` on the frame. -/
private theorem toArg {x : Arg} {i n : Nat} {ps : List FmtPiece} {xs : List Arg} {q : BitVec 64} {F : Kept}
    {st1 : MachineState}
    (hpc : st1.pc = Host.addrOf (k + 113)) (hA1 : At rt S σ0 a m0 A i σ st1.data) (hc1 : Clean a st1.data.dmem) (h12 : reg st1.data .r12 = q + 1#64)
    (h15 : reg st1.data .r15 = BitVec.ofNat 64 i)
    (hax1 : reg st1.data .rax = BitVec.ofNat 64 (16 * i)) (ho : WordAt st1.data.dmem (base 112 m0 + BitVec.ofNat 64 40) 8 (1610612768#64).toNat)
    (hR : Rest σ0 S a m0 A q i (.arg :: ps) (x :: xs))
    (cont : ∀ st2 : MachineState, st2.pc = Kraken.label! x.fn → retOf st2.data = Host.addrOf (k + 120) → St 112 (svs m0 i) rt S σ0 a m0 σ st2.data →
      Clean a st2.data.dmem → reg st2.data .rsp = base 112 m0 → reg st2.data .rdi = x.val → reg st2.data .rsi = base 112 m0 + BitVec.ofNat 64 24 →
      WordAt st2.data.dmem (base 112 m0 + BitVec.ofNat 64 24) 8 a.toNat →
      WordAt st2.data.dmem (base 112 m0 + BitVec.ofNat 64 32) 8 (addrOf adapterVtable).toNat →
      WordAt st2.data.dmem (base 112 m0 + BitVec.ofNat 64 40) 8 0x60000020 →
      reg st2.data .rbp = base 112 m0 + 104#64 ∧ reg st2.data .r14 = a ∧ reg st2.data .rbx = A ∧ reg st2.data .r15 = BitVec.ofNat 64 i ∧
        reg st2.data .r12 = q + 1#64 → Eventually (step1 Host.exe) (E n F) st2) :
    Eventually (step1 Host.exe) (E n F) st1 := by
  have hS' : 112 ≤ S := by omega
  have hd1 := hA1.st.df
  have hsO : St 112 [(40, 1610612768#64)] rt S σ0 a m0 σ st1.data := ⟨hA1.st.run, hd1, fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    exact ho⟩
  obtain ⟨w1, w2, w3⟩ := hR.words 0 x rfl
  rw [Nat.add_zero] at w1 w2 w3
  have hal : reg st1.data .rbx + reg st1.data .rax = argAt A i := by rw [hA1.rbx, hax1]; rfl
  have k1 : ∀ j < 8, st1.data.dmem.get? (argAt A i + BitVec.ofNat 64 (0 + j)) = some (byteOf x.val j) := WordAt.bytes (x := x.val) (by
    rw [show argAt A i + BitVec.ofNat 64 0 = argAt A i from BitVec.add_zero _]
    exact H.read_word hA1.st.run w1 fun j hj ↦ w3.2 j (by omega))
  have k2 : ∀ j < 8, st1.data.dmem.get? (argAt A i + BitVec.ofNat 64 (8 + j)) = some (byteOf (addrOf x.fn) j) := WordAt.bytes (x := addrOf x.fn)
    (H.read_word hA1.st.run w2 fun j hj ↦ by
      rw [show argAt A i + 8#64 = argAt A i + BitVec.ofNat 64 8 from rfl, addr_add]
      exact w3.2 (8 + j) (by omega))
  refine awalk H hz hS' hp hA1 (rs := [(argAt A i, 16)]) (fl := [(0, 8), (24, 40)]) (regs := []) w113 hpc (fun r hr ↦ ?_) rfl (by decide)
    (fun n ↦ if n = 0 then BitVec.ofNat 64 i else if n = 1 then x.val else addrOf x.fn) rfl 120 rfl (by decide +kernel) trivial
    ⟨add64.trans (hal.trans (BitVec.add_zero _).symm), trivial⟩ ⟨k1, k2, trivial⟩ fun lf hlf st2 h2 hr2 hk2 ↦ ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact WriterBase.read_text hA1.st.run (by decide) w3
  obtain rfl := List.mem_singleton.mp hlf
  have hd2 := h2.1.df.trans hd1
  have hsp : reg st2.data .rsp = base 112 m0 := (h2.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hoff : ∀ r ∈ [(0, 8), (24, 40)], r.2 ≤ 8 ∨ 24 ≤ r.1 ∧ r.2 ≤ 48 := by decide
  have hst2 : St 112 (svs m0 i) rt S σ0 a m0 σ st2.data := H.step hS' (by decide) hA1.st (List.nil_sublist _) hr2 hd2 fun q hq ↦
    .inl ⟨hq, fun r hr ↦ by have := hoff r hr; have := svs_off q hq; omega, (svs_off q hq).1⟩
  have hT : addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24) = addrOf adapterVtable := by
    rw [BitVec.add_assoc, show (24#64 + BitVec.ofInt 64 (-24) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have o1 : WordAt st2.data.dmem (base 112 m0 + BitVec.ofNat 64 24) 8 (reg st1.data .r14).toNat :=
    word_written h2.1 (r := 0) (o := 24) (n := 8) (b := base 112 m0) (sz := 120) (v := .reg .r14) rfl (by decide) (by decide +kernel)
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have o2 : WordAt st2.data.dmem (base 112 m0 + BitVec.ofNat 64 32) 8 (addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24)).toNat :=
    word_written h2.1 (r := 0) (o := 32) (n := 8) (b := base 112 m0) (sz := 120) (v := .ptr 1 (-24)) rfl (by decide) (by decide +kernel)
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have o3 : WordAt st2.data.dmem (base 112 m0 + BitVec.ofNat 64 40) 8 (1610612768#64).toNat :=
    (H.step (sv' := [(40, 1610612768#64)]) hS' (by decide) hsO (List.nil_sublist _) hr2 hd2 fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact .inl ⟨.head _, by decide, by decide⟩).saved (40, 1610612768#64) (.head _)
  rw [show (1610612768#64).toNat = 0x60000020 by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]] at o3
  rw [hA1.r14] at o1
  rw [hT] at o2
  exact cont st2 ((show st2.pc = Int64.ofBitVec _ from h2.2.2.1).trans (Int64.ofBitVec_toBitVec _)) h2.2.2.2 hst2 ⟨hk2.1 _ hc1.1, hk2.2 _ hc1.2⟩ hsp
    (h2.1.regs .rdi _ rfl) (h2.1.regs .rsi _ rfl) o1 o2 o3 ⟨h2.1.regs .rbp _ rfl, (h2.1.regs .r14 _ rfl).trans hA1.r14,
      (h2.1.regs .rbx _ rfl).trans hA1.rbx, (h2.1.regs .r15 _ rfl).trans h15, (h2.1.regs .r12 _ rfl).trans h12⟩

/-- **An argument**: the call of its function. -/
private theorem stepArg {x : Arg} (hx : ArgSpec E rt Sa e a top x)
    (htop : (rspOf m0).toNat ≤ top) {i n : Nat} {ps : List FmtPiece} {xs : List Arg} {q : BitVec 64} {F : Kept}
    {st1 : MachineState}
    (hpc : st1.pc = Host.addrOf (k + 113)) (hA1 : At rt S σ0 a m0 A i σ st1.data) (hc1 : Clean a st1.data.dmem) (h12 : reg st1.data .r12 = q + 1#64)
    (h15 : reg st1.data .r15 = BitVec.ofNat 64 i)
    (hax1 : reg st1.data .rax = BitVec.ofNat 64 (16 * i)) (ho : WordAt st1.data.dmem (base 112 m0 + BitVec.ofNat 64 40) 8 (1610612768#64).toNat)
    (hR : Rest σ0 S a m0 A q i (.arg :: ps) (x :: xs))
    (cont : ∀ n1 F1 σ' r, F.Le F1 → r.pc = Host.addrOf (k + 120) → At rt S σ0 a m0 A i σ' r.data →
      WordAt r.data.dmem (addrOf stderrLabel + 16#64) 8 0 →
      ((reg r.data .rax).setWidth 8 = 0#8 ∧ WordAt r.data.dmem (a + 8#64) 8 0 ∨
        (reg r.data .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt r.data.dmem (a + 8#64) 8 w.toNat) ∧ FailedWrite e F1) →
      reg r.data .r15 = BitVec.ofNat 64 i → reg r.data .r12 = q + 1#64 → Eventually (step1 Host.exe) (E n1 F1) r) :
    Eventually (step1 Host.exe) (E n F) st1 := by
  have hS' : 112 ≤ S := by omega
  have hR0 := H.call.1.1.1
  refine toArg H hz hS hp hpc hA1 hc1 h12 h15 hax1 ho hR fun st2 hpc2 hrt hst2 hc2 hsp hdi hsi o1 o2 o3 ⟨g1, g2, g3, g4, g5⟩ ↦ ?_
  have hd2 := hst2.df
  obtain ⟨i1, i2⟩ := hR.is x (.head _)
  have hsp1 : (rspOf st2.data).toNat = (rspOf m0).toNat - 112 := by
    rw [show rspOf st2.data = _ from hsp]
    exact toNat_sub_of_le (Nat.le_trans hS' hR0)
  have hfm : FormatterAt σ Sa a st2.data (reg st2.data .rsi) := by
    rw [hsi]
    refine ⟨o1, by rw [show base 112 m0 + BitVec.ofNat 64 24 + 8#64 = base 112 m0 + BitVec.ofNat 64 32 from addr_add _ _ _]; exact o2,
      by rw [show base 112 m0 + BitVec.ofNat 64 24 + 16#64 = base 112 m0 + BitVec.ofNat 64 40 from addr_add _ _ _]; exact o3, ?_, fun j hj ↦ ?_⟩
    · have h5 := (H.frame hS' (o := 24) (by decide)).1
      have h6 := H.call.1.1.2.1
      unfold NoWrap
      omega
    · rw [addr_add]
      exact H.callee_frame hS hst2.run hsp (by omega) (by omega)
  rw [show st2 = ⟨st2.data, Kraken.label! x.fn⟩ from congrArg (fun p ↦ (⟨st2.data, p⟩ : MachineState)) hpc2]
  refine hx σ st2.data ⟨⟨H.callee hS (by decide) hst2.run hsp hd2, hc2.1, hc2.2⟩, by omega, hdi, hfm,
    x.frame _ _ i1 fun p hp ↦ H.read_eq hst2.run (i2 p hp), fun p hp ↦ H.callee_read hS hst2.run hsp (i2 p hp)⟩ n F
    fun n1 F1 r hF hr1 ⟨⟨σ', q1, q2, q3, q4⟩, q5, q6, q7, q8⟩ ↦ ?_
  have hst3 := H.called hS hst2 hsp (fun _ h ↦ h) q1 q2 q3 q4 q6 q5 fun q hq ↦ (svs_off q hq).1
  have hreg := q1.1.1
  have hA2 : At rt S σ0 a m0 A i σ' r.data := ⟨hst3, by rw [show reg r.data .rsp = _ from hr1.2, show rspOf st2.data = _ from hsp],
    (hreg .rbp rfl).trans g1, (hreg .r14 rfl).trans g2,
    (hreg .rbx rfl).trans g3⟩
  exact cont n1 F1 σ' r hF (hr1.1.trans hrt) hA2 q7 q8 ((hreg .r15 rfl).trans g4) ((hreg .r12 rfl).trans g5)

end

/-- **From a piece to the end.** -/
private theorem loop {E : Nat → Kept → MachineState → Prop} {top : Nat} (H : WriterBase rt S σ0 a m0) (hz : WriterImage) (hS : 112 + Sa ≤ S)
    (hp : NativeRustcX64.Placed code k) (htop : (rspOf m0).toNat ≤ top)
    (hws : ∀ σ, Through E adapterWriteStr (fun m ↦ WriterAt rt Sa σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = a ∧
      TextAt σ Sa a m (reg m .rsi) (reg m .rdx).toNat) (WriterPost rt Sa σ e a)) {F0 : Kept}
    (hret : ∀ n F r, F0.Le F → BackFrom m0 r → WriterPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E n F) r) :
    ∀ ps i xs q σ n F st, (∀ x ∈ xs, ArgSpec E rt Sa e a top x) → F0.Le F → st.pc = Host.addrOf (k + 30) → At rt S σ0 a m0 A i σ st.data →
      Clean a st.data.dmem → reg st.data .r13 = q → reg st.data .rax = BitVec.ofNat 64 (fst ps).toNat → ps ≠ [] → Rest σ0 S a m0 A q i ps xs →
        Eventually (step1 Host.exe) (E n F) st := by
  have hS' : 112 ≤ S := by omega
  intro ps
  induction ps with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ absurd rfl h
  | cons p ps ih =>
  intro i xs q σ n F st hxs hle hpc h hc hq hax _ hR
  -- the end after a call, with its error or on to the next piece
  have after : ∀ {i' : Nat} {xs' : List Arg} {q' : BitVec 64} {n' : Nat} {F' : Kept} {σ' : RtState} {st' : MachineState}, (∀ x ∈ xs', ArgSpec E rt Sa e a top x) →
      F0.Le F' → Rest σ0 S a m0 A q' i' ps xs' → st'.pc = Host.addrOf (k + 25) → At rt S σ0 a m0 A i' σ' st'.data → Clean a st'.data.dmem →
        reg st'.data .r12 = q' → Eventually (step1 Host.exe) (E n' F') st' := fun hx' hl' hR' hp' hA' hc' hq' ↦
    next25 H hz hS' hp (fun r ↦ hret _ _ r hl') hp' hA' hc' hq' hR' fun st2 g1 g2 g3 g4 g5 g6 ↦ ih _ _ _ _ _ _ st2 hx' hl' g1 g2 g3 g4 g5 g6 hR'
  cases p with
  | lit bs =>
    refine stepLit H hz hS hp hws htop hpc h hc hq hax hR fun n1 F1 σ' r hF g1 g2 g3 g4 g5 g6 ↦ ?_
    refine from39 H hz hS hp (hle.trans hF) hret g1 g2 g3 g4 fun st' g7 g8 g9 g10 ↦ after hxs (hle.trans hF) (rest_lit hR) g7 g8 g9 ?_
    rw [g10, g5, g6, BitVec.add_comm, show q + 1#64 = q + BitVec.ofNat 64 1 from rfl, addr_add]
  | arg =>
    obtain _ | ⟨x, xs⟩ := xs
    · exact absurd hR.count (Nat.not_succ_le_zero _)
    refine step113 H hz hS hp hpc h hc hq hax fun st1 f1 f2 f3 f4 f5 f6 f7 ↦ ?_
    refine stepArg H hz hS hp (hxs x (.head _)) htop f1 f2 f3 f4 f5 f6 f7 hR fun n1 F1 σ' r hF g1 g2 g3 g4 g5 g6 ↦ ?_
    exact from120 H hz hS hp (hle.trans hF) hret g1 g2 g5 g3 g4 fun st' g7 g8 g9 g10 ↦
      after (fun y hy ↦ hxs y (.tail _ hy)) (hle.trans hF) (rest_arg hR) g7 g8 g9 (g10.trans g6)

/-- **The entry**: no piece, or the first one. -/
private theorem enter {E : Kept → MachineState → Prop} {F : Kept} (H : WriterBase rt S σ0 a m0) (hz : WriterImage) (hS : 112 ≤ S)
    (hp : NativeRustcX64.Placed code k) (hret : ∀ r, BackFrom m0 r → WriterPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E F) r)
    (hc : Clean a m0.dmem) (hdi : reg m0 .rdi = a) (hsi : reg m0 .rsi = addrOf adapterVtable) (heven : (reg m0 .rcx).toNat % 2 = 0) {q : BitVec 64}
    {ps : List FmtPiece} {xs : List Arg} (hq : reg m0 .rdx = q) (hR : Rest σ0 S a m0 A q 0 ps xs)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 30) → At rt S σ0 a m0 (reg m0 .rcx) 0 σ0 st'.data → Clean a st'.data.dmem → reg st'.data .r13 = q →
      reg st'.data .rax = BitVec.ofNat 64 (fst ps).toNat → ps ≠ [] → Eventually (step1 Host.exe) (E F) st') :
    Eventually (step1 Host.exe) (E F) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hb := UInt8.toNat_lt (fst ps)
  have ht : TextAt σ0 S a m0 q 1 := by
    obtain ⟨l, hl⟩ := fst_eq ps
    have := text_sub (o := 0) (j := 1) hR.tplText (by rw [hl, List.length_cons]; omega)
    rwa [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero _] at this
  have hvb : ∀ ret, (Sym.load 2 0 1).eval (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8), (q, 1)] m0 (fun _ ↦ 0) ret) =
      BitVec.ofNat 64 (fst ps).toNat := fun ret ↦ load_eval (a := q) (BitVec.add_zero _) (first hR.tpl)
  have hv : (addrOf adapterVtable + 24#64, addrOf adapterWriteStr) ∈ writerWords := by simp [writerWords]
  have hT : addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24) = addrOf adapterVtable := by
    rw [BitVec.add_assoc, show (24#64 + BitVec.ofInt 64 (-24) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have k1 : ∀ i < 8, m0.dmem.get? (addrOf adapterVtable + 24#64 + BitVec.ofNat 64 (0 + i)) = some (byteOf (addrOf adapterWriteStr) i) :=
    WordAt.bytes (x := addrOf adapterWriteStr) (by
      rw [show addrOf adapterVtable + 24#64 + BitVec.ofNat 64 0 = addrOf adapterVtable + 24#64 from BitVec.add_zero _]
      exact (H.words _ hv).1)
  have h0 := H.start hS
  refine H.walk (st := ⟨m0, Host.addrOf (k + 0)⟩) (fl := [(0, 112)]) (ws := []) (rs := [(addrOf adapterVtable + 24#64, 8), (q, 1)]) (wl := []) hS (by decide) h0 hp w0 rfl
    (List.nil_sublist _) (fun r hr ↦ ?_) (fun _ ↦ 0) 0 rfl nofun (by decide +kernel) rfl ⟨by
      show rspOf m0 = rspOf m0 - 112#64 + 112#64
      rw [BitVec.sub_add_cancel], hsi.trans hT.symm, hq.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial ⟨k1, trivial⟩ fun lf hlf st h hs hr ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact WriterBase.read_text h0.run (by decide) ⟨hz.words _ hv, (H.words _ hv).2⟩
    · exact WriterBase.read_text h0.run (by decide) ht
  have hr' := hr (H.step_os hS (by decide) hs (List.nil_sublist _) nofun)
  have hk := H.step_keep hS (by decide) h0 (List.nil_sublist _) hr' nofun
  have hd : st.data.df = false := h.1.df.trans h0.df
  have hc1 : Clean a st.data.dmem := ⟨hk.1 _ hc.1, hk.2 _ hc.2⟩
  have hev : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 1)) (.lit 0)).eval
      (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8), (q, 1)] m0 (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) = true := by
    show ((((reg m0 .rcx).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8).setWidth 64).setWidth 8 == (BitVec.ofNat 64 0).setWidth 8) = true
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact absurd (hev.symm.trans (eval_of_not_true h.2.1.1)) Bool.false_ne_true.symm
  · refine hret st (h0.back h rfl rfl (.head _)) (WriterBase.post (H.step (sv' := []) hS (by decide) h0 (List.nil_sublist _) hr' hd nofun).run (fun r hr ↦ ?_) hd hc1.2
      (.inl ⟨by rw [show reg st.data .rax = 0#64 from h.1.regs .rax _ rfl]; rfl, hc1.1⟩))
    cases r <;> cases hr
    · exact h.1.regs .rbx _ rfl
    · exact h.1.regs .rbp _ rfl
    · exact h.1.regs .r12 _ rfl
    · exact h.1.regs .r13 _ rfl
    · exact h.1.regs .r14 _ rfl
    · exact h.1.regs .r15 _ rfl
  have wr : ∀ (o : Nat) (v : Sym), o + 8 ≤ 120 → (∀ i < 8, findWrite 0 (o + i) w0.S2.mem = some (v, i)) →
      WordAt st.data.dmem (base 112 m0 + BitVec.ofNat 64 o) 8
        (v.eval (envS 112 m0 [] [(addrOf adapterVtable + 24#64, 8), (q, 1)] m0 (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec)).toNat := fun o v ho hw ↦
    word_written h.1 (r := 0) (o := o) (n := 8) (b := base 112 m0) (sz := 120) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have h2 := h.2.1.1
  beta_reduce at h2
  rw [zero8, zx8 (hvb _) hb, decide_eq_false_iff_not] at h2
  refine cont st h.2.2 ⟨H.step hS (by decide) h0 (List.nil_sublist _) hr' hd fun q hq ↦ ?_, h.1.regs .rsp _ rfl, h.1.regs .rbp _ rfl,
    (h.1.regs .r14 _ rfl).trans hdi, h.1.regs .rbx _ rfl⟩ hc1 ((h.1.regs .r13 _ rfl).trans (BitVec.add_zero _)) ((h.1.regs .rax _ rfl).trans (zx8 (hvb _) hb)) ?_
  · simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (wr 64 (.reg .rbx) (by decide) (by decide +kernel))
    · exact .inr (wr 72 (.reg .r12) (by decide) (by decide +kernel))
    · exact .inr (wr 80 (.reg .r13) (by decide) (by decide +kernel))
    · exact .inr (wr 88 (.reg .r14) (by decide) (by decide +kernel))
    · exact .inr (wr 96 (.reg .r15) (by decide) (by decide +kernel))
    · exact .inr (wr 104 (.reg .rbp) (by decide) (by decide +kernel))
    · exact .inl ⟨.head _, above (Nat.le_refl _), Nat.le_refl _⟩
    · exact .inr (wr 16 (.label adapterWriteStr) (by decide) (by decide +kernel))
    · refine .inr ?_
      have h3 : WordAt st.data.dmem (base 112 m0 + BitVec.ofNat 64 48) 8 (addrOf adapterVtable + 24#64 + BitVec.ofInt 64 (-24)).toNat :=
        wr 48 (.ptr 1 (-24)) (by decide) (by decide +kernel)
      rwa [hT] at h3
    · exact .inr (wr 56 (.lit 0) (by decide) (by decide +kernel))
  · rintro rfl
    exact h2 rfl

end

end FmtTo

public section

open ProverX64V3Clmul.Runtime.FmtWrite (code) in
/-- **`core::fmt::write` for `stderr`**: the function gives `WriterPost`, if `write_str` and the functions of the message's arguments do. -/
theorem fmtTo_through [Host] {rt : Runtime} {S Sa k : Nat} {σ : RtState} {a e : BitVec 64} {top : Nat} {E : Nat → Kept → MachineState → Prop}
    {ps : List FmtPiece} {xs : List Arg} (hz : WriterImage) (hS : 112 + Sa ≤ S) (hp : NativeRustcX64.Placed code k)
    (hws : ∀ σ, Through E adapterWriteStr (fun m ↦ WriterAt rt Sa σ a m ∧ (rspOf m).toNat ≤ top ∧ reg m .rdi = a ∧
      TextAt σ Sa a m (reg m .rsi) (reg m .rdx).toNat) (WriterPost rt Sa σ e a)) (hxs : ∀ x ∈ xs, ArgSpec E rt Sa e a top x) :
    Through E fmtWriteLabel (FmtToPre rt S σ a top ps xs) (WriterPost rt S σ e a) := fun m ⟨HA, htop, hdi, hsi, he, hR⟩ n F hret ↦ by
  have H := HA.toWriterBase
  rw [show Kraken.label! fmtWriteLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact FmtTo.enter H hz (by omega) hp (fun r ↦ hret n F r .refl) ⟨HA.error, HA.borrow⟩ hdi hsi he rfl hR fun st g1 g2 g3 g4 g5 g6 ↦
    FmtTo.loop H hz hS hp htop hws hret ps 0 xs _ σ n F st hxs .refl g1 g2 g3 g4 g5 g6 hR

end

#guard_axioms fmtTo_through

end ProverAsm.Runtime.Eprint
