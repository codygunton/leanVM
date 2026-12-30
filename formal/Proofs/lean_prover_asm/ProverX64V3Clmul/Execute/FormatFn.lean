module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverAsm.Runtime.X64.FormatConfined
public import ProverAsm.Runtime.X64.Fmt.Decimal
public import ProverX64V3Clmul.Runtime.Ghost.Fns

/-!
# `format_inner`'s contract under a run (x86-64)

`FormatInnerSpec` is the contract in the program's own run. Under a run `E` (`RunCfg`) the call also takes bytes of the run:

- `RdLive`: a byte that the run may read while the runtime's live blocks are live;
- `FmtIn`: its stack, the 24 bytes of its result, what it reads (`fmtRegs`), and that no byte that it writes becomes frozen;
  `FormatInnerFn`: the contract, for any template;
- `SiteIn`: the same for `ExecError::new`'s template, whose arguments are found in memory (`SiteReg`).

`formatInner_E` and `siteFormat_E` (`Execute/FormatRun.lean`) prove them from the pinned code.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **A byte that the run may read**: at any time, or while the runtime's block that holds it is live. -/
def RdLive (E : RunCfg) (σ : RtState) (q : BitVec 64) : Prop := (∀ d, E.Rd d q) ∨ InWords σ.live q

/-- **The bytes of the run `E` that `format_inner` takes** with `S` bytes of stack. -/
structure FmtIn [Kraken.Labels] (E : RunCfg) (S : Nat) (σ : RtState) (ps : List FmtPiece) (xs : List FmtArg) (m : MachineData) : Prop where
  stk : E.OnStk S m
  out : Owns E (InRange (reg m .rdi) 24)
  rd : ∀ r ∈ fmtRegs ps xs m, ∀ q, InRange r.1 r.2 q → RdLive E σ q
  /-- No byte that the call may write becomes frozen. -/
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 24 q ∨ scratchRet m S q

/-- An argument's text has at most this many bytes. -/
def _root_.ProverAsm.Runtime.FmtArg.maxLen : FmtArg → Nat
  | .str _ _ n => n
  | .string _ _ n => n
  | .u32 _ => 20
  | .usize _ => 20

/-- **The template and the text are short**, so no capacity that `format_inner` computes overflows. -/
def FmtShort (ps : List FmtPiece) (ts : List (List UInt8)) : Prop := (fmtTemplate ps).length ≤ 2 ^ 60 ∧ (fmtText ps ts).length ≤ 2 ^ 60

/-- **`format_inner`'s contract under the run `E`**, for any template. The text is short, if the run needs it. -/
def FormatInnerFn [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps xs ts, E.SpecStop (Kraken.label! fmtInnerLabel)
    (fun m ↦ (FormatInnerPre rt S σ ps xs ts m ∧ FmtIn E S σ ps xs m) ∧ (AnyStop E ∨ FmtShort ps ts))
    (FormatInnerPost rt S σ (fmtText ps ts))

/-- A region that `format_inner` reads on `ExecError::new`'s template (`SiteFormatPre`): the template, the two arguments, the `&str` and its bytes, the `u32`,
the constants. -/
def SiteReg [Kraken.Labels] (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  ∃ ps pn q sl : Nat, WordAt m.dmem (reg m .rdx) 8 ps ∧ WordAt m.dmem (reg m .rdx + 16#64) 8 pn ∧ WordAt m.dmem (BitVec.ofNat 64 ps) 8 q ∧
    WordAt m.dmem (BitVec.ofNat 64 ps + 8#64) 8 sl ∧
      r ∈ [(reg m .rsi, 13), (reg m .rdx, 32), (BitVec.ofNat 64 ps, 16), (BitVec.ofNat 64 q, sl), (BitVec.ofNat 64 pn, 4)] ++ fmtConstRegions

/-- **The bytes of the run `E` that `format_inner` takes on that template**, besides its stack. -/
structure SiteIn [Kraken.Labels] (E : RunCfg) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  out : Owns E (InRange (reg m .rdi) 24)
  rd : ∀ r, SiteReg m r → Reads E (InRange r.1 r.2)
  /-- No byte that the call may write becomes frozen. -/
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 24 q ∨ scratchRet m S q
  /-- The name is short, if the run needs it. -/
  short : AnyStop E ∨ ∀ ps sl : Nat, WordAt m.dmem (reg m .rdx) 8 ps → WordAt m.dmem (BitVec.ofNat 64 ps + 8#64) 8 sl → sl < 2 ^ 59

end

public section

/-- Such a byte is the run's to read at a memory where the runtime is in `σ`. -/
theorem RdLive.at [Host] {E : RunCfg} (hE : E.Ok) {σ : RtState} {q : BitVec 64} (h : RdLive E σ q) {d : DataMem} (hinv : E.rt.Inv σ d) (hla : LiveApart σ d) :
    E.Rd d q := h.elim (fun h ↦ h d) fun h ↦ (hE.live σ d hinv hla q h).1

/-- A text is the literals, at most the template's length, and the arguments' texts. -/
theorem fmtText_le : ∀ (ps : List FmtPiece) (ts : List (List UInt8)), (fmtText ps ts).length ≤ (fmtTemplate ps).length + (ts.map List.length).sum
  | [], _ => Nat.zero_le _
  | .lit bs :: ps, ts => by
    have h := fmtText_le ps ts
    simp only [fmtText, fmtTemplate, List.length_append, List.length_cons]
    omega
  | .arg :: ps, t :: ts => by
    have h := fmtText_le ps ts
    simp only [fmtText, fmtTemplate, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    omega
  | .arg :: _, [] => Nat.zero_le _

/-- A word of at most 8 bytes. -/
private theorem word_lt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hn : n ≤ 8) : v < 2 ^ 64 := by
  rw [← h.2]
  exact Nat.lt_of_lt_of_le (wordOf_lt_pow _ _ _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) (by decide))

/-- An argument's text is not longer than its bound. -/
theorem _root_.ProverAsm.Runtime.FmtArg.TextAt.le_max {d : DataMem} : ∀ {x : FmtArg} {t : List UInt8}, x.TextAt d t → t.length ≤ x.maxLen
  | .str _ _ _, _, h => Nat.le_of_eq h.2.2.1
  | .string _ _ _, _, h => Nat.le_of_eq h.2.2.1
  | .u32 _, _, ⟨_, h, e⟩ => e ▸ ProverAsm.Runtime.X64.Fmt.Num.text_len (word_lt h (by decide))
  | .usize _, _, ⟨_, h, e⟩ => e ▸ ProverAsm.Runtime.X64.Fmt.Num.text_len (word_lt h (by decide))

/-- The arguments' texts together. -/
theorem fmtArgs_len [Kraken.Labels] {d : DataMem} : ∀ (xs : List FmtArg) (ts : List (List UInt8)) (a : BitVec 64), FmtArgsAt d a xs ts →
    (ts.map List.length).sum ≤ (xs.map FmtArg.maxLen).sum
  | [], [], _, _ => Nat.le_refl _
  | _ :: xs, _ :: ts, _, h => by
    have h1 := FmtArg.TextAt.le_max h.2.2.1
    have h2 := fmtArgs_len xs ts _ h.2.2.2
    simp only [List.map_cons, List.sum_cons]
    omega
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- **The text is short** where the template and the arguments' bounds are together. -/
theorem FmtShort.of_args [Kraken.Labels] {d : DataMem} {a : BitVec 64} {ps : List FmtPiece} {xs : List FmtArg} {ts : List (List UInt8)} (h : FmtArgsAt d a xs ts)
    (hb : (fmtTemplate ps).length + (xs.map FmtArg.maxLen).sum ≤ 2 ^ 60) : FmtShort ps ts :=
  ⟨by omega, Nat.le_trans (fmtText_le ps ts) (Nat.le_trans (Nat.add_le_add_left (fmtArgs_len xs ts a h) _) hb)⟩

end

end ProverX64V3Clmul.Execute.SegWalk
