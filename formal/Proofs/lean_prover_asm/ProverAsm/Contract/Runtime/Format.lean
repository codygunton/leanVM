module

public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `alloc::fmt::format::format_inner`: one content-free contract

`format_inner(out, template, args)` (RDI, RSI, RDX) is the standard library's `format!`. Its contract
`FormatInnerSpec rt S` covers every template that the pinned compiler encodes without options (no width,
precision, flag or explicit index) over arguments of the types `&str`, `String`, `u32` and `usize`: the call
returns a new `String` in a block that the allocator hands out, or stops. The text is not stated.

**An open hypothesis, not a proved contract**: `format_inner` is pinned code with no machine proof, and
`ProverAsm.Runtime.Contracts` does not hold it. Its producer is a conjunct of `Contracts` or a proof
from the pinned code; neither exists. `ProverX64V3Clmul/Execute/FormatOf.lean` derives the two contracts of
the executor's call sites from it, so that they are one hypothesis.

What the precondition says of the packed arguments, as the pinned code reads them:

- the template (`fmtTemplate`): a literal piece is its length, one byte below `0x80`, then its bytes; an
  argument is the byte `0xc0`; the end is the byte `0`;
- the arguments: 16 bytes each, the value's address and its formatter's (`FmtArgsAt`);
- RDX even. The pinned standard library marks a template without arguments by an odd RDX, twice its length plus
  one, and `format_inner` then copies RDX / 2 bytes from RSI (its first test is of RDX's low bit). The
  array is aligned to `8`, so a call with arguments has RDX even.

What the precondition does not say: `format_inner` also reads two of the program's own constants, `String`'s
table of `fmt::Write` functions (`.Lanon.5b0891c04f682e9f79adc2d5f0bf2573.38`) and the decimal digits
(`.Lanon.0f363c1c2085502831f1e7e323c26323.194`). So the contract can hold of the pinned code only for a runtime
that owns them (`RtState.own`) and whose invariant states their bytes. A proof from the pinned code would
state them in the precondition instead.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `alloc::fmt::format::format_inner`. -/
def fmtInnerLabel : Label := "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"

/-! ## The template -/

/-- A piece of a template without options: a literal's bytes, or the next argument. -/
inductive FmtPiece where
  | lit (bs : List UInt8)
  | arg

/-- A literal has 1 to 127 bytes: its length is one byte, neither the end's `0` nor `0x80` and above. -/
def FmtPiece.ok : FmtPiece → Bool
  | .lit bs => decide (0 < bs.length ∧ bs.length < 128)
  | .arg => true

/-- The template's bytes. -/
def fmtTemplate : List FmtPiece → List UInt8
  | [] => [0]
  | .lit bs :: ps => UInt8.ofNat bs.length :: (bs ++ fmtTemplate ps)
  | .arg :: ps => 0xc0 :: fmtTemplate ps

/-- The number of arguments a template takes. -/
def fmtArgCount : List FmtPiece → Nat
  | [] => 0
  | .lit _ :: ps => fmtArgCount ps
  | .arg :: ps => fmtArgCount ps + 1

/-! ## The arguments -/

/-- An argument: its type, its value's address `p` and, for the two string types, the text's address `q` and
its length `n`. -/
inductive FmtArg where
  | str (p q n : Nat)
  | string (p q n : Nat)
  | u32 (p : Nat)
  | usize (p : Nat)

/-- The value's address. -/
def FmtArg.val : FmtArg → Nat
  | .str p _ _ => p
  | .string p _ _ => p
  | .u32 p => p
  | .usize p => p

/-- The type's `Display::fmt` in the pinned code: for `&str` one copy per crate that instantiates it
(`verifier`'s, `lean_vm_core`'s), with the same instructions. -/
def FmtArg.fmts : FmtArg → List Label
  | .str _ _ _ => ["_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier",
      "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"]
  | .string _ _ _ =>
    ["_RNvXsq_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt7Display3fmt.294"]
  | .u32 _ => ["_RNvXs8_NtNtNtCskADBYZwJmSU_4core3fmt3num3impmNtB9_7Display3fmt"]
  | .usize _ => ["_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"]

/-- The value's words that locate its text: a `&str`'s pointer and length, a `String`'s at `8` and `16`. A
number's value is not stated. -/
def FmtArg.HoldsAt (d : DataMem) : FmtArg → Prop
  | .str p q n => WordAt d (BitVec.ofNat 64 p) 8 q ∧ WordAt d (BitVec.ofNat 64 p + 8#64) 8 n ∧ n < 2 ^ 63
  | .string p q n =>
    WordAt d (BitVec.ofNat 64 p + 8#64) 8 q ∧ WordAt d (BitVec.ofNat 64 p + 16#64) 8 n ∧ n < 2 ^ 63
  | .u32 _ => True
  | .usize _ => True

/-- The bytes read through the argument: its value, and a string's text. -/
def FmtArg.reads : FmtArg → List (BitVec 64 × Nat)
  | .str p q n => [(BitVec.ofNat 64 p, 16), (BitVec.ofNat 64 q, n)]
  | .string p q n => [(BitVec.ofNat 64 p, 24), (BitVec.ofNat 64 q, n)]
  | .u32 p => [(BitVec.ofNat 64 p, 4)]
  | .usize p => [(BitVec.ofNat 64 p, 8)]

/-- **The argument array at `a`**: 16 bytes each, the value's address and its formatter's. -/
def FmtArgsAt [Kraken.Labels] (d : DataMem) : BitVec 64 → List FmtArg → Prop
  | _, [] => True
  | a, x :: xs => WordAt d a 8 x.val ∧ (∃ l ∈ x.fmts, WordAt d (a + 8#64) 8 (addrOf l).toNat) ∧
      x.HoldsAt d ∧ FmtArgsAt d (a + 16#64) xs

/-! ## The contract -/

/-- **`format_inner`'s precondition**, with `S` bytes of stack and the runtime at `σ`: the direction flag
clear, RSP `8` modulo `16`; RSI a template without options, as many arguments as it takes at RDX, which is
even; RDI the 24 bytes of the returned `String`, data memory that does not wrap around, none of the runtime's,
apart from its GOT slots and from the call's stack; every byte the call reads for its caller data memory that
does not wrap around, none of the runtime's, off the call's stack and its return address and not the result's. -/
def FormatInnerPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ∃ (ps : List FmtPiece) (args : List FmtArg),
    RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ (reg m .rdx).toNat % 2 = 0 ∧
    (∀ p ∈ ps, p.ok = true) ∧ fmtArgCount ps = args.length ∧
    BytesAt m.dmem (reg m .rsi) (fmtTemplate ps) ∧ FmtArgsAt m.dmem (reg m .rdx) args ∧
    (Mapped m.dmem (reg m .rdi) 24 ∧ NoWrap (reg m .rdi) 24 ∧
      (∀ p, InRange (reg m .rdi) 24 p → ¬ σ.own p) ∧ GotApart (reg m .rdi) 24 ∧
      Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8)) ∧
    ∀ r ∈ (reg m .rsi, (fmtTemplate ps).length) :: (reg m .rdx, 16 * args.length) ::
        args.flatMap FmtArg.reads,
      Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 i)

/-- **`format_inner`'s postcondition**: memory changed only in the result, which the runtime does not take, the
runtime's memory, the stack and what was unmapped; the result a `String` of capacity below `2^63` that owns the
block `eb`, none for capacity `0`; the live blocks the old ones and `eb`, which the allocator handed out in the
call; the direction flag clear; the hole left alone (`HoleKept`). Neither the text nor its length is stated. -/
def FormatInnerPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (eb : List (BitVec 64 × Nat)),
    RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧
    (∀ p, InRange (reg m .rdi) 24 p → ¬ σ'.own p) ∧
    (∃ cap ptr : Nat, WordAt m'.dmem (reg m .rdi) 8 cap ∧ cap < 2 ^ 63 ∧
      WordAt m'.dmem (reg m .rdi + 8#64) 8 ptr ∧
      ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(BitVec.ofNat 64 ptr, cap)]))) ∧
    σ'.live = eb ++ σ.live ∧ (∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧ HoleKept m m'

/-- **`format_inner`'s contract, content-free** (user decision 7 (a)): a new `String`, or a stop (a failed
allocation, a capacity overflow). An open hypothesis (module doc). -/
def FormatInnerSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! fmtInnerLabel) (FormatInnerPre rt S σ) (FormatInnerPost rt S σ)

/-! ## A larger stack budget -/

theorem FormatInnerPre.down [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ : RtState} {m : MachineData}
    (hle : S ≤ S') (h : FormatInnerPre rt S' σ m) : FormatInnerPre rt S σ m := by
  obtain ⟨ps, args, hrt, hdf, hsp, hev, hok, hn, ht, ha, ⟨o1, o2, o3, o4, o5⟩, hr⟩ := h
  have hs : StackOk m S' := hrt.1
  refine ⟨ps, args, RtPre.down hle hrt, hdf, hsp, hev, hok, hn, ht, ha, ⟨o1, o2, o3, o4, ?_⟩,
    fun r hm ↦ ?_⟩
  · have h1 : S' ≤ (rspOf m).toNat := hs.1
    have e : ∀ n ≤ S', (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := fun n hnS ↦ by
      have h2 := (rspOf m).isLt
      have h3 : n < 2 ^ 64 := by omega
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
      omega
    unfold Apart at o5 ⊢
    rw [e S' (Nat.le_refl _)] at o5
    rw [e S hle]
    omega
  · obtain ⟨r1, r2, r3⟩ := hr r hm
    exact ⟨r1, r2, fun i hi ↦
      ⟨(r3 i hi).1, fun hsr ↦ (r3 i hi).2.1 (scratch_mono hs hle hsr), (r3 i hi).2.2⟩⟩

/-- **The contract at a larger budget**, from its instance at `S`. -/
theorem FormatInnerSpec.up [Host] {rt : Runtime} {S S' : Nat} (h : FormatInnerSpec rt S) (hle : S ≤ S') :
    FormatInnerSpec rt S' := fun σ ↦
  SpecOrStop.weaken (h σ) (fun _ hm ↦ FormatInnerPre.down hle hm) fun m _ hm hq ↦ by
    have hrt : RtPre rt S' σ m := by
      obtain ⟨_, _, hrt, _⟩ := hm
      exact hrt
    obtain ⟨hdf, σ', eb, hpost, hno, hstr, hl, hh, hk⟩ := hq
    exact ⟨hdf, σ', eb, RtPost.up hrt.1 hle hpost, hno, hstr, hl,
      fun b hb ↦ Handed.up hrt (fun _ hf ↦ hf.elim) (hh b hb), hk⟩

end

#guard_axioms FormatInnerSpec.up

end ProverAsm.Runtime
