module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Effect

/-!
# The contracts of the string functions of `TOPOLOGY`'s setup

In the form of `Topology/Effect.lean`. None is an assumption: each names pinned code, and is a hypothesis of its
callers' proofs until the join, `Topology/All.lean`. The proofs: `memchr_spec` (`Str/Memchr.lean`), `trim_spec` (`Str/Trim.lean`),
`trim_spec_parallel` (`Str/TrimParallel.lean`), `split_done_spec` and `split_back_spec` (`Str/SplitBack.lean`).
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- **The read-only `n` bytes at the label `l`**: the caller's, aligned to `al`. The image has them. -/
def TableOk [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (l : Label) (n al : Nat) : Prop :=
  CallerBytes σ S m (Kraken.label! l).toBitVec n ∧ (Kraken.label! l).toBitVec.toNat % al = 0

/-- **The constant of `core::slice::memchr`'s word test** at the label `l`: 16 bytes for an aligned load, twice the word
of the bytes `0, 1, …, 1`. -/
def SwarPool [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (l : Label) : Prop :=
  TableOk σ S m l 16 16 ∧ WordAt m.dmem (Kraken.label! l).toBitVec 8 72340172838076672 ∧
    WordAt m.dmem ((Kraken.label! l).toBitVec + 8#64) 8 72340172838076672

/-! ## `memchr_aligned` -/

/-- `core::slice::memchr::memchr_aligned`. -/
def memchrLabel : Label := "_RNvNtNtCskADBYZwJmSU_4core5slice6memchr14memchr_aligned"

/-- The 16-byte constant it loads with an aligned load. -/
def memchrPool : Label := ".LCPI114_0"

/-- None of the `n` bytes at `p` is `x`. -/
def NoByte (d : DataMem) (p : BitVec 64) (x n : Nat) : Prop :=
  ∀ i < n, ∀ b : UInt8, d.get? (p + BitVec.ofNat 64 i) = some b → b.toNat ≠ x

/-- **`memchr_aligned(x, p, n)`** (DIL, RSI, RDX), for `n ≥ 16` bytes, as its callers check: RAX is `0` and no
byte is `x`, or RAX is `1` and RDX is the first offset whose byte is `x`. -/
def MemchrSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! memchrLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat ∧ 16 ≤ (reg m .rdx).toNat ∧
      SwarPool σ S m memchrPool)
    (fun m m' ↦ Eff rt S σ σ NoG [] [] m m' ∧
      ((reg m' .rax = 0#64 ∧ NoByte m.dmem (reg m .rsi) ((reg m .rdi).toNat % 256) (reg m .rdx).toNat) ∨
        (reg m' .rax = 1#64 ∧ (reg m' .rdx).toNat < (reg m .rdx).toNat ∧
          (∃ b : UInt8, m.dmem.get? (reg m .rsi + reg m' .rdx) = some b ∧ b.toNat = (reg m .rdi).toNat % 256) ∧
          NoByte m.dmem (reg m .rsi) ((reg m .rdi).toNat % 256) (reg m' .rdx).toNat)))

/-! ## `SplitInternal::next_back` -/

/-- `core::str::iter::SplitInternal::<char>::next_back`. -/
def splitBackLabel : Label :=
  "_RNvMsf_NtNtCskADBYZwJmSU_4core3str4iterINtB5_13SplitInternalcE9next_backCs8ZKwes1zzDd_3std"

/-- The constant of its word test. -/
def splitPool : Label := ".LCPI1117_0"

/-- **A split from the back** at `v`, 72 bytes, not finished: of the `n` bytes at `p`, those from `a` to `e` are left,
the separator is the one-byte character `x`, and a last empty part counts. -/
structure SplitAt (d : DataMem) (v p : BitVec 64) (n a e : Nat) (x : UInt8) : Prop where
  start : WordAt d (v + BitVec.ofNat 64 0) 8 a
  stop : WordAt d (v + BitVec.ofNat 64 8) 8 e
  ptr : WordAt d (v + BitVec.ofNat 64 16) 8 p.toNat
  len : WordAt d (v + BitVec.ofNat 64 24) 8 n
  front : WordAt d (v + BitVec.ofNat 64 32) 8 a
  back : WordAt d (v + BitVec.ofNat 64 40) 8 e
  sep : d.get? (v + BitVec.ofNat 64 48) = some x
  size : d.get? (v + BitVec.ofNat 64 56) = some 1
  trail : d.get? (v + BitVec.ofNat 64 64) = some 1
  going : d.get? (v + BitVec.ofNat 64 65) = some 0

/-- None of the bytes of `p` from `a` to `e` is `x`. -/
def NoSep (d : DataMem) (p : BitVec 64) (x : UInt8) (a e : Nat) : Prop :=
  ∀ i, a ≤ i → i < e → d.get? (p + BitVec.ofNat 64 i) ≠ some x

/-- **`next_back(v)`** (RDI) of a split that is finished: RAX is `0`, and nothing changes. -/
def SplitDoneSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! splitBackLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 72 ∧ m.dmem.get? (reg m .rdi + BitVec.ofNat 64 65) = some 1)
    (fun m m' ↦ Eff rt S σ σ NoG [] [] m m' ∧ reg m' .rax = 0#64)

/-- **`next_back(v)`** of a split that is not: RAX and RDX are the part after the last separator `i`, and the bytes
before it are left; or there is no separator, they are all that was left, and the split is finished. -/
def SplitBackSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p n a e x, TopoOrStop (Kraken.label! splitBackLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 72 ∧ CallerBytes σ S m p n ∧ a ≤ e ∧ e ≤ n ∧
      (∀ i < n, ¬ InRange (reg m .rdi) 72 (p + BitVec.ofNat 64 i)) ∧ SplitAt m.dmem (reg m .rdi) p n a e x ∧
      SwarPool σ S m splitPool ∧ Apart (reg m .rdi) 72 (Kraken.label! splitPool).toBitVec 16)
    (fun m m' ↦ Eff rt S σ σ (InRange (reg m .rdi) 72) [] [] m m' ∧
      ((∃ i, a ≤ i ∧ i < e ∧ m.dmem.get? (p + BitVec.ofNat 64 i) = some x ∧ NoSep m.dmem p x (i + 1) e ∧
          reg m' .rax = p + BitVec.ofNat 64 (i + 1) ∧ reg m' .rdx = BitVec.ofNat 64 (e - (i + 1)) ∧
          SplitAt m'.dmem (reg m .rdi) p n a i x) ∨
        (NoSep m.dmem p x a e ∧ reg m' .rax = p + BitVec.ofNat 64 a ∧ reg m' .rdx = BitVec.ofNat 64 (e - a) ∧
          m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 65) = some 1)))

/-! ## `str::trim_matches` -/

/-- **The `n` bytes at `a` are UTF-8.** -/
def StrAt (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∃ cs : List Char, BytesAt d a (cs.flatMap String.utf8EncodeChar) ∧ (cs.flatMap String.utf8EncodeChar).length = n

/-- A byte of its own character that is not white space. -/
def Ink (b : UInt8) : Prop := b.toNat < 128 ∧ b.toNat ≠ 32 ∧ ¬ (9 ≤ b.toNat ∧ b.toNat ≤ 13)

/-- **What trimming does to a line** `l` that starts and ends with ink, with or without its line feed: the result `q`,
`k` of the `n` bytes at `p` is `l`. -/
def TrimLine (d : DataMem) (p : BitVec 64) (n : Nat) (q : BitVec 64) (k : Nat) : Prop :=
  ∀ l : List UInt8, (∃ b ∈ l.head?, Ink b) → (∃ b ∈ l.getLast?, Ink b) → BytesAt d p l →
    (n = l.length ∨ (n = l.length + 1 ∧ d.get? (p + BitVec.ofNat 64 l.length) = some 10)) → q = p ∧ k = l.length

/-- `str::trim_matches::<char::is_whitespace>`, the copy in `std`. -/
def trimStdLabel : Label :=
  "_RINvMNtCskADBYZwJmSU_4core3stre12trim_matchesNvMNtNtB5_4char7methodsc13is_whitespaceECs8ZKwes1zzDd_3std"

/-- The copy in `parallel`. -/
def trimParallelLabel : Label :=
  "_RINvMNtCskADBYZwJmSU_4core3stre12trim_matchesNvMNtNtB5_4char7methodsc13is_whitespaceECsbEINLP2WzYj_8parallel"

/-- `core::unicode::white_space::WHITESPACE_MAP`, 256 bytes. -/
def whiteMap : Label := "_RNvNtNtNtCskADBYZwJmSU_4core7unicode12unicode_data11white_space14WHITESPACE_MAP"

/-- **`trim_matches(p, n)`** (RDI, RSI) at the copy `sym`, of a string: RAX and RDX are a part of it that is a string,
and a line's text if it is a line (`TrimLine`).
Its loops read a character's continuation bytes without a check, so the bytes must be UTF-8. -/
def TrimSpec [Host] (sym : Label) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! sym)
    (fun m ↦ CallOk rt S σ [] m ∧ CallerBytes σ S m (reg m .rdi) (reg m .rsi).toNat ∧
      StrAt m.dmem (reg m .rdi) (reg m .rsi).toNat ∧ TableOk σ S m whiteMap 256 1)
    (fun m m' ↦ Eff rt S σ σ NoG [] [] m m' ∧ StrAt m'.dmem (reg m' .rax) (reg m' .rdx).toNat ∧
      (∃ i, reg m' .rax = reg m .rdi + BitVec.ofNat 64 i ∧ i + (reg m' .rdx).toNat ≤ (reg m .rsi).toNat) ∧
      TrimLine m.dmem (reg m .rdi) (reg m .rsi).toNat (reg m' .rax) (reg m' .rdx).toNat)

end

end ProverAsm.Runtime.Topo
