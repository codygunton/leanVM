module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit

/-!
# The pieces that the rows of C9 and C11 share

- `keyed p key`: a premise of the kit with the key of a statement's premise as its name;
- `rtPreN stop key n`: `RtPre rt n σ m` at the stop, the stack `n` bytes, `σ` chosen from the stop (`rtPreAt` with a stack of its own);
- `areaAt stop key n a len`: the `Area S σ m a len` of the C9 kernels' contracts: the `len` bytes at `a` are mapped, do not wrap, are apart from the `n` bytes
  below RSP and the return address, and none of them is the runtime's;
- `labelAreaAt`, `labelBytesAt`, `labelMod16At`: the same, the bytes and the alignment of a label's address (`a` the host's `addrOf l`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The premise `p` under the key `key` of the statement's premise that it checks. -/
def keyed (p : Premise) (key : String) : Premise := { p with name := key }

/-- **`RtPre rt n σ m`** at the stop, but the runtime's invariant; `σ` is chosen from the stop, the stack `n` is the model's. -/
def rtPreN (stop key : String) (n : Nat) : Premise :=
  { name := key, stops := [stop]
    check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦
      (verdictOf (rtPreL (labelsOnce h) c.rcd s n) s!"rsp = {(s.reg .rsp).toNat}, live: {s.live.isSome}",
        s!"S' = {n}; {s.σText c.rcd}") }

/-- **`Area`** of a register's `len` bytes: mapped, no wrap, apart from the `n` bytes below RSP and the return address, none the runtime's. -/
def areaAt (stop key : String) (n : Nat) (a : String) (len : Nat) : Premise :=
  { name := key, stops := [stop]
    check := fun c ↦ c.at stop fun s ↦
      (verdictOf (mappedAtB s (reg64 s a) len && noWrapB (reg64 s a) len && apartB (reg64 s "rsp" - BitVec.ofNat 64 n) (n + 8) (reg64 s a) len &&
        notOwnedB c.rcd s (reg64 s a) len) s!"{a} = {regNat s a}, rsp = {regNat s "rsp"}", s!"stack = {n}; σ chosen from the stop") }

/-- `Area` of the `len` bytes at the host's address of `l`. -/
def labelAreaAt (stop key : String) (n : Nat) (l : Label) (len : Nat) : Premise :=
  { name := key, stops := [stop]
    check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦ letI : Host := h
      let a := (Kraken.label! l).toBitVec
      (verdictOf (mappedAtB s a len && noWrapB a len && apartB (reg64 s "rsp" - BitVec.ofNat 64 n) (n + 8) a len && notOwnedB c.rcd s a len)
        s!"{l} at {a.toNat}, rsp = {regNat s "rsp"}", s!"stack = {n}; σ chosen from the stop") }

/-- The bytes `bs` at the host's address of `l`. -/
def labelBytesAt (stop key : String) (l : Label) (bs : List UInt8) : Premise :=
  { name := key, stops := [stop]
    check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (bytesB s (Kraken.label! l).toBitVec bs) s!"{l} at {(Kraken.label! l).toBitVec.toNat}", "") }

/-- The host's address of `l` is a multiple of `m`. -/
def labelModAt (stop key : String) (l : Label) (m : Nat) : Premise :=
  { name := key, stops := [stop]
    check := fun c ↦ c.at stop fun _ ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (decide ((Kraken.label! l).toBitVec.toNat % m = 0)) s!"{l} at {(Kraken.label! l).toBitVec.toNat}", "") }

/-- `Apart` of a register's `n` bytes and the host's address of `l` for `len` bytes. -/
def apartLabelAt (stop key a : String) (n : Nat) (l : Label) (len : Nat) : Premise :=
  { name := key, stops := [stop]
    check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (apartB (reg64 s a) n (Kraken.label! l).toBitVec len) s!"{a} = {regNat s a}, {l} at {(Kraken.label! l).toBitVec.toNat}", "") }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11
