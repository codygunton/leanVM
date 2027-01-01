module

public import ProverAsm.Runtime.X64.Topology.Premises
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.External
public import ProverAsm.Runtime.X64.Topology.Str.Contract
public import ProverAsm.Runtime.X64.Topology.Read.Contract
public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The contracts of std's file functions in `TOPOLOGY`'s setup

In the form of `Topology/Effect.lean`. The functions that open and read a file read statics and constants of the image,
and write `OS_FUNCTIONS` and `try_statx`'s state (`IoG`). They share one precondition for them, `IoOk`: the facts of
the image at the call (`TopoKeys`, as at the setup's entry), and the blocks the call takes apart from the bytes these
facts speak of (`Named`). `TopoKeys.body` (`Topology/IoEnv.lean`) gives them at a call of a function that has them.

An error is one whose drop runs no code (`IoErrOk`). Nothing is said of what a file holds, but that a string is UTF-8
(`StrAt`), which the trim loops need.

None is an assumption: each names pinned code, and `Topology/All.lean` has the proof of each.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-! ## The image and the statics -/

/-- **A byte that `TOPOLOGY`'s setup reads or writes by name**: a constant or a GOT slot, a region of
`hashmap_random_keys`, one of std's private statics, `KEYS`. -/
def Named [Kraken.Labels] (tb p : BitVec 64) : Prop :=
  (∃ r ∈ topoImageReads, InRange r.1 r.2 p) ∨ (∃ r ∈ hrkRegions, InRange r.1 r.2 p) ∨ StdStatic tb p ∨
    InRange (hashKeysCell tb) keysBytes p

/-- None of the `n` bytes at `a` is one of them. -/
def OffNamed [Kraken.Labels] (tb a : BitVec 64) (n : Nat) : Prop := ∀ i < n, ¬ Named tb (a + BitVec.ofNat 64 i)

/-- `OS_FUNCTIONS`, which a failed call of the C library sets. -/
def OsfG [Kraken.Labels] (p : BitVec 64) : Prop := InRange (Kraken.label! hrkOsFunctions).toBitVec 8 p

/-- **The statics that the file functions write**: `OS_FUNCTIONS` and `try_statx`'s state. -/
def IoG [Kraken.Labels] (p : BitVec 64) : Prop := OsfG p ∨ InRange (addrOf statxStateLabel) 1 p

/-- **The entry of a file function** that takes the blocks `take`. -/
def IoOk [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (take : List Blk)
    (m : MachineData) : Prop :=
  CallOk rt S σ take m ∧ TopoKeys S σ tb m ∧ ∀ p, InBlks take p → ¬ Named tb p

/-- **The `n` out bytes at `a`** of a file function: apart from the image and the statics too. -/
def OutN [Kraken.Labels] (σ : RtState) (S : Nat) (tb : BitVec 64) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  OutOk σ S m a n ∧ OffNamed tb a n

/-- No byte of the `n` at `a` is in one of the blocks. -/
def OffB (bs : List Blk) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, ¬ InBlks bs (a + BitVec.ofNat 64 i)

/-! ## `File::open_c` and its caller for a long path -/

/-- `<std::sys::fs::unix::File>::open_c`. -/
def openCLabel : Label := "_RNvMsi_NtNtNtCs8ZKwes1zzDd_3std3sys2fs4unixNtB5_4File6open_c"

/-- **`OpenOptions` for reading**, at `a`: no flags of its own, the mode `438`, `read` set and the five others clear. -/
def ReadOpts (d : DataMem) (a : BitVec 64) : Prop :=
  WordAt d a 8 1881195675648 ∧ WordAt d (a + 8#64) 1 1 ∧
    ∀ i, 9 ≤ i → i < 14 → d.get? (a + BitVec.ofNat 64 i) = some 0

/-- **The options at `a`**: the caller's 16 bytes, apart from the statics that the function writes and from its
result at `o`. -/
def OptsOk [Kraken.Labels] (σ : RtState) (S : Nat) (tb : BitVec 64) (m : MachineData) (a o : BitVec 64) : Prop :=
  CallerBytes σ S m a 16 ∧ OffNamed tb a 16 ∧ Apart o 16 a 16 ∧ ReadOpts m.dmem a

/-- **`Result<File>`** at `o`, 16 bytes: the tag `0`, or `1` and an error at `8`. -/
def FileRes (d : DataMem) (o : BitVec 64) : Prop :=
  WordAt d o 4 0 ∨ (WordAt d o 4 1 ∧ ∃ v, IoErrOk v ∧ WordAt d (o + 8#64) 8 v.toNat)

/-- **`open_c(out, path, opts)`** (RDI, RSI, RDX) for reading: the path is a string of the caller's that ends in a zero
byte. -/
def OpenCSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, TopoOrOut rt (Kraken.label! openCLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 16 ∧ OptsOk σ S tb m (reg m .rdx) (reg m .rdi) ∧
      ∃ n, CallerBytes σ S m (reg m .rsi) (n + 1) ∧ OffNamed tb (reg m .rsi) (n + 1) ∧
        m.dmem.get? (reg m .rsi + BitVec.ofNat 64 n) = some 0)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (fun p ↦ InRange (reg m .rdi) 16 p ∨ OsfG p) [] [] m m' ∧
      FileRes m'.dmem (reg m .rdi))

/-- `run_with_cstr_allocating::<File>`: the path of `File::open` copied to the heap. -/
def cstrOpenLabel : Label :=
  "_RINvNtNtNtCs8ZKwes1zzDd_3std3sys7helpers14small_c_string24run_with_cstr_allocatingNtNtNtB6_2fs4unix4FileEB8_"

/-- **`run_with_cstr_allocating::<File>(out, p, n, env)`** (RDI, RSI, RDX, RCX): `env` holds the address of the
options. Its callers pass paths of 384 bytes or more, and `CString::new` was compiled for these: it
reads 16 bytes at an aligned address before it compares with the length. -/
def CStrOpenSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ a, TopoOrOut rt (Kraken.label! cstrOpenLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 16 ∧ 384 ≤ (reg m .rdx).toNat ∧
      CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat ∧
      CallerBytes σ S m (reg m .rcx) 8 ∧ Apart (reg m .rdi) 16 (reg m .rcx) 8 ∧ OffNamed tb (reg m .rcx) 8 ∧
      WordAt m.dmem (reg m .rcx) 8 a.toNat ∧ OptsOk σ S tb m a (reg m .rdi))
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (fun p ↦ InRange (reg m .rdi) 16 p ∨ OsfG p) [] [] m m' ∧
      FileRes m'.dmem (reg m .rdi))

/-! ## `try_statx` -/

/-- `std::sys::fs::unix::try_statx`. -/
def tryStatxLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys2fs4unix9try_statx"

/-- **`try_statx(out, fd, path, flags)`** (RDI, ESI, RDX, ECX), `out` 176 bytes: the tag `-1`, the kernel does not have
the call; `1`, the attributes follow; `2`, an error at `8`. -/
def TryStatxSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, TopoOrOut rt (Kraken.label! tryStatxLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 176 ∧ CStrAt σ S m (reg m .rdx))
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (fun p ↦ InRange (reg m .rdi) 176 p ∨ IoG p) [] [] m m' ∧
      (WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∨ WordAt m'.dmem (reg m .rdi) 8 1 ∨
        (WordAt m'.dmem (reg m .rdi) 8 2 ∧ ∃ v, IoErrOk v ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 v.toNat)))

/-! ## Reading into a `Vec` -/

/-- `RawVecInner::finish_grow`, the copy in `alloc`. -/
def growAllocLabel : Label := "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_"

/-- **`finish_grow(out, cap, p, n)`** (RDI, RSI, RDX, RCX) of `alloc`, for `0 < n` bytes: the word at `out` is `1` and
the old block stays, or it is `0` and the address of a block of `n` bytes that replaces it follows. A failure here is a
return: `read_to_string` gives an error for it. -/
def GrowAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! growAllocLabel)
    (fun m ↦ CallOk rt S σ (bufBlk (reg m .rdx) (reg m .rsi).toNat) m ∧ OutOk σ S m (reg m .rdi) 24 ∧
      OffB (bufBlk (reg m .rdx) (reg m .rsi).toNat) (reg m .rdi) 24 ∧ 0 < (reg m .rcx).toNat)
    (fun m m' ↦ ∃ σ', (Eff rt S σ σ' (InRange (reg m .rdi) 24) (bufBlk (reg m .rdx) (reg m .rsi).toNat)
          (bufBlk (reg m .rdx) (reg m .rsi).toNat) m m' ∧ WordAt m'.dmem (reg m .rdi) 8 1) ∨
      ∃ q : BitVec 64, Eff rt S σ σ' (InRange (reg m .rdi) 24) (bufBlk (reg m .rdx) (reg m .rsi).toNat)
          [(q, (reg m .rcx).toNat)] m m' ∧ (reg m .rcx).toNat < 2 ^ 63 ∧ WordAt m'.dmem (reg m .rdi) 8 0 ∧
        WordAt m'.dmem (reg m .rdi + 8#64) 8 q.toNat)

/-- **The `Vec` at `v`**, `len` of `cap` bytes at `p`, that a file function grows: its block is handed over, its header
the caller's 24 bytes. -/
def VecIn [Kraken.Labels] (rt : Runtime) (σ : RtState) (S : Nat) (tb : BitVec 64) (m : MachineData)
    (v p : BitVec 64) (cap len : Nat) : Prop :=
  IoOk rt S σ tb (bufBlk p cap) m ∧ OutN σ S tb m v 24 ∧ OffB (bufBlk p cap) v 24 ∧ VecAt m.dmem v p cap len

/-- `default_read_to_end::small_probe_read::<File>`. -/
def probeFileLabel : Label :=
  "_RINvNvNtNtCsgFX3jaOk65H_5alloc2io4read19default_read_to_end16small_probe_readNtNtCs8ZKwes1zzDd_3std2fs4FileEB1h_"

/-- **`small_probe_read::<File>(fd, v)`** (EDI, RSI): RAX is `0`, and RDX, at most 32, bytes were read and appended; or
RAX is `1`, RDX an error, and the `Vec` is as it was. -/
def ProbeFileSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ p cap len, TopoOrOut rt (Kraken.label! probeFileLabel) (fun m ↦ VecIn rt σ S tb m (reg m .rsi) p cap len)
    (fun m m' ↦ ∃ σ' p' cap' len', Eff rt S σ σ' (fun q ↦ InRange (reg m .rsi) 24 q ∨ OsfG q) (bufBlk p cap)
        (bufBlk p' cap') m m' ∧ VecAt m'.dmem (reg m .rsi) p' cap' len' ∧
      ((reg m' .rax = 0#64 ∧ len' = len + (reg m' .rdx).toNat ∧ (reg m' .rdx).toNat ≤ 32) ∨
        (reg m' .rax = 1#64 ∧ IoErrOk (reg m' .rdx) ∧ len' = len)))

/-- `<&File as Read>::read_to_string`. -/
def fileReadLabel : Label :=
  "_RNvXs7_NtCs8ZKwes1zzDd_3std2fsRNtB5_4FileNtNtNtCsgFX3jaOk65H_5alloc2io4read4Read14read_to_string"

/-- **`read_to_string(file, v)`** (RDI the address of the descriptor, RSI) into a `String` that is empty: afterwards it
is a string; RAX is `0`, or RDX is an error. -/
def FileReadSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ p cap, TopoOrOut rt (Kraken.label! fileReadLabel)
    (fun m ↦ VecIn rt σ S tb m (reg m .rsi) p cap 0 ∧ CallerBytes σ S m (reg m .rdi) 4 ∧
      Apart (reg m .rsi) 24 (reg m .rdi) 4 ∧ OffB (bufBlk p cap) (reg m .rdi) 4 ∧ OffNamed tb (reg m .rdi) 4)
    (fun m m' ↦ ∃ σ' p' cap' len', Eff rt S σ σ' (fun q ↦ InRange (reg m .rsi) 24 q ∨ IoG q) (bufBlk p cap)
        (bufBlk p' cap') m m' ∧ VecAt m'.dmem (reg m .rsi) p' cap' len' ∧ StrAt m'.dmem p' len' ∧
      (reg m' .rax ≠ 0#64 → IoErrOk (reg m' .rdx)))

/-! ## `Topology/Inner` -/

/-- `std::fs::read_to_string::inner`. -/
def readStrLabel : Label := "_RNvNvNtCs8ZKwes1zzDd_3std2fs14read_to_string5inner"

/-- **`fs::read_to_string(out, p, n)`** (RDI, RSI, RDX) of the path of `n` bytes at `p`: an error, the word at `out`
`-1`; or a `String`, whose capacity is less. -/
def ReadStrSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, TopoOrOut rt (Kraken.label! readStrLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 24 ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ ∃ σ',
      (Eff rt S σ σ' (fun q ↦ InRange (reg m .rdi) 24 q ∨ IoG q) [] [] m m' ∧
        WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧
        ∃ v, IoErrOk v ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 v.toNat) ∨
      ∃ p cap len, Eff rt S σ σ' (fun q ↦ InRange (reg m .rdi) 24 q ∨ IoG q) [] (bufBlk p cap) m m' ∧
        VecAt m'.dmem (reg m .rdi) p cap len ∧ cap < 2 ^ 64 - 1 ∧ StrAt m'.dmem p len)

/-- `cgroups::quota_v1::{closure#2}`. -/
def quotaReadLabel : Label :=
  "_RNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups8quota_v1s0_0Bb_"

/-- The bytes that `quota_v1`'s closure writes: the two headers, and the statics. -/
def QuotaG [Kraken.Labels] (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (reg m .rdi) 24 q ∨ InRange (reg m .rsi) 24 q ∨ IoG q

/-- **`quota_v1`'s closure `(path, line, name, k)`** (RDI, RSI, RDX, RCX): it reads the number in the file `name` of the
directory `path`, through the buffer `line`. The name has 3 to `2 ^ 61 - 1` bytes, none of them `/`. Afterwards the path's
bytes are the first ones of what it was, or it has at most one byte. RAX and RDX are any words. -/
def QuotaReadSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ p cap n q cap2 n2, TopoOrOut rt (Kraken.label! quotaReadLabel)
    (fun m ↦ IoOk rt S σ tb (bufBlk p cap ++ bufBlk q cap2) m ∧
      OutN σ S tb m (reg m .rdi) 24 ∧ OffB (bufBlk p cap ++ bufBlk q cap2) (reg m .rdi) 24 ∧
      OutN σ S tb m (reg m .rsi) 24 ∧ OffB (bufBlk p cap ++ bufBlk q cap2) (reg m .rsi) 24 ∧
      Apart (reg m .rdi) 24 (reg m .rsi) 24 ∧
      VecAt m.dmem (reg m .rdi) p cap n ∧ VecAt m.dmem (reg m .rsi) q cap2 n2 ∧
      CallerBytes σ S m (reg m .rdx) (reg m .rcx).toNat ∧ 3 ≤ (reg m .rcx).toNat ∧ (reg m .rcx).toNat < 2 ^ 61 ∧
      OffB (bufBlk p cap ++ bufBlk q cap2) (reg m .rdx) (reg m .rcx).toNat ∧
      Apart (reg m .rdi) 24 (reg m .rdx) (reg m .rcx).toNat ∧ Apart (reg m .rsi) 24 (reg m .rdx) (reg m .rcx).toNat ∧
      (∀ i < (reg m .rcx).toNat, ¬ IoG (reg m .rdx + BitVec.ofNat 64 i)) ∧
      ∀ i < (reg m .rcx).toNat, m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) ≠ some 47)
    (fun m m' ↦ ∃ σ' p' cap' n' q' cap2' n2',
      Eff rt S σ σ' (QuotaG m) (bufBlk p cap ++ bufBlk q cap2) (bufBlk p' cap' ++ bufBlk q' cap2') m m' ∧
        VecAt m'.dmem (reg m .rdi) p' cap' n' ∧ VecAt m'.dmem (reg m .rsi) q' cap2' n2' ∧
        ((n' ≤ n ∧ ∀ i < n', m'.dmem.get? (p' + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i)) ∨ n' ≤ 1))

end

end ProverAsm.Runtime.Topo
