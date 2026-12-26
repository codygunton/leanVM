module

public import ProverAsm.Runtime.X64.Topology.IoContract

/-!
# The contracts of std's file status functions in `TOPOLOGY`'s setup

In the form of `Topology/Effect.lean`, with the entry `IoOk` of `Topology/IoContract.lean`, which also has
`TryStatxSpec` and `CStrOpenSpec`. Nothing is said of the attributes. An error is an operating system's code, after
which `OS_FUNCTIONS` holds std's table, or the constant message for a path with a zero byte in it: `exists` reads the
error's kind through the table, or in the message (`StatErr`).

None is an assumption: each names pinned code, and is a hypothesis of its callers' proofs until its own proof lands.
Producers: the modules of `Topology/Stat`.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-! ## Errors -/

/-- The message "file name contained an unexpected NUL byte", an `io::Error`'s constant. -/
def nulMsgLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.74"

/-- **An error of a call of the C library**: a code (tag `2`), `OS_FUNCTIONS` holding std's table. -/
def OsErr [Kraken.Labels] (d : DataMem) (v : BitVec 64) : Prop :=
  v.toNat % 4 = 2 ∧ WordAt d (Kraken.label! hrkOsFunctions).toBitVec 8 (Kraken.label! hrkOsTable).toBitVec.toNat

/-- **An error of a file status function**: a code, or the constant message. -/
def StatErr [Kraken.Labels] (d : DataMem) (v : BitVec 64) : Prop :=
  OsErr d v ∨ v = (Kraken.label! nulMsgLabel).toBitVec

/-! ## `CString::new` -/

/-- `<&[u8] as CString::new::SpecNewImpl>::spec_new_impl`. -/
def cstrNewLabel : Label :=
  "_RNvXs_NvMs_NtNtCsgFX3jaOk65H_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_impl"

/-- The 16-byte constant of its search for a zero byte. -/
def cstrNewPool : Label := ".LCPI55_0"

/-- **`CString::new(out, p, n)`** (RDI, RSI, RDX) of the `n ≥ 23` bytes at `p`. The code relies on a bound, which its
callers give (`384 ≤ n`): its search reads 16 bytes at the first multiple of `8` before it compares with the length.
- no zero byte found: the word at `out` is `-1`, then the address of a block of `n + 1` bytes whose last one is zero,
  and `n + 1`;
- one found: the bytes back as a `Vec` of capacity `n + 1`, whose block the caller frees. -/
def CStrNewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! cstrNewLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 32 ∧
      CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat ∧ 23 ≤ (reg m .rdx).toNat ∧
      CallerBytes σ S m (Kraken.label! cstrNewPool).toBitVec 16 ∧ (Kraken.label! cstrNewPool).toBitVec.toNat % 16 = 0)
    (fun m m' ↦ ∃ σ' q, Eff rt S σ σ' (InRange (reg m .rdi) 32) [] [(q, (reg m .rdx).toNat + 1)] m m' ∧
      (reg m .rdx).toNat + 1 < 2 ^ 63 ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 q.toNat ∧
      ((WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧
          WordAt m'.dmem (reg m .rdi + 16#64) 8 ((reg m .rdx).toNat + 1) ∧
          m'.dmem.get? (q + BitVec.ofNat 64 (reg m .rdx).toNat) = some 0) ∨
        WordAt m'.dmem (reg m .rdi) 8 ((reg m .rdx).toNat + 1)))

/-! ## `try_statx` -/

/-- **`try_statx`**, with what `exists` needs of the error. `TryStatxSpec` follows (`TryStatxOsSpec.weaken`). -/
def TryStatxOsSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! tryStatxLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 176 ∧ CStrAt σ S m (reg m .rdx))
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (fun p ↦ InRange (reg m .rdi) 176 p ∨ IoG p) [] [] m m' ∧
      (WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∨ WordAt m'.dmem (reg m .rdi) 8 1 ∨
        (WordAt m'.dmem (reg m .rdi) 8 2 ∧ ∃ v, OsErr m'.dmem v ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 v.toNat)))

/-! ## `metadata`, and its case of a long path -/

/-- **`Result<Metadata>`** at `o`, 176 bytes: the tag `0` or `1` and the attributes, or `2` and an error at `8`. -/
def AttrRes [Kraken.Labels] (d : DataMem) (o : BitVec 64) : Prop :=
  WordAt d o 8 0 ∨ WordAt d o 8 1 ∨ (WordAt d o 8 2 ∧ ∃ v, StatErr d v ∧ WordAt d (o + 8#64) 8 v.toNat)

/-- The entry of `metadata` and of `run_with_cstr_allocating::<FileAttr>`: `(out, p, n)` in RDI, RSI, RDX. -/
def AttrPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 176 ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat

/-- Their return. -/
def AttrPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ', Eff rt S σ σ' (fun p ↦ InRange (reg m .rdi) 176 p ∨ IoG p) [] [] m m' ∧ AttrRes m'.dmem (reg m .rdi)

/-- `run_with_cstr_allocating::<FileAttr>`: the path of `metadata` copied to the heap. -/
def cstrStatLabel : Label :=
  "_RINvNtNtNtCs8ZKwes1zzDd_3std3sys7helpers14small_c_string24run_with_cstr_allocatingNtNtNtB6_2fs4unix8FileAttrEB8_"

/-- **`run_with_cstr_allocating::<FileAttr>(out, p, n)`**, for a path of at least 384 bytes. -/
def CStrStatSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! cstrStatLabel) (fun m ↦ AttrPre rt S σ tb m ∧ 384 ≤ (reg m .rdx).toNat)
    (AttrPost rt S σ)

/-- `std::sys::fs::metadata`. -/
def metadataLabel : Label := "_RNvNtNtCs8ZKwes1zzDd_3std3sys2fs8metadata"

/-- **`metadata(out, p, n)`** of the path of `n` bytes at `p`. -/
def MetadataSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! metadataLabel) (AttrPre rt S σ tb) (AttrPost rt S σ)

/-! ## `decode_error_kind` -/

/-- `std::sys::io::error::unix::decode_error_kind`, the second word of std's table. -/
def decodeKindLabel : Label :=
  "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind"

/-- Its table of kinds, one byte each. -/
def decodeKindTable : Label :=
  ".Lswitch.table._RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind"

/-- **`decode_error_kind(code)`** (EDI): AL is any kind. -/
def DecodeKindSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! decodeKindLabel)
    (fun m ↦ StackOk m S ∧ m.df = false ∧ Mapped m.dmem (Kraken.label! decodeKindTable).toBitVec 122 ∧
      NoWrap (Kraken.label! decodeKindTable).toBitVec 122)
    (fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false)

/-! ## `exists` -/

/-- `std::sys::fs::exists`. -/
def fsExistsLabel : Label := "_RNvNtNtCs8ZKwes1zzDd_3std3sys2fs6exists"

/-- **`exists(out, p, n)`** (RDI, RSI, RDX): the byte at `out` is `0`, and the next one the answer, or it is `1` and an
error is at `8`. -/
def FsExistsSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! fsExistsLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 16 ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (fun p ↦ InRange (reg m .rdi) 16 p ∨ IoG p) [] [] m m' ∧
      ((WordAt m'.dmem (reg m .rdi) 1 0 ∧ ∃ b ≤ 1, WordAt m'.dmem (reg m .rdi + 1#64) 1 b) ∨
        (WordAt m'.dmem (reg m .rdi) 1 1 ∧ ∃ v, StatErr m'.dmem v ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 v.toNat)))

/-! ## `buffer_capacity_required` -/

/-- `std::fs::buffer_capacity_required`. -/
def bufferCapacityLabel : Label := "_RNvNtCs8ZKwes1zzDd_3std2fs24buffer_capacity_required"

/-- **`buffer_capacity_required(fd)`** (EDI), an `Option<usize>` in RAX and RDX: any size. -/
def BufferCapacitySpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! bufferCapacityLabel) (IoOk rt S σ tb [])
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' IoG [] [] m m' ∧ (reg m' .rax).toNat ≤ 1)

end

public section

theorem OsErr.ok [Kraken.Labels] {d : DataMem} {v : BitVec 64} (h : OsErr d v) : IoErrOk v := by
  have := h.1
  unfold IoErrOk
  omega

/-- The form of `Topology/IoContract.lean`. -/
theorem TryStatxOsSpec.weaken [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : TryStatxOsSpec rt S tb) :
    TryStatxSpec rt S tb := fun σ m hm ↦
  (h σ m hm).mono fun _ hs ↦ hs.imp (fun ⟨h1, h2, σ', e, hr⟩ ↦ ⟨h1, h2, σ', e, hr.imp id fun hr ↦ hr.imp id
    fun ⟨h3, v, hv, h4⟩ ↦ ⟨h3, v, hv.ok, h4⟩⟩) id

end

end ProverAsm.Runtime.Topo
