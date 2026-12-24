module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ByteNorm
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym.Walk
public import Elf.X64.Frame

/-!
# Facts the heads of `fold_group` share

- `apart_of_bytes`: two runs of bytes that share no byte are apart.
- `stack_mapped`: the bytes of the stack `StackOk` maps.
- `ks_get`: the bytes of `committed`'s words (`KsAt`).
- `load_byteN`: a byte of an 8-byte load is the byte of memory.
- `col_byte`: a column's byte, `bnorm`'s `ld` reference to a word of `committed`, as `colsOf` has it.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

public section

/-- Two runs of bytes, neither wrapping around, that share no byte are apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold Apart
  have := a.isLt
  have := b.isLt
  refine Classical.byContradiction fun hc ↦ ?_
  let i := if a.toNat ≤ b.toNat then 0 else a.toNat - b.toNat
  have hi : i < n' := by simp only [i]; split <;> omega
  refine h i hi ?_
  simp only [InRange]
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by simp only [i]; split <;> omega)]
  simp only [i]
  split <;> omega

/-- A byte of a run, by its offset. -/
theorem inRange_off {a : BitVec 64} {n i : Nat} (hn : n ≤ 2 ^ 64) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **The stack's bytes**: `n` bytes from `a` below RSP, inside the `S` bytes and the return
address. -/
theorem stack_mapped {m : MachineData} {S a n : Nat} (hst : StackOk m S) (ha : a ≤ S)
    (hn : n ≤ a + 8) : Mapped m.dmem (rspOf m - BitVec.ofNat 64 a) n := fun i hi ↦ by
  have hS := hst.1
  have := hst.2.2 (S - a + i) (by omega)
  have e : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - a + i) =
      rspOf m - BitVec.ofNat 64 a + BitVec.ofNat 64 i := by
    have := (rspOf m).isLt
    have := hst.2.1
    have h1 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S :=
      KeccakGkr.toNat_sub_of_le (by omega)
    have h2 : (rspOf m - BitVec.ofNat 64 a).toNat = (rspOf m).toNat - a :=
      KeccakGkr.toNat_sub_of_le (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), toNat_add_ofNat _ _ (by rw [h2]; omega), h1, h2]
    omega
  rwa [e] at this

/-- **The stack's bytes are the call's**: `a + 8` bytes from `a` below RSP, `a ≤ S`. -/
theorem scratchRet_of_below {m : MachineData} {S a : Nat} (hst : StackOk m S) (ha : a ≤ S)
    {p : BitVec 64} (hp : InRange (rspOf m - BitVec.ofNat 64 a) (a + 8) p) : scratchRet m S p := by
  have := hst.1
  have := hst.2.1
  rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
    KeccakGkr.toNat_sub_of_le (by omega)] at hp
  omega

/-- A `usize`'s 8 bytes are mapped. -/
theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : Mapped d a 8 :=
  fun i hi ↦ by
    have := h.2 i (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)
    rw [this]
    rfl

/-- A word's eight `byteOf`s at `a` are the word. -/
theorem wordAt_of_byteOfs {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (byteOf x))) : WordAt d a 8 x.toNat := by
  refine wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi ↦ ?_
  have := h i (by simpa using hi)
  rw [this]
  simp only [List.getElem_map, List.getElem_range, byteOf]
  rw [Nat.pow_mul]

/-- A `usize`'s bytes are its `byteOf`s. -/
theorem UsizeAt.bytes {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) :
    BytesAt d a ((List.range 8).map (byteOf (BitVec.ofNat 64 v))) := by
  have e : LeanVM.Protocol.KeccakHash.wordBytes v.toUInt64 =
      (List.range 8).map (byteOf (BitVec.ofNat 64 v)) := by
    apply List.ext_getElem (by simp [LeanVM.Protocol.KeccakHash.wordBytes])
    intro i h1 h2
    have hi : i < 8 := by simpa using h2
    simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range, byteOf]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      show (8 * i).toUInt64.toNat % 64 = 8 * i by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega]
  rw [← e]
  exact h.2

/-- A `usize` is a word. -/
theorem UsizeAt.wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) :
    WordAt d a 8 v := by
  have := wordAt_of_byteOfs (UsizeAt.bytes h)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1] at this

/-- Element `i` of a list of 8-byte runs, byte `c`. -/
theorem getElem_flatMap8 : ∀ (xs : List K) (i c : Nat) (_hi : i < xs.length) (_hc : c < 8),
    (xs.flatMap K.toBytes)[8 * i + c]? = some ((xs[i].lane >>> (8 * c).toUInt64).toUInt8)
  | x :: xs, 0, c, _, hc => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
    simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, hc]
  | x :: xs, i + 1, c, hi, hc => by
    rw [List.flatMap_cons, List.getElem?_append_right (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
    have hl : (K.toBytes x).length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    rw [hl, show 8 * (i + 1) + c - 8 = 8 * i + c by omega,
      getElem_flatMap8 xs i c (by simp at hi; omega) hc]
    simp

/-- **A byte of `committed`**: byte `c` of word `i`. -/
theorem ks_get {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {i c : Nat}
    (hi : i < xs.length) (hc : c < 8) :
    d.get? (a + BitVec.ofNat 64 (8 * i + c)) = some ((xs[i].lane >>> (8 * c).toUInt64).toUInt8) := by
  have hlen : ∀ ys : List K, (ys.flatMap K.toBytes).length = 8 * ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
      omega
  have hlen := hlen xs
  have hlt : 8 * i + c < (xs.flatMap K.toBytes).length := by omega
  rw [h.2 _ hlt]
  have := getElem_flatMap8 xs i c hi hc
  rw [List.getElem?_eq_getElem hlt] at this
  exact congrArg some (Option.some.inj this)

/-- **A byte of a load**: byte `c` of the 8-byte load at `o` in region `r`, as a number. -/
theorem load_byteN [Kraken.Labels] (env : Env) (r o : Nat) {c : Nat} (hc : c < 8) :
    byteN (env.load r o 8).toNat c =
      ((env.mem0.get? (env.base r + BitVec.ofNat 64 (o + c))).getD 0).toNat := by
  rw [← byteOf_load hc (le_refl 8), byteOf]
  simp [byteN, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

/-! ## Walks -/

/-- The registers `rs` are their atoms. -/
@[expose] def keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

theorem reg_of_keeps {S : SState} {rs : List Reg64} (h : keeps S rs = true) {r : Reg64} (hr : r ∈ rs) :
    S.reg r = some (.reg r) := by
  unfold keeps at h
  rw [List.all_eq_true] at h
  exact beq_iff_eq.mp (h r hr)

/-- **A register a walk keeps** is the environment's. -/
theorem Match.reg_kept [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {rs : List Reg64} (h : keeps S rs = true) {r : Reg64} (hr : r ∈ rs) :
    reg m r = env.regs r :=
  hm.regs r _ (reg_of_keeps h hr)


section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_df (hp : Placed code k) (hdk : DfKept) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  ((walk_cases hp hw hwf hret hpc hm (R := fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st')
    fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h⟩).dfKept hdk).mono fun _ ⟨⟨lf, hlf, h⟩, hdf⟩ ↦
      ⟨lf, hlf, h, hdf⟩

end

/-! ### The checks that pass -/

/-- **A slot inside `committed` does not borrow**: with `idx + 64 ≤ len`, the bounds check's first
leaf (`len < idx`, `slice_index_fail`) is not taken. -/
theorem not_borrow [Kraken.Labels] {env : Env} {a b : Sym} {len idx : Nat}
    {rest : List (SBool × Bool)} (h : CondsOk env ((SBool.cmp .ult .W64 a b, true) :: rest))
    (ha : a.eval env = BitVec.ofNat 64 len) (hb : b.eval env = BitVec.ofNat 64 idx)
    (hlen : len < 2 ^ 64) (hidx : idx < 2 ^ 64) (hfit : idx + 64 ≤ len) : False := by
  simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, ha, hb] at h
  have h1 := h.1
  rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hidx] at h1
  omega

/-- **A slot inside `committed` is not short**: with `idx + 64 ≤ len`, the bounds check's second
leaf (`len - idx ≤ 63`, `slice_index_fail`) is not taken. -/
theorem not_short [Kraken.Labels] {env : Env} {a b : Sym} {len idx : Nat}
    {rest : List (SBool × Bool)}
    (h : CondsOk env (((SBool.cmp .ult .W64 (.bin .sub .W64 a b) (.lit 63)).or
      (SBool.cmp .eq .W64 (.bin .sub .W64 a b) (.lit 63)), true) :: rest))
    (ha : a.eval env = BitVec.ofNat 64 len) (hb : b.eval env = BitVec.ofNat 64 idx)
    (hlen : len < 2 ^ 64) (hidx : idx < 2 ^ 64) (hfit : idx + 64 ≤ len) : False := by
  simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, Bool.or_eq_true, Sym.eval,
    BinOp.apply, ext_W64, ha, hb] at h
  have hsub : (BitVec.ofNat 64 len - BitVec.ofNat 64 idx).toNat = len - idx := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
      Nat.mod_eq_of_lt hidx]
    omega
  rcases h.1 with h1 | h1
  · rw [BitVec.ult, decide_eq_true_eq, hsub] at h1
    simp only [BitVec.toNat_ofNat] at h1
    rw [show (63 : Nat) % 2 ^ Width.W64.bits = 63 from rfl] at h1
    omega
  · have h2 := congrArg BitVec.toNat (beq_iff_eq.mp h1)
    rw [hsub] at h2
    simp only [BitVec.toNat_ofNat] at h2
    rw [show (63 : Nat) % 2 ^ Width.W64.bits = 63 from rfl] at h2
    omega

/-- **An equality check that holds is passed**: the leaf of `s ≠ t` is not taken when `s` and `t`
evaluate alike (the `BitFold`'s `assert_eq!`s). -/
theorem not_ne [Kraken.Labels] {env : Env} {s t : Sym} {rest : List (SBool × Bool)}
    (h : CondsOk env (((SBool.cmp .eq .W64 s t).not, true) :: rest))
    (hst : s.eval env = t.eval env) : False := by
  simp only [CondsOk, AllOf] at h
  have h1 := h.1
  simp only [SBool.eval, CmpOp.apply, hst, beq_self_eq_true, Bool.not_true] at h1
  exact absurd h1 (by decide)

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
