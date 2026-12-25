module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.HostJt
public import ProverX64V3Clmul.Execute.WalkMem.Witness.Rt

/-!
# The witness's read-only data

Each read-only object of `walk::<Mem>`'s precondition in its section (`roByte`): the jump tables
(`jtAt`), the walk's lookups and the Keccak handler's tables (`walkConsts`), the hints' callees'
lookups and `FROBENIUS` (`hintsConsts`), the closure's vtable (`vtableAt`), `TABLE` not yet built
(`dlogTableAt`). The regions (`roData`, `constRegs`, `TABLE`) lie each in its section (`InSec`),
so every apartness the precondition asks is arithmetic on the sections' addresses.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (keccakCells)

/-! ## The sections' bytes -/

theorem roByte_jt {t o : Nat} (ht : t < 3) (ho : o < 4 * jtSize t) :
    roByte t o = wb (jtVal t (o / 4)).toNat (o % 4) := by
  unfold roByte
  rw [ite_eq_left ht, ite_eq_left ho]

theorem roByte_spill {j o : Nat} (hj : j = 6 ∨ (10 ≤ j ∧ j < 17)) :
    roByte j o = Field.Inv.spillBytes.getD o 0 := by
  unfold roByte
  rcases hj with rfl | hj
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]

theorem roByte_frob (o : Nat) : roByte 17 o = wb (frobW (o / 2048) (o % 2048 / 8)).toNat (o % 8) :=
  rfl

theorem getD_of_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem roByte_vt {o : Nat} (h : 32 ≤ o) :
    roByte 18 o = wb (Kraken.label! tableClosureLabel).toBitVec.toNat (o - 32) := by
  simp [roByte, h]

theorem roByte_tbl {o : Nat} (h : 656 ≤ o) : roByte 19 o = wb 3 (o - 656) := by
  simp [roByte, h]

/-- Section `21` below `0x100`: the line template. -/
theorem roByte_21_lo {o : Nat} (h : o < 0x100) :
    roByte 21 o = (ProverX64V3Clmul.Execute.errConsts.getD 1 ("", [])).2.getD o 0 := by
  simp [roByte, Nat.not_le.mpr h, Nat.not_le.mpr (Nat.lt_trans h (by decide) : o < 0x400)]

/-- Section `21` from `0x100` to `0x400`: `Stream::pop`'s templates, `64` bytes apart (`popAddr`). -/
theorem roByte_21_hi {o : Nat} (h : 0x100 ≤ o) (h' : o < 0x400) :
    roByte 21 o = (ProverX64V3Clmul.Execute.errConsts.getD (2 + (o - 0x100) / 0x40) ("", [])).2.getD
      ((o - 0x100) % 0x40) 0 := by
  simp [roByte, h, Nat.not_le.mpr h']

/-- Section `21` from `0x400`: `format_inner`'s constants, `256` bytes apart (`fmtAddr`). -/
theorem roByte_21_fmt {o : Nat} (h : 0x400 ≤ o) :
    roByte 21 o = (ProverX64V3Clmul.Execute.errConsts.getD (5 + (o - 0x400) / 0x100) ("", [])).2.getD
      ((o - 0x400) % 0x100) 0 := by
  simp [roByte, h]

/-- A section's bytes from `bs`. -/
theorem bytesAt_sec {j : Nat} (hj : j < 37) {bs : List UInt8} (hb : bs.length ≤ 0x2000)
    (h : ∀ i < bs.length, roByte j i = bs.getD i 0) : BytesAt wmem (A (roAddr j)) bs :=
  bytesAt_wmem (by addr) fun i hi ↦ by
    rw [toNat_A (by simp only [roAddr, roBase]; omega), byteAt_ro hj (by omega), h i hi,
      getD_of_lt _ hi]

/-- `place_value`'s pool `k`'s byte `i`, in section `9`'s slot (`pvByte`). -/
theorem byteAt_pv {k i : Nat} (hk : k < 6) (hi : i < 0x20) :
    byteAt (pvAddr k + i) = ((SegWalk.placeValueTables.getD k ("", [])).2).getD i 0 := by
  rw [show pvAddr k + i = roAddr 9 + (0x100 + 0x20 * k + i) by simp only [pvAddr]; omega,
    byteAt_ro (by decide) (by omega), roByte_9, pvByte, ite_eq_left (by omega),
    ite_eq_right (by omega), show (0x100 + 0x20 * k + i - 0x100) / 0x20 = k by omega,
    show (0x100 + 0x20 * k + i - 0x100) % 0x20 = i by omega]

/-- **`place_value`'s pool `t`**, its `k`-th, at `pvAddr k`: its bytes, aligned (`TableDataAt`). -/
theorem tableDataAt_pv {k : Nat} (hk : k < 6) {t : Label × List UInt8}
    (ht : SegWalk.placeValueTables.getD k ("", []) = t)
    (ha : addrOf t.1 = BitVec.ofNat 64 (pvAddr k)) (hl : t.2.length ≤ 0x20)
    (hal : (BitVec.ofNat 64 (pvAddr k)).toNat % ProverAsm.Statement.tableAlign t.1 = 0) :
    ProverAsm.Statement.TableDataAt wmem t := by
  show BytesAt wmem (addrOf t.1) t.2 ∧ (addrOf t.1).toNat % ProverAsm.Statement.tableAlign t.1 = 0
  rw [ha]
  have e : (BitVec.ofNat 64 (pvAddr k)).toNat = pvAddr k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [pvAddr, roAddr, roBase]; omega)]
  refine ⟨bytesAt_wmem (by rw [e]; simp only [pvAddr, roAddr, roBase]; omega) fun i hi ↦ ?_, hal⟩
  rw [e, byteAt_pv hk (by omega), ht, getD_of_lt _ hi]

/-- **`linkSecs`' pool `k`** at `linkAddr k`: its bytes (`linkBytes`), 16-aligned. -/
theorem linkPool_w {k : Nat} (hk : k < 3) {bs : List UInt8} (hb : linkBytes.getD k [] = bs)
    (hl : bs.length ≤ 0x40) :
    BytesAt wmem (BitVec.ofNat 64 (linkAddr k)) bs ∧
      (BitVec.ofNat 64 (linkAddr k)).toNat % 16 = 0 := by
  have e : (BitVec.ofNat 64 (linkAddr k)).toNat = linkAddr k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [linkAddr, srAddr, roAddr, roBase]; omega)]
  refine ⟨bytesAt_wmem (by rw [e]; simp only [linkAddr, srAddr, roAddr, roBase]; omega) fun i hi ↦ ?_,
    by rw [e]; simp only [linkAddr, srAddr, roAddr, roBase]; omega⟩
  rw [e, show linkAddr k + i = roAddr 9 + (0x400 + 0x40 * (20 + k) + i) by
      simp only [linkAddr, srAddr]; omega,
    byteAt_ro (by decide) (by omega), roByte_9, pvByte, ite_eq_left (by omega),
    ite_eq_left (by omega), show (0x400 + 0x40 * (20 + k) + i - 0x400) / 0x40 = 20 + k by omega,
    show (0x400 + 0x40 * (20 + k) + i - 0x400) % 0x40 = i by omega, srByte,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left, hb, getD_of_lt _ hi]

/-! ## The jump tables -/

/-- **The jump tables**, the code placed at `k`. -/
theorem jtAt {k : Nat} (hpl : Placed ExecuteMem.code k) : JtAt wmem k := by
  intro t ht
  have hs : jtSize t ≤ 16 := by
    match t, ht with
    | 0, _ | 1, _ | 2, _ => decide
  rw [addr_jt ht]
  refine ⟨wmem_mapped _ _, by unfold NoWrap; addr, fun j hj ↦ ⟨jtVal t j, ?_, ?_⟩⟩
  · refine roWord (o := 4 * j) (j := t) (by addr) (by omega) (by omega) (jtVal t j).isLt
      fun i hi ↦ ?_
    rw [roByte_jt ht (by omega), show (4 * j + i) / 4 = j by omega,
      show (4 * j + i) % 4 = i by omega]
  · rw [jt_val t ht j hj, hpl.label (jt_label t ht j hj)]

/-! ## The walk's constants -/

theorem cells_lt : ∀ c < 17, (keccakCells.getD c (0, 0)).1 < 256 ^ 8 ∧
    (keccakCells.getD c (0, 0)).2 < 256 ^ 8 := by decide

/-- **The walk's own read-only data.** -/
theorem walkConsts : WalkConsts wmem := by
  refine ⟨?_, ?_, ?_, ?_, ⟨fun c hc ↦ ?_, ?_, fun i hi ↦ ?_, fun t ht ↦ ?_⟩, fun p hp ↦ ?_⟩
  · rw [addr_lcpi1]
    exact bytesAt_sec (by decide) (by decide) fun i _ ↦ roByte_spill (.inl rfl)
  · rw [addr_lcpi1]; decide
  · rw [addr_lcpi0]
    exact bytesAt_sec (by decide) (by decide) fun i _ ↦ rfl
  · rw [addr_lcpi0]; decide
  · have hc' : c < 17 := hc
    have e : keccakCells.getD c (0, 0) = keccakCells[c] := getD_of_lt _ hc
    rw [addr_cellParts]
    refine ⟨roWord (o := 16 * c) (j := 7) (by addr) (by decide) (by omega)
        (e ▸ (cells_lt c hc').1) fun i hi ↦ ?_, roWord (o := 16 * c + 8) (j := 7) (by addr)
        (by decide) (by omega) (e ▸ (cells_lt c hc').2) fun i hi ↦ ?_⟩
    · show wb _ _ = _
      rw [ite_eq_left (show (16 * c + i) % 16 < 8 by omega), show (16 * c + i) / 16 = c by omega,
        show (16 * c + i) % 8 = i by omega, e]
      exact rfl
    · show wb _ _ = _
      rw [ite_eq_right (show ¬ (16 * c + 8 + i) % 16 < 8 by omega),
        show (16 * c + 8 + i) / 16 = c by omega, show (16 * c + 8 + i) % 8 = i by omega, e]
      exact rfl
  · show BytesAt wmem (addrOf ProverAsm.Statement.Keccak.rcLabel) ProverAsm.Statement.Keccak.rcBytes
    rw [addr_rc]
    exact bytesAt_sec (by decide) (by rw [rcBytes_length]; decide) fun i _ ↦ rfl
  · rw [addr_zeroWord]
    exact roWord (o := 8 * i) (j := 9) (by addr) (by decide) (by omega) (by decide)
      fun k hk ↦ by rw [roByte_9, pvByte, ite_eq_right (by omega)]; simp [wb]
  · -- `place_value`'s pools, in section `9`'s slot.
    simp only [SegWalk.placeValueTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tableDataAt_pv (k := 0) (by decide) rfl addr_pv0 (by decide) (by decide +kernel)
    · exact tableDataAt_pv (k := 1) (by decide) rfl addr_pv1 (by decide) (by decide +kernel)
    · exact tableDataAt_pv (k := 2) (by decide) rfl addr_pv2 (by decide) (by decide +kernel)
    · exact tableDataAt_pv (k := 3) (by decide) rfl addr_pv3 (by decide) (by decide +kernel)
    · exact tableDataAt_pv (k := 4) (by decide) rfl addr_pv4 (by decide) (by decide +kernel)
    · exact tableDataAt_pv (k := 5) (by decide) rfl addr_pv5 (by decide) (by decide +kernel)
  · simp only [memLinkPools, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show BytesAt wmem (addrOf memLinkPoolLabel) _ ∧ (addrOf memLinkPoolLabel).toNat % 16 = 0
      rw [addr_memLinkPool]; exact linkPool_w (k := 0) (by decide) rfl (by decide)
    · show BytesAt wmem (addrOf HashTable.linksPoolLabel) _ ∧
        (addrOf HashTable.linksPoolLabel).toNat % 16 = 0
      rw [addr_linksRehashPool]; exact linkPool_w (k := 1) (by decide) rfl (by decide)

/-! ## The hints' callees' constants -/

theorem frobAt : Field.Inv.FrobeniusAt wmem (addrOf Field.Inv.frobLabel) := by
  intro j hj i hi
  rw [addr_frob]
  intro b hb
  simp only [List.length_map, List.length_range] at hb
  rw [List.getElem_map, List.getElem_range, byteOf_eq, wmem_get,
    show (A (roAddr 17) + BitVec.ofNat 64 (2048 * j) + BitVec.ofNat 64 (8 * i) +
      BitVec.ofNat 64 b).toNat = roAddr 17 + (2048 * j + 8 * i + b) by addr,
    byteAt_ro (by decide) (by omega), roByte_frob, show (2048 * j + 8 * i + b) / 2048 = j by omega,
    show (2048 * j + 8 * i + b) % 2048 / 8 = i by omega, show (2048 * j + 8 * i + b) % 8 = b by omega]
  simp [Field.Frobenius.tableVec, frobW, wb]

/-- `n` bytes from section `j`'s start plus `o` are read-only data: not the runtime's, off any
stack of at most `0x40000000 - 8` bytes. -/
theorem constArea {S : Nat} (hS : S + 8 ≤ 0x40000000) {a : BitVec 64} {n : Nat}
    (ha : roBase ≤ a.toNat) (hn : a.toNat + n ≤ roAddr 37) : ConstArea wσ wm S a n := by
  refine ⟨by unfold NoWrap; simp only [roAddr, roBase] at hn; omega, ?_, fun i hi ho ↦ ?_⟩
  · unfold Apart
    rw [wm_rsp]
    left
    have e : (A rspA - BitVec.ofNat 64 S).toNat = rspA - S :=
      toNat_A_sub (by decide) (by simp only [rspA]; omega)
    rw [e]
    simp only [rspA, roAddr, roBase] at *
    omega
  · rcases own_toNat ho with h | ⟨h, -⟩ <;>
    · rw [toNat_add_ofNat _ _ (by simp only [roAddr, roBase] at hn; omega)] at h
      simp only [roAddr, roBase] at *
      omega

/-- **`__errno_location`'s GOT slot**: data memory off any stack of at most `0x40000000 - 8` bytes, below
`TABLE`. -/
theorem errnoSlot {S : Nat} (hS : S + 8 ≤ 0x40000000) : OnceErrnoSlot S wm ∧
    Apart (addrOf tableLabel) tableBytes (gotAddr "__errno_location") 8 := by
  have e : (A rspA - BitVec.ofNat 64 S).toNat = rspA - S := toNat_A_sub (by decide) (by simp only [rspA]; omega)
  have eg : (BitVec.ofNat 64 0xA068 : BitVec 64).toNat = 0xA068 := by decide
  refine ⟨.of_apart (by exact wmem_mapped _ _) ?_ ?_ ?_, ?_⟩
  · unfold NoWrap; rw [host_errno]; decide
  · unfold NoWrap; rw [wm_rsp, e]; simp only [rspA]; omega
  · unfold Apart
    rw [wm_rsp, e, host_errno, eg]
    simp only [rspA]
    omega
  · unfold Apart
    rw [host_errno, addr_table]
    right
    addr

/-- **The hints' callees' constants.** -/
theorem hintsConsts {S : Nat} (hS : S + 8 ≤ 0x40000000) : HintsConsts wσ wm S := by
  refine ⟨fun l hl ↦ ?_, ⟨frobAt, errnoSlot hS⟩, ?_⟩
  · obtain ⟨i, hi, he⟩ := addr_lookup hl
    rw [he]
    refine ⟨bytesAt_sec (by omega) (by decide) fun o _ ↦ roByte_spill (.inr (by omega)),
      by simp only [roAddr, roBase, BitVec.toNat_ofNat]; omega,
      constArea hS (by addr) (by addr)⟩
  · rw [addr_frob]
    exact constArea hS (by addr) (by addr)

/-- **The closure's vtable.** -/
theorem vtableAt : VtableAt wmem := by
  rw [VtableAt, addr_vtable]
  refine ⟨roWord (o := 32) (j := 18) (by addr) (by decide) (by decide) (BitVec.isLt _)
    fun i hi ↦ ?_, by unfold NoWrap; addr⟩
  rw [roByte_vt (by omega), Nat.add_sub_cancel_left]

theorem vtableOffStack {S : Nat} (hS : S + 8 ≤ 0x40000000) : VtableOffStack wσ wm S := by
  unfold VtableOffStack
  rw [addr_vtable]
  exact constArea hS (by addr) (by addr)

/-! ## `TABLE` -/

theorem table_toNat : (addrOf tableLabel).toNat = roAddr 19 := by
  rw [addr_table]; addr

/-- **`TABLE`, not built.** -/
theorem dlogTableAt : DlogTableAt wσ wmem none := by
  refine ⟨wmem_mapped _ _, by unfold NoWrap; rw [table_toNat]; decide, fun p hp ho ↦ ?_,
    fun l hl i hi hin ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hin⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    have := toNat_of_inRange (by rw [table_toNat]; decide) hin
    rw [table_toNat] at this
    simp only [tableBytes] at this
    rcases own_toNat ho with h | ⟨h, -⟩ <;> simp only [roAddr, roBase] at * <;> omega
  · have := toNat_of_inRange (by rw [table_toNat]; decide) hin
    rw [table_toNat] at this
    simp only [tableBytes] at this
    have := gotAddr_toNat hl hi
    have := (runtimeSyms_idx l hl).1
    simp only [roAddr, roBase] at *
    omega
  · rw [addr_table]
    exact roWord (o := 656) (j := 19) (by addr) (by decide) (by decide) (by decide) fun i hi ↦ by
      rw [roByte_tbl (by omega), Nat.add_sub_cancel_left]

/-! ## The regions in their sections -/

/-- The region `r` lies in section `j`. -/
def InSec (j : Nat) (r : Region) : Prop :=
  roAddr j ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ roAddr j + 0x2000

theorem inSec_at {j n : Nat} (hj : j < 37) (hn : n ≤ 0x2000) : InSec j (A (roAddr j), n) := by
  unfold InSec
  simp only [A, roAddr, roBase, BitVec.toNat_ofNat]
  omega

/-- `Stream::pop`'s template `k` lies in section `21`'s slot. -/
theorem inSec_pop {k n : Nat} (hk : k < 3) (hn : n ≤ 0x40) :
    InSec 21 (BitVec.ofNat 64 (popAddr k), n) := by
  unfold InSec
  simp only [popAddr, roAddr, roBase, BitVec.toNat_ofNat]
  omega

/-- `format_inner`'s constant `k` lies in section `21`'s slot. -/
theorem inSec_fmt {k n : Nat} (hk : k < 2) (hn : n ≤ 0x100) :
    InSec 21 (BitVec.ofNat 64 (fmtAddr k), n) := by
  unfold InSec
  simp only [fmtAddr, roAddr, roBase, BitVec.toNat_ofNat]
  omega

/-- `place_value`'s pool `k` lies in section `9`'s slot. -/
theorem inSec_pv {k n : Nat} (hk : k < 6) (hn : n ≤ 0x20) :
    InSec 9 (BitVec.ofNat 64 (pvAddr k), n) := by
  unfold InSec
  simp only [pvAddr, roAddr, roBase, BitVec.toNat_ofNat]
  omega

/-- `linkSecs`' pool `k` lies in section `9`'s slot. -/
theorem inSec_link {k n : Nat} (hk : k < 3) (hn : n ≤ 0x40) :
    InSec 9 (BitVec.ofNat 64 (linkAddr k), n) := by
  unfold InSec
  simp only [linkAddr, srAddr, roAddr, roBase, BitVec.toNat_ofNat]
  omega

/-- The walk's read-only data in sections `0` to `9`. -/
theorem roData_sec : ∀ r ∈ roData, ∃ j < 10, InSec j r := by
  intro r hr
  simp only [roData, keccakRoLabels_eq, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨q, hq, rfl⟩)
  · have : jtSize t ≤ 16 := by match t, ht with | 0, _ | 1, _ | 2, _ => decide
    exact ⟨t, by omega, by rw [addr_jt ht]; exact inSec_at (by omega) (by omega)⟩
  · exact ⟨3, by decide, by rw [addr_names]; exact inSec_at (by decide) (by decide)⟩
  · exact ⟨4, by decide, by rw [addr_namesRel]; exact inSec_at (by decide) (by decide)⟩
  · exact ⟨5, by decide, by rw [addr_lcpi0]; exact inSec_at (by decide) (by decide)⟩
  · exact ⟨6, by decide, by rw [addr_lcpi1]; exact inSec_at (by decide) (by decide)⟩
  · exact ⟨9, by decide, by rw [addr_memLinkPool]; exact inSec_link (by decide) (by decide)⟩
  · exact ⟨9, by decide, by rw [addr_linksRehashPool]; exact inSec_link (by decide) (by decide)⟩
  · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨7, by decide, by rw [addr_cellParts]; exact inSec_at (by decide) (by decide)⟩
    · exact ⟨8, by decide, by rw [addr_rc]; exact inSec_at (by decide) (by decide)⟩
    · exact ⟨9, by decide, by rw [addr_zeroWord]; exact inSec_at (by decide) (by decide)⟩
    · exact ⟨9, by decide, by rw [addr_pv0]; exact inSec_pv (by decide) (by decide)⟩
    · exact ⟨9, by decide, by rw [addr_pv1]; exact inSec_pv (by decide) (by decide)⟩
    · exact ⟨9, by decide, by rw [addr_pv2]; exact inSec_pv (by decide) (by decide)⟩
    · exact ⟨9, by decide, by rw [addr_pv3]; exact inSec_pv (by decide) (by decide)⟩
    · exact ⟨9, by decide, by rw [addr_pv4]; exact inSec_pv (by decide) (by decide)⟩
    · exact ⟨9, by decide, by rw [addr_pv5]; exact inSec_pv (by decide) (by decide)⟩

/-- The hints' callees' constants in sections `10` to `18`. -/
theorem constRegs_sec : ∀ r ∈ constRegs, ∃ j, 10 ≤ j ∧ j < 19 ∧ InSec j r := by
  intro r hr
  simp only [constRegs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨l, hl, rfl⟩ | rfl | rfl
  · obtain ⟨i, hi, he⟩ := addr_lookup hl
    exact ⟨10 + i, by omega, by omega, by rw [he]; exact inSec_at (by omega) (by decide)⟩
  · exact ⟨17, by decide, by decide, by rw [addr_frob]; exact inSec_at (by decide) (by decide)⟩
  · refine ⟨18, by decide, by decide, ?_⟩
    rw [addr_vtable]
    unfold InSec
    simp only [roAddr, roBase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem inSec_toNat {j : Nat} {r : Region} (h : InSec j r) (hj : j < 37) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : roAddr j ≤ p.toNat ∧ p.toNat < roAddr j + 0x2000 := by
  have := toNat_of_inRange (by unfold InSec at h; simp only [roAddr, roBase] at *; omega) hp
  unfold InSec at h
  omega

/-- Regions in sections other than `TABLE`'s are apart from it. -/
theorem offTable_of {rs : List Region} (h : ∀ r ∈ rs, ∃ j < 37, j ≠ 19 ∧ InSec j r) :
    OffTable none rs :=
  fun r hr ↦ ⟨by
    obtain ⟨j, hj, hj', hs⟩ := h r hr
    unfold Apart InSec at *
    rw [table_toNat]
    simp only [roAddr, roBase, tableBytes] at *
    omega, fun _ h ↦ nomatch h⟩

/-! ## The strings `ExecError::new` reads -/

open ProverX64V3Clmul.Execute (errConsts errConstRegions unknownFnLabel lineTemplateLabel
  popMissingLabel popExhaustedLabel popLengthLabel ErrConstsAt)

/-- `Stream::pop`'s template `k`'s byte `i`, in section `21`'s slot. -/
theorem byteAt_pop {k i : Nat} (hk : k < 3) (hi : i < 0x40) :
    byteAt (popAddr k + i) = (errConsts.getD (2 + k) ("", [])).2.getD i 0 := by
  rw [show popAddr k + i = roAddr 21 + (0x100 + 0x40 * k + i) by simp only [popAddr]; omega,
    byteAt_ro (by decide) (by omega), roByte_21_hi (by omega) (by omega),
    show (0x100 + 0x40 * k + i - 0x100) / 0x40 = k by omega,
    show (0x100 + 0x40 * k + i - 0x100) % 0x40 = i by omega]

/-- **`Stream::pop`'s template `k`** at `popAddr k`: its bytes. -/
theorem bytesAt_pop {k : Nat} (hk : k < 3) {bs : List UInt8}
    (hb : (errConsts.getD (2 + k) ("", [])).2 = bs) (hl : bs.length ≤ 0x40) :
    BytesAt wmem (BitVec.ofNat 64 (popAddr k)) bs := by
  have e : (BitVec.ofNat 64 (popAddr k)).toNat = popAddr k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [popAddr, roAddr, roBase]; omega)]
  refine bytesAt_wmem (by rw [e]; simp only [popAddr, roAddr, roBase]; omega) fun i hi ↦ ?_
  rw [e, byteAt_pop hk (by omega), hb, getD_of_lt _ hi]

/-- `format_inner`'s constant `k`'s byte `i`, in section `21`'s slot. -/
theorem byteAt_fmt {k i : Nat} (hk : k < 2) (hi : i < 0x100) :
    byteAt (fmtAddr k + i) = (errConsts.getD (5 + k) ("", [])).2.getD i 0 := by
  rw [show fmtAddr k + i = roAddr 21 + (0x400 + 0x100 * k + i) by simp only [fmtAddr]; omega,
    byteAt_ro (by decide) (by omega), roByte_21_fmt (by omega),
    show (0x400 + 0x100 * k + i - 0x400) / 0x100 = k by omega,
    show (0x400 + 0x100 * k + i - 0x400) % 0x100 = i by omega]

/-- **`format_inner`'s constant `k`** at `fmtAddr k`: its bytes. -/
theorem bytesAt_fmt {k : Nat} (hk : k < 2) {bs : List UInt8}
    (hb : (errConsts.getD (5 + k) ("", [])).2 = bs) (hl : bs.length ≤ 0x100) :
    BytesAt wmem (BitVec.ofNat 64 (fmtAddr k)) bs := by
  have e : (BitVec.ofNat 64 (fmtAddr k)).toNat = fmtAddr k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [fmtAddr, roAddr, roBase]; omega)]
  refine bytesAt_wmem (by rw [e]; simp only [fmtAddr, roAddr, roBase]; omega) fun i hi ↦ ?_
  rw [e, byteAt_fmt hk (by omega), hb, getD_of_lt _ hi]

/-- The strings are sections `20` and `21` (`Stream::pop`'s templates and `format_inner`'s constants in
`21`'s slot). -/
theorem errConstRegions_sec : ∀ r ∈ errConstRegions, ∃ j, 20 ≤ j ∧ j < 22 ∧ InSec j r := by
  intro r hr
  simp only [errConstRegions, errConsts, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨20, by decide, by decide, by rw [addr_unknownFn]; exact inSec_at (by decide) (by decide)⟩
  · exact ⟨21, by decide, by decide, by rw [addr_lineTemplate]; exact inSec_at (by decide) (by decide)⟩
  · exact ⟨21, by decide, by decide, by rw [addr_popMiss]; exact inSec_pop (by decide) (by decide)⟩
  · exact ⟨21, by decide, by decide, by rw [addr_popExh]; exact inSec_pop (by decide) (by decide)⟩
  · exact ⟨21, by decide, by decide, by rw [addr_popLen]; exact inSec_pop (by decide) (by decide)⟩
  · exact ⟨21, by decide, by decide, by
      rw [addr_fmtDigits, fmtDigits_length]; exact inSec_fmt (by decide) (by decide)⟩
  · exact ⟨21, by decide, by decide, by
      rw [addr_strWriteVt, strWriteVtBytes_length]; exact inSec_fmt (by decide) (by decide)⟩

/-- **The strings, for a call with `S` bytes of stack.** -/
theorem errConstsAt {S : Nat} (hS : S + 8 ≤ 0x40000000) : ErrConstsAt wσ wm S := by
  refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [errConsts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [addr_unknownFn]
      exact bytesAt_sec (by decide) (by decide) fun i _ ↦ rfl
    · rw [addr_lineTemplate]
      exact bytesAt_sec (by decide) (by decide) fun i hi ↦
        roByte_21_lo (Nat.lt_of_lt_of_le hi (by decide))
    · rw [addr_popMiss]
      exact bytesAt_pop (k := 0) (by decide) rfl (by decide)
    · rw [addr_popExh]
      exact bytesAt_pop (k := 1) (by decide) rfl (by decide)
    · rw [addr_popLen]
      exact bytesAt_pop (k := 2) (by decide) rfl (by decide)
    · rw [addr_fmtDigits]
      exact bytesAt_fmt (k := 0) (by decide) rfl (by rw [fmtDigits_length]; decide)
    · rw [addr_strWriteVt]
      exact bytesAt_fmt (k := 1) (by decide) rfl (by rw [strWriteVtBytes_length]; decide)
  · obtain ⟨j, hj1, hj2, hs⟩ := errConstRegions_sec r hr
    unfold InSec at hs
    exact constArea hS (by simp only [roAddr, roBase] at *; omega)
      (by simp only [roAddr, roBase] at *; omega)

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
