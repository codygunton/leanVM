module

public import ProverAsm.Model.End.ReprLaws
public import ProverAsm.Model.End.CallShape
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# A caller's `Program`, with function ranges and source lines

`shimRepr` lays out the `Program` that the C entry makes: `fn_ranges` and `src_lines` are empty. By reading, a program that the compiler made has both. `callerRepr` lays out
such a program: the two fields are any well-formed `Vec`s, and their blocks (each function's name, the two buffers) are among the program's blocks.

- `callerRepr_of_shim`: what `shimRepr` lays out, `callerRepr` lays out;
- `callerRepr_laws`: `execute_once`'s laws. The reads of the two fields are `ExecError::new`'s (`SitesAt`);
- `callerRepr_short`: the two fields have few bytes, which the layout asks (each number at most `2 ^ 32`), so an error's text is never too long;
- **`callerShape`**: the layout as one that the theorems from `cpu::prove`'s entry take (`CallShape`).

**Not said**: that a caller's memory has this layout, or that a release has it.
-/

namespace ProverAsm.Model.End.Repr

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Parameters
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (SitesAt sitesFoot Covered)
open ProverX64V3Clmul.Shim.DecodeOp (u64At OpAt)

@[expose] public section

/-- The blocks of `fn_ranges` and `src_lines`, in the order of the program's drop: each function's name, the two buffers. -/
def siteBlocks (bs : List UInt8) (d : DataMem) : List HeapBlock :=
  arrayBlocks 32 (bsWord bs 32 8) (bsWord bs 40 8) (fun e ↦ vecBlock 1 (u64At d e 0) (u64At d e 8)) ++
    vecBlock 32 (bsWord bs 24 8) (bsWord bs 32 8) ++ vecBlock 4 (bsWord bs 48 8) (bsWord bs 56 8)

/-- **`fn_ranges` and `src_lines` are well formed**: each no longer than its capacity; each function's entry (32 bytes, the name's `String` at `0`) data memory, its name
no longer than its capacity; few functions, few lines, and the names have few bytes. -/
def SitesShape (d : DataMem) (bs : List UInt8) : Prop :=
  bsWord bs 40 8 ≤ bsWord bs 24 8 ∧ bsWord bs 24 8 < 2 ^ 63 ∧ bsWord bs 64 8 ≤ bsWord bs 48 8 ∧ bsWord bs 48 8 < 2 ^ 63 ∧
    (bsWord bs 40 8 ≤ 2 ^ 32 ∧ bsWord bs 64 8 ≤ 2 ^ 32 ∧
      ((List.range (bsWord bs 40 8)).map fun j ↦ u64At d (elemAddr (bsWord bs 32 8) 32 j) 16).sum ≤ 2 ^ 32) ∧
    ∀ j < bsWord bs 40 8, Mapped d (elemAddr (bsWord bs 32 8) 32 j) 32 ∧
      u64At d (elemAddr (bsWord bs 32 8) 32 j) 16 ≤ u64At d (elemAddr (bsWord bs 32 8) 32 j) 0 ∧
      u64At d (elemAddr (bsWord bs 32 8) 32 j) 0 < 2 ^ 63

/-- **A `Program` of bytes `bs` holds `p`** in `d`, its heap the blocks `bl`: `ProgLayout`, with any function ranges and source lines. -/
def CallerLayout (d : DataMem) (bs : List UInt8) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) : Prop :=
  bl = compiledBlocks bs d ++ (siteBlocks bs d ++ stackedBlocks bs d) ∧
    (bsWord bs 16 8 = p.decoded.prog.length ∧ VecBody d 48 8 (OpAt d) (bsWord bs 0 8) (bsWord bs 8 8) p.decoded.prog) ∧
    SitesShape d bs ∧ HintsAt d (bsWord bs 72 8) (bsWord bs 80 8) (bsWord bs 96 8) p.decoded.hints ∧
    bsWord bs 120 4 = p.decoded.mainFrame ∧ StackedAt d bs p.stacked

/-- **`ProgramRepr`'s instance for a program that a caller made**: `CallerLayout`; the witness elements are `shimRepr`'s. -/
@[reducible] def callerRepr : ProgramRepr := reprOf (fun d bs p bl ↦ CallerLayout (restrict d bl) bs p bl) fun h hb ↦ by
  rw [restrict_congr hb]
  exact h

end

public section

/-! ## `shimRepr` is a case -/

/-- **What `shimRepr` lays out, `callerRepr` lays out.** -/
theorem callerRepr_of_shim {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (h : shimRepr.programAt d a p bl) :
    callerRepr.programAt d a p bl := by
  obtain ⟨⟨bs, hlen, hbs, hp⟩, hok, hbl⟩ := h
  refine ⟨⟨bs, hlen, hbs, ?_⟩, hok, hbl⟩
  obtain ⟨h1, ⟨h2, h3, h24, h40, h48, h64, h4⟩, h5, h6⟩ : ProgLayout (restrict d bl) bs p bl := hp
  refine ⟨?_, ⟨h2, h3⟩, ⟨?_, ?_, ?_, ?_, ⟨by omega, by omega, by simp [h40]⟩, ?_⟩, h4, h5, h6⟩
  · have hs : siteBlocks bs (restrict d bl) = [] := by
      unfold siteBlocks arrayBlocks
      simp [h24, h40, h48, vecBlock]
    rw [hs, List.nil_append]
    exact h1
  · omega
  · omega
  · omega
  · omega
  · intro j hj
    omega

/-! ## The laws -/

/-- A byte of the first `n` elements of a `Vec`'s buffer is in the buffer's block. -/
private theorem vec_byte {bl : List HeapBlock} {size cap ptr n j : Nat} (hb : ∀ b ∈ vecBlock size cap ptr, b ∈ bl) (hn : n ≤ cap) (hj : j < size * n) :
    InRegions bl (BitVec.ofNat 64 ptr + BitVec.ofNat 64 j) := by
  have hc : cap ≠ 0 := by
    rintro rfl
    rw [Nat.le_zero.mp hn] at hj
    exact absurd hj (Nat.not_lt_zero _)
  refine ⟨_, hb (BitVec.ofNat 64 ptr, size * cap) (by simp [vecBlock, hc]), ?_⟩
  show (BitVec.ofNat 64 ptr + BitVec.ofNat 64 j - BitVec.ofNat 64 ptr).toNat < size * cap
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _ hn))

/-- The first `n` elements of a `Vec`'s buffer are data memory and do not wrap, as its block. -/
private theorem vec_slice {d : DataMem} {bl : List HeapBlock} {size cap ptr n : Nat} (hb : ∀ b ∈ vecBlock size cap ptr, b ∈ bl) (hn : n ≤ cap)
    (hnw : ∀ b ∈ bl, NoWrap b.1 b.2) (hbm : ∀ b ∈ bl, Mapped d b.1 b.2) :
    Mapped d (BitVec.ofNat 64 ptr) (size * n) ∧ NoWrap (BitVec.ofNat 64 ptr) (size * n) := by
  by_cases hc : cap = 0
  · obtain rfl : n = 0 := by omega
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), (BitVec.isLt _).le⟩
  · have hm : (BitVec.ofNat 64 ptr, size * cap) ∈ bl := hb _ (by simp [vecBlock, hc])
    have hle : size * n ≤ size * cap := Nat.mul_le_mul_left _ hn
    exact ⟨fun i hi ↦ hbm _ hm i (Nat.lt_of_lt_of_le hi hle), Nat.le_trans (Nat.add_le_add_left hle _) (hnw _ hm)⟩

/-- The addresses of a function's fields, as `SitesAt` writes them. -/
private theorem site_addr (fp i o : Nat) : BitVec.ofNat 64 (fp + 32 * i + o) = elemAddr fp 32 i + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, elemAddr]

section
variable {d : DataMem} {a : BitVec 64} {bs : List UInt8} {bl : List HeapBlock}

/-- **The program's sites** (`SitesAt`), for well-formed `fn_ranges` and `src_lines` whose blocks are data memory and do not wrap. -/
private theorem caller_sites (W : ∀ o n, o + n ≤ 216 → WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n)) (hnwa : NoWrap a 216)
    (hs : SitesShape (restrict d bl) bs) (hb : ∀ b ∈ siteBlocks bs (restrict d bl), b ∈ bl) (hnw : ∀ b ∈ bl, NoWrap b.1 b.2)
    (hbm : ∀ b ∈ bl, Mapped d b.1 b.2) : SitesAt d a := by
  obtain ⟨h1, -, h3, -, -, h5⟩ := hs
  have hag := agrees_restrict d bl
  have hF := vec_slice (size := 32) (fun b h ↦ hb b (List.mem_append_left _ (List.mem_append_right _ h))) h1 hnw hbm
  have hL := vec_slice (size := 4) (fun b h ↦ hb b (List.mem_append_right _ h)) h3 hnw hbm
  refine ⟨bsWord bs 32 8, bsWord bs 40 8, bsWord bs 56 8, bsWord bs 64 8, W 32 8 (by omega), W 40 8 (by omega), W 56 8 (by omega), W 64 8 (by omega),
    (W 32 40 (by omega)).1, noWrap_sub hnwa (by omega) (by omega), hF.1, hF.2, hL.1, hL.2, fun i hi ↦ ?_⟩
  obtain ⟨hm, hle, hcap⟩ := h5 i hi
  have hN := vec_slice (size := 1) (d := d) (fun b h ↦ hb b (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩)))) hle hnw hbm
  rw [Nat.one_mul] at hN
  refine ⟨_, _, ?_, ?_, Nat.lt_of_le_of_lt hle hcap, hN.1, hN.2⟩
  · rw [site_addr]
    exact field_of hag hm (o := 8) (by omega) rfl
  · rw [site_addr]
    exact field_of hag hm (o := 16) (by omega) rfl

/-- **The bytes of the sites** are the program's own 216, or in its blocks. -/
private theorem caller_foot (W : ∀ o n, o + n ≤ 216 → WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n))
    (hs : SitesShape (restrict d bl) bs) (hb : ∀ b ∈ siteBlocks bs (restrict d bl), b ∈ bl) :
    ∀ q, sitesFoot d a q → InRange a 216 q ∨ InRegions bl q := by
  obtain ⟨h1, -, h3, -, -, h5⟩ := hs
  have hag := agrees_restrict d bl
  have bF : ∀ b ∈ vecBlock 32 (bsWord bs 24 8) (bsWord bs 32 8), b ∈ bl := fun b h ↦ hb b (List.mem_append_left _ (List.mem_append_right _ h))
  rintro q (⟨j, hj, rfl⟩ | ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hq⟩)
  · have := slot_reads (a := a) (P := InRegions bl) (o := 32) (n := 40) (by omega) j hj
    rw [add_ofNat_add] at this ⊢
    exact this
  · obtain rfl : fp = bsWord bs 32 8 := hfp.2.symm.trans (W 32 8 (by omega)).2
    obtain rfl : fl = bsWord bs 40 8 := hfl.2.symm.trans (W 40 8 (by omega)).2
    obtain rfl : lp = bsWord bs 56 8 := hlp.2.symm.trans (W 56 8 (by omega)).2
    obtain rfl : ll = bsWord bs 64 8 := hll.2.symm.trans (W 64 8 (by omega)).2
    refine .inr ?_
    -- a byte of a function's entry is in the buffer
    have entry : ∀ i < bsWord bs 40 8, ∀ o j, o + j < 32 →
        InRegions bl (BitVec.ofNat 64 (bsWord bs 32 8 + 32 * i + o) + BitVec.ofNat 64 j) := fun i hi o j ho ↦ by
      rw [show BitVec.ofNat 64 (bsWord bs 32 8 + 32 * i + o) + BitVec.ofNat 64 j = BitVec.ofNat 64 (bsWord bs 32 8) + BitVec.ofNat 64 (32 * i + (o + j)) by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc]]
      exact vec_byte bF h1 (by omega)
    rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨sp, sl, hsp, hsl, j, hj, rfl⟩⟩
    · exact vec_byte bF h1 hj
    · exact vec_byte (fun b h ↦ hb b (List.mem_append_right _ h)) h3 hj
    · exact entry i hi 8 j (by omega)
    · exact entry i hi 16 j (by omega)
    · obtain ⟨hm, hle, -⟩ := h5 i hi
      rw [site_addr] at hsp hsl
      obtain rfl := hsp.2.symm.trans (field_of hag hm (o := 8) (k := 8) (by omega) rfl).2
      obtain rfl := hsl.2.symm.trans (field_of hag hm (o := 16) (k := 8) (by omega) rfl).2
      exact vec_byte (size := 1) (fun b h ↦ hb b (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩)))) hle (by rw [Nat.one_mul]; exact hj)

end

/-- **A `Program` as `callerRepr` lays it out is one `execute_once` reads** (`ProgramIn`), on its 216 bytes and its blocks. -/
private theorem caller_programIn {d : DataMem} {a : BitVec 64} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (hbs : BytesAt d a bs)
    (hlen : bs.length = 216) (hnwa : NoWrap a 216) (hnw : ∀ b ∈ bl, NoWrap b.1 b.2) (hbm : ∀ b ∈ bl, Mapped d b.1 b.2)
    (h : CallerLayout (restrict d bl) bs p bl) (hok : HintsTableOk d (a + BitVec.ofNat 64 72)) :
    ProverAsm.Model.End.ProgramIn (fun q ↦ InRange a 216 q ∨ InRegions bl q) d a p := by
  have hag := agrees_restrict d bl
  have hR : ∀ q, ((restrict d bl).get? q).isSome → InRange a 216 q ∨ InRegions bl q := fun _ hq ↦ .inr (inRegions_of_restrict hq)
  obtain ⟨hbl, ⟨hplen, hvb⟩, hs, hhints, hmf, -⟩ := h
  have mc : ∀ b ∈ compiledBlocks bs (restrict d bl), b ∈ bl := fun b hb ↦ by
    rw [hbl]
    exact List.mem_append_left _ hb
  have ms : ∀ b ∈ siteBlocks bs (restrict d bl), b ∈ bl := fun b hb ↦ by
    rw [hbl]
    exact List.mem_append_right _ (List.mem_append_left _ hb)
  have W : ∀ o n, o + n ≤ 216 → WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n) := fun o n h ↦ slot_word hbs (by omega)
  have f0 : ProverAsm.Model.End.fieldOf d (a + BitVec.ofNat 64 72) 0 = bsWord bs 72 8 := by
    have := (W 72 8 (by omega)).2
    unfold ProverAsm.Model.End.fieldOf
    rwa [add_ofNat_add]
  have f1 : ProverAsm.Model.End.fieldOf d (a + BitVec.ofNat 64 72) 1 = bsWord bs 80 8 := by
    have := (W 80 8 (by omega)).2
    unfold ProverAsm.Model.End.fieldOf
    rwa [add_ofNat_add]
  unfold HintsTableOk at hok
  rw [f0, f1] at hok
  refine ⟨?_, hintMapIn_of hag hR hbs hlen hhints (fun hm ↦ (hok hm).2.1) (fun b hb ↦ hnw b (mc b (List.mem_append_right _ hb)))
    (fun b hb ↦ ⟨hbm b (mc b (List.mem_append_right _ hb)), fun q hq ↦ .inr ⟨b, mc b (List.mem_append_right _ hb), hq⟩⟩), hmf ▸ W 120 4 (by omega), slot_reads (by omega),
    caller_sites W hnwa hs ms hnw hbm, caller_foot W hs ms⟩
  have h0 : WordAt d a 8 (bsWord bs 0 8) := by
    have := W 0 8 (by omega)
    rwa [add_zero'] at this
  have hr0 : ReadsIn (fun q ↦ InRange a 216 q ∨ InRegions bl q) a 24 := by
    have := slot_reads (a := a) (P := InRegions bl) (o := 0) (n := 24) (by omega)
    rwa [add_zero'] at this
  exact vecIn_of_body hR h0 (W 8 8 (by omega)) (hplen ▸ W 16 8 (by omega)) hr0 hvb (fun b hb ↦ hnw b (mc b (List.mem_append_left _ hb)))
    fun j hj hmj _ hop ↦ opIn_of hag hmj hop

/-- **`callerRepr` meets `execute_once`'s laws.** -/
theorem callerRepr_laws : ProgramLaws callerRepr where
  program := fun ⟨⟨_, hlen, hbs, hp⟩, hok, _⟩ hnwa hnw hbm ↦ caller_programIn hbs hlen hnwa hnw hbm hp hok.1
  elem := shimRepr_laws.elem
  hints := fun {d _ p bl} ⟨⟨bs, _, _, hp⟩, _, _⟩ hne ↦ by
    obtain ⟨hbl, -, -, hhints, -, -⟩ := hp
    have hm0 : bsWord bs 80 8 ≠ 0 := fun h0 ↦ hne (hhints.1 h0).1
    obtain ⟨-, hfl, hlen, -⟩ := hhints.2 hm0
    have hle := List.length_filter_le (fun i ↦ decide (ProverX64V3Clmul.Shim.DecodeOp.byteAt (restrict d bl) (BitVec.ofNat 64 (bsWord bs 72 8)) i < 0x80))
      (List.range (bsWord bs 80 8 + 1))
    rw [List.length_range] at hle
    refine ⟨(BitVec.ofNat 64 (bsWord bs 72 8) - BitVec.ofNat 64 (32 * (bsWord bs 80 8 + 1)), 33 * (bsWord bs 80 8 + 1) + 16), ?_, ?_⟩
    · rw [hbl]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold hintsBlocks
      simp only [hm0, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · have : p.decoded.hints.length ≤ bsWord bs 80 8 + 1 := by
        rw [hlen, ← hfl]
        exact hle
      show 33 * p.decoded.hints.length + 16 ≤ 33 * (bsWord bs 80 8 + 1) + 16
      omega
  progVec := fun ⟨⟨_, hlen, hbs, hp⟩, _, _⟩ ↦ by
    obtain ⟨-, ⟨-, -, hcap, hptr, hal, -⟩, -⟩ := hp
    have h0 := (slot_word hbs (o := 0) (n := 8) (by omega)).2
    have h8 := (slot_word hbs (o := 8) (n := 8) (by omega)).2
    rw [add_zero'] at h0
    rw [h0, h8]
    exact ⟨hcap, hptr, hal⟩

/-! ## Few bytes in the two fields -/

/-- **The program's sites are few bytes**, if the functions, the lines and the names' bytes are few. `sl`: the names' lengths. -/
private theorem short_of_counts {d : DataMem} {a : BitVec 64} {fp fl lp ll : Nat} {sl : Nat → Nat} (hfp : WordAt d (a + 32#64) 8 fp) (hfl : WordAt d (a + 40#64) 8 fl)
    (hlp : WordAt d (a + 56#64) 8 lp) (hll : WordAt d (a + 64#64) 8 ll) (hsl : ∀ i < fl, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 (sl i))
    (h1 : fl ≤ 2 ^ 32) (h2 : ll ≤ 2 ^ 32) (h3 : ((List.range fl).map sl).sum ≤ 2 ^ 32) :
    ProverX64V3Clmul.Execute.WalkMem.SitesShort d a := by
  have hN : Covered (fun q ↦ ∃ i, ∃ hi : i < (List.range fl).length, ∃ sp, WordAt d (BitVec.ofNat 64 (fp + 32 * (List.range fl)[i] + 8)) 8 sp ∧
      InRange (BitVec.ofNat 64 sp) (sl (List.range fl)[i]) q) ((List.range fl).map sl).sum :=
    Covered.index (Z := fun _ i q ↦ ∃ sp, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧ InRange (BitVec.ofNat 64 sp) (sl i) q) fun i hi ↦
      (Covered.range (BitVec.ofNat 64 (wordOf d (BitVec.ofNat 64 (fp + 32 * (List.range fl)[i] + 8)) 8)) _).mono
        (fun q ⟨sp, h, hq⟩ ↦ by rwa [h.2]) (Nat.le_refl _)
  have at' : ∀ {b : BitVec 64} {n j : Nat}, j < n → InRange b n (b + BitVec.ofNat 64 j) := fun {b n j} h ↦ by
    show (b + BitVec.ofNat 64 j - b).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  refine ((Covered.range (a + 32#64) 40).or ((Covered.range (BitVec.ofNat 64 fp) (32 * fl)).or ((Covered.range (BitVec.ofNat 64 lp) (4 * ll)).or hN))).mono
    (fun q hq ↦ ?_) (by omega)
  have entry : ∀ i < fl, ∀ o j, o + j < 32 → InRange (BitVec.ofNat 64 fp) (32 * fl) (BitVec.ofNat 64 (fp + 32 * i + o) + BitVec.ofNat 64 j) := fun i hi o j ho ↦ by
    rw [show BitVec.ofNat 64 (fp + 32 * i + o) + BitVec.ofNat 64 j = BitVec.ofNat 64 fp + BitVec.ofNat 64 (32 * i + (o + j)) by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc]]
    exact at' (by omega)
  rcases hq with ⟨j, hj, rfl⟩ | ⟨fp', fl', lp', ll', e1, e2, e3, e4, hq⟩
  · exact .inl (at' hj)
  obtain rfl := e1.2.symm.trans hfp.2
  obtain rfl := e2.2.symm.trans hfl.2
  obtain rfl := e3.2.symm.trans hlp.2
  obtain rfl := e4.2.symm.trans hll.2
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨sp, s, hsp, hs, j, hj, rfl⟩⟩
  · exact .inr (.inl (at' hj))
  · exact .inr (.inr (.inl (at' hj)))
  · exact .inr (.inl (entry i hi 8 j (by omega)))
  · exact .inr (.inl (entry i hi 16 j (by omega)))
  · obtain rfl := hs.2.symm.trans (hsl i hi).2
    exact .inr (.inr (.inr ⟨i, by rw [List.length_range]; exact hi, sp, by rw [List.getElem_range]; exact ⟨hsp, at' hj⟩⟩))

/-- **The functions and the lines of a program that `callerRepr` lays out have few bytes.** -/
theorem callerRepr_short {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (h : callerRepr.programAt d a p bl) :
    ProverX64V3Clmul.Execute.WalkMem.SitesShort d a := by
  obtain ⟨⟨bs, hlen, hbs, hp⟩, -, -⟩ := h
  obtain ⟨-, -, ⟨-, -, -, -, ⟨h1, h2, h3⟩, h5⟩, -⟩ : CallerLayout (restrict d bl) bs p bl := hp
  have W : ∀ o n, o + n ≤ 216 → WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n) := fun o n h ↦ slot_word hbs (by omega)
  refine short_of_counts (W 32 8 (by omega)) (W 40 8 (by omega)) (W 56 8 (by omega)) (W 64 8 (by omega)) (fun i hi ↦ ?_) h1 h2 h3
  rw [site_addr]
  exact field_of (agrees_restrict d bl) (h5 i hi).1 (o := 16) (by omega) rfl

end

/-- **The layout of a program with function ranges and source lines.** Not an instance: a caller names it. -/
@[expose, reducible] public def callerShape : CallShape where
  progOf d bs p bl := CallerLayout (restrict d bl) bs p bl
  frame := callerRepr.progOf_frame
  laws := callerRepr_laws
  prog h := h.2.1
  iv h := h.2.2.2.2.2.2.2.2.2.2
  sites := ProverX64V3Clmul.Execute.WalkMem.shortSites
  bare := callerRepr_short

#guard_axioms callerRepr_of_shim
#guard_axioms callerRepr_laws
#guard_axioms callerRepr_short
#guard_axioms callerShape

end ProverAsm.Model.End.Repr
