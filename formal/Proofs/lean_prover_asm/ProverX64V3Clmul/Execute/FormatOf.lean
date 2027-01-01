module

public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.ExecOnce.Format
public import ProverX64V3Clmul.Execute.FormatFn
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The executor's `format!` contracts from `FormatInnerSpec` (x86-64)

`ExecError::new`'s call of `format_inner` (`SegWalk.SiteFormatSpec`, `format!("{} (line {})", name, line)`) and
`execute_once`'s (`ExecOnce.TwiceFormatSpec`, ``format!("witness stream `{}` given twice", name)``) are
instances of the one contract `ProverAsm.Runtime.FormatInnerSpec`, at any larger stack budget.

The sites do not read the text, so their arguments' texts are whatever memory holds.

`formatInner_spec` (`ProverAsm/Runtime/X64/Fmt/Spec.lean`) proves `FormatInnerSpec` from the pinned code.
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open ProverX64V3Clmul.Execute.SegWalk (SiteFormatPre SiteFormatPost SiteFormatSpec SiteReg)
open ProverX64V3Clmul.Execute.ExecOnce (TwiceFormatPre TwiceFormatSpec twiceTemplateBytes)

public section

/-! ## The templates -/

/-- `"{} (line {})"`. -/
@[expose] def linePieces : List FmtPiece :=
  [.arg, .lit [32, 40, 108, 105, 110, 101, 32], .arg, .lit [41]]

/-- ``"witness stream `{}` given twice"``. -/
@[expose] def twicePieces : List FmtPiece :=
  [.lit "witness stream `".toUTF8.toList, .arg, .lit "` given twice".toUTF8.toList]

/-- `ExecError::new`'s template, as `errConsts` has it. -/
theorem fmtTemplate_line : fmtTemplate linePieces =
    [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0] := by decide +kernel

theorem fmtTemplate_twice : fmtTemplate twicePieces = twiceTemplateBytes := by decide +kernel

theorem linePieces_ok : ∀ p ∈ linePieces, p.ok = true := by decide +kernel

theorem twicePieces_ok : ∀ p ∈ twicePieces, p.ok = true := by decide +kernel

/-! ## The preconditions -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}

theorem formatInnerPre_of_site (h : SiteFormatPre rt S σ m) :
    ∃ args ts, FormatInnerPre rt S σ linePieces args ts m ∧ (∀ r ∈ fmtRegs linePieces args m, SiteReg m r) ∧
      ((∀ ps sl : Nat, WordAt m.dmem (reg m .rdx) 8 ps → WordAt m.dmem (BitVec.ofNat 64 ps + 8#64) 8 sl → sl < 2 ^ 59) → SegWalk.FmtShort linePieces ts) := by
  unfold SiteFormatPre at h
  dsimp only at h
  obtain ⟨ps, pn, q, sl, hrt, hdf, -, hev, hsi, heb, w0, w8, w16, w24, hq, hsl, -,
    ⟨o1, o2, o3, o4, o5⟩, hr⟩ := h
  have ht : BytesAt m.dmem (reg m .rsi) (fmtTemplate linePieces) := by
    rw [hsi, fmtTemplate_line]
    exact heb (lineTemplateLabel, [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0])
      (by simp [errConsts])
  have w24' : WordAt m.dmem (reg m .rdx + 16#64 + 8#64) 8 (addrOf SegWalk.u32DisplayLabel).toNat := by
    rw [show reg m .rdx + 16#64 + 8#64 = reg m .rdx + 24#64 by rw [BitVec.add_assoc]; rfl]
    exact w24
  -- The arguments' texts: whatever memory holds.
  obtain ⟨t0, hl0, hb0⟩ := exists_bytesAt (hr (BitVec.ofNat 64 q, sl) (by simp)).1
  obtain ⟨t1, h1⟩ := FmtArg.exists_textAt_u32 (hr (BitVec.ofNat 64 pn, 4) (by simp)).1
  refine ⟨[.str ps q sl, .u32 pn], [t0, t1], ⟨hrt, (by call_rule hdf), hev, linePieces_ok, by rw [fmtTemplate_line]; decide, rfl, ht,
    ⟨w0, ⟨_, List.mem_cons_self, w8⟩, ⟨hq, hsl, hl0, hb0⟩, w16, ⟨_, List.mem_cons_self, w24'⟩, h1, trivial⟩,
    heb.fmtConsts, ⟨o1, o2, fun p hp ↦ o3 p ⟨_, List.mem_singleton_self _, hp⟩, o4, o5⟩, ?_⟩, fun r h ↦ ?_, fun hs ↦
    SegWalk.FmtShort.of_args (d := m.dmem) (a := reg m .rdx) (xs := [.str ps q sl, .u32 pn])
      ⟨w0, ⟨_, List.mem_cons_self, w8⟩, ⟨hq, hsl, hl0, hb0⟩, w16, ⟨_, List.mem_cons_self, w24'⟩, h1, trivial⟩ ?_⟩
  · rw [fmtTemplate_line]
    exact fun r hm ↦ hr r hm
  · unfold fmtRegs at h
    rw [fmtTemplate_line] at h
    exact ⟨ps, pn, q, sl, w0, w16, hq, hsl, h⟩
  · have hlt := hs ps sl w0 hsl
    have e : (fmtTemplate linePieces).length = 13 := by rw [fmtTemplate_line]; rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, FmtArg.maxLen, e]
    omega

theorem formatInnerPre_of_twice (h : TwiceFormatPre rt S σ m) :
    ∃ args ts, FormatInnerPre rt S σ twicePieces args ts m := by
  unfold TwiceFormatPre at h
  dsimp only at h
  obtain ⟨ps, q, sl, hrt, hdf, -, hev, -, ht, w0, w8, hq, hsl, -, ⟨o1, o2, o3, o4, o5⟩, hfc, hr⟩ := h
  obtain ⟨t0, hl0, hb0⟩ := exists_bytesAt (hr (BitVec.ofNat 64 q, sl) (by simp)).1
  refine ⟨[.string ps q sl], [t0], hrt, (by call_rule hdf), hev, twicePieces_ok, by rw [fmtTemplate_twice]; decide +kernel, rfl, ?_,
    ⟨w0, ⟨_, List.mem_cons_self, w8⟩, ⟨hq, hsl, hl0, hb0⟩, trivial⟩, hfc,
    ⟨o1, o2, fun p hp ↦ o3 p ⟨_, List.mem_singleton_self _, hp⟩, o4, o5⟩, ?_⟩
  · rw [fmtTemplate_twice]
    exact ht
  · rw [fmtTemplate_twice]
    exact fun r hm ↦ hr r hm

/-! ## The postcondition -/

/-- The sites' postcondition: the text dropped, the live blocks by membership. -/
theorem siteFormatPost_of_inner {text : List UInt8} {m' : MachineData}
    (h : FormatInnerPost rt S σ text m m') : SiteFormatPost rt S σ m m' := by
  obtain ⟨hdf, σ', eb, cap, ptr, hpost, hno, ⟨c0, c8, -, -, h63, -, -⟩, heb, hl, hh, hk⟩ := h
  have hls : LiveSwap σ σ' [] eb := fun b ↦ by
    rw [hl, List.mem_append]
    exact ⟨fun h ↦ h.elim .inr fun h ↦ .inl ⟨h, List.not_mem_nil⟩, fun h ↦ h.elim (fun h ↦ .inr h.1) .inl⟩
  refine ⟨hdf, σ', eb, hpost, fun p ⟨r, hr, hp⟩ ↦ ?_, ⟨cap, ptr.toNat, c0, h63, c8, ?_⟩, hls, hh, hk⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hno p hp
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact heb

end

/-! ## The two contracts -/

section
variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`SiteFormatSpec`** (`ExecError::new`'s call) from the one contract at a budget `S0 ≤ S`. -/
theorem siteFormatSpec_of_inner (h : FormatInnerSpec rt S0) (hle : S0 ≤ S) : SiteFormatSpec rt S :=
  fun σ m hm ↦ by
    obtain ⟨args, ts, hp, -⟩ := formatInnerPre_of_site hm
    exact Eventually.mono (h.up hle σ _ args ts m hp) fun _ hs ↦
      hs.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, siteFormatPost_of_inner h3⟩

/-- **`TwiceFormatSpec`** (`execute_once`'s call) from the one contract at a budget `S0 ≤ S`. -/
theorem twiceFormatSpec_of_inner (h : FormatInnerSpec rt S0) (hle : S0 ≤ S) : TwiceFormatSpec rt S :=
  fun σ m hm ↦ by
    obtain ⟨args, ts, hp⟩ := formatInnerPre_of_twice hm
    exact Eventually.mono (h.up hle σ _ args ts m hp) fun _ hs ↦
      hs.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, siteFormatPost_of_inner h3⟩

end

end

#guard_axioms siteFormatSpec_of_inner
#guard_axioms twiceFormatSpec_of_inner

end ProverX64V3Clmul.Execute
