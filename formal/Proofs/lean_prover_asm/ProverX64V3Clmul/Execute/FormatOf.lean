module

public import ProverAsm.Contract.Runtime.Format
public import ProverX64V3Clmul.Execute.ExecOnce.Format
import ProverAsm.Heavy

/-!
# The executor's `format!` contracts from `FormatInnerSpec` (x86-64)

`ExecError::new`'s call of `format_inner` (`SegWalk.SiteFormatSpec`, `format!("{} (line {})", name, line)`) and
`execute_once`'s (`ExecOnce.TwiceFormatSpec`, ``format!("witness stream `{}` given twice", name)``) are
instances of the one contract `ProverAsm.Runtime.FormatInnerSpec`, at any larger stack budget.

NOT A CLOSED LINK: `FormatInnerSpec` is an open hypothesis (`ProverAsm/Contract/Runtime/Format.lean`).
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open ProverX64V3Clmul.Execute.SegWalk (SiteFormatPre SiteFormatPost SiteFormatSpec)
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

theorem formatInnerPre_of_site (h : SiteFormatPre rt S σ m) : FormatInnerPre rt S σ m := by
  unfold SiteFormatPre at h
  dsimp only at h
  obtain ⟨ps, pn, q, sl, hrt, hdf, hsp, hev, hsi, heb, w0, w8, w16, w24, hq, hsl, hlt,
    ⟨o1, o2, o3, o4, o5⟩, hr⟩ := h
  have ht : BytesAt m.dmem (reg m .rsi) (fmtTemplate linePieces) := by
    rw [hsi, fmtTemplate_line]
    exact heb (lineTemplateLabel, [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0])
      (by simp [errConsts])
  have w24' : WordAt m.dmem (reg m .rdx + 16#64 + 8#64) 8 (addrOf SegWalk.u32DisplayLabel).toNat := by
    rw [show reg m .rdx + 16#64 + 8#64 = reg m .rdx + 24#64 by rw [BitVec.add_assoc]; rfl]
    exact w24
  refine ⟨linePieces, [.str ps q sl, .u32 pn], hrt, hdf, hsp, hev, linePieces_ok, rfl, ht,
    ⟨w0, ⟨_, List.mem_cons_self, w8⟩, ⟨hq, hsl, hlt⟩, w16, ⟨_, List.mem_cons_self, w24'⟩, trivial, trivial⟩,
    ⟨o1, o2, fun p hp ↦ o3 p ⟨_, List.mem_singleton_self _, hp⟩, o4, o5⟩, ?_⟩
  rw [fmtTemplate_line]
  exact fun r hm ↦ hr r hm

theorem formatInnerPre_of_twice (h : TwiceFormatPre rt S σ m) : FormatInnerPre rt S σ m := by
  unfold TwiceFormatPre at h
  dsimp only at h
  obtain ⟨ps, q, sl, hrt, hdf, hsp, hev, -, ht, w0, w8, hq, hsl, hlt, ⟨o1, o2, o3, o4, o5⟩, hr⟩ := h
  refine ⟨twicePieces, [.string ps q sl], hrt, hdf, hsp, hev, twicePieces_ok, rfl, ?_,
    ⟨w0, ⟨_, List.mem_cons_self, w8⟩, ⟨hq, hsl, hlt⟩, trivial⟩,
    ⟨o1, o2, fun p hp ↦ o3 p ⟨_, List.mem_singleton_self _, hp⟩, o4, o5⟩, ?_⟩
  · rw [fmtTemplate_twice]
    exact ht
  · rw [fmtTemplate_twice]
    exact fun r hm ↦ hr r hm

/-! ## The postcondition -/

/-- The sites' postcondition: the live blocks by membership, the rest as it is. -/
theorem siteFormatPost_of_inner {m' : MachineData} (h : FormatInnerPost rt S σ m m') :
    SiteFormatPost rt S σ m m' := by
  obtain ⟨hdf, σ', eb, hpost, hno, hstr, hl, hh, hk⟩ := h
  have hls : LiveSwap σ σ' [] eb := fun b ↦ by
    rw [hl, List.mem_append]
    exact ⟨fun h ↦ h.elim .inr fun h ↦ .inl ⟨h, List.not_mem_nil⟩, fun h ↦ h.elim (fun h ↦ .inr h.1) .inl⟩
  refine ⟨hdf, σ', eb, hpost, fun p ⟨r, hr, hp⟩ ↦ ?_, hstr, hls, hh, hk⟩
  rw [List.mem_singleton] at hr
  subst hr
  exact hno p hp

end

/-! ## The two contracts -/

section
variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`SiteFormatSpec`** (`ExecError::new`'s call) from the one contract at a budget `S0 ≤ S`. -/
theorem siteFormatSpec_of_inner (h : FormatInnerSpec rt S0) (hle : S0 ≤ S) : SiteFormatSpec rt S :=
  fun σ ↦ SpecOrStop.weaken (h.up hle σ) (fun _ hm ↦ formatInnerPre_of_site hm)
    fun _ _ _ hq ↦ siteFormatPost_of_inner hq

/-- **`TwiceFormatSpec`** (`execute_once`'s call) from the one contract at a budget `S0 ≤ S`. -/
theorem twiceFormatSpec_of_inner (h : FormatInnerSpec rt S0) (hle : S0 ≤ S) : TwiceFormatSpec rt S :=
  fun σ ↦ SpecOrStop.weaken (h.up hle σ) (fun _ hm ↦ formatInnerPre_of_twice hm)
    fun _ _ _ hq ↦ siteFormatPost_of_inner hq

end

end

#guard_axioms siteFormatSpec_of_inner
#guard_axioms twiceFormatSpec_of_inner

end ProverX64V3Clmul.Execute
