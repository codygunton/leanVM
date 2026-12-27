module

public import ProverX64V3Clmul.Execute.SegWalk.Sites
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Shim.Spec
public import ProverAsm.Model.Execute.Machine

/-!
# `ExecError::new`'s contract, and `format!`'s form

What `execute_once` and `walk` need to make an error: `ExecErrorNewSpec` for `ExecError::new(out, program, pc, &fault)`,
the postcondition of `alloc::fmt::format::format_inner` (`SiteFormatPost`), and the program's sites that
`ExecError::new` reads (`SitesOff`, `sitesFoot_of_agree`, `SitesAt.of_foot`). An `ExecError` has 104 bytes: the site's
`String` at `0`, the fault at `24`, the pc (`u32`) at `96`. `enum Fault` has 72 bytes, its tag (`faultTag`) at `0`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute (ErrConstsAt)

@[expose] public section

/-- `ExecError::new`. -/
def execErrorNewLabel : Label :=
  "_RNvMs2_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_9ExecError3new"

/-- A register's low 32 bits, as a `u32` argument. -/
def u32Arg (m : MachineData) (r : Reg64) : Nat := ((reg m r).setWidth 32).toNat

/-- An `ExecError`'s bytes. -/
def errBytes : Nat := 104

/-- A `Fault`'s bytes. -/
def faultBytes : Nat := 72

/-- **A call writing a result to `out` of `n` bytes**: data memory that does not wrap around,
apart from the stack and the runtime's GOT slots, not the runtime's. -/
def OutOk [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (out : BitVec 64) (n : Nat) :
    Prop :=
  Mapped m.dmem out n ∧ NoWrap out n ∧ NotOwned σ [(out, n)] ∧ GotApart out n ∧
    Apart out n (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- **The `ExecError` at `out` was made from the fault bytes `f`** at `pc`: its site a `String`
of capacity below `2^63` (`ErrAt`'s), which owns the new block `eb` unless of capacity `0`; the
fault's 72 bytes `f` at `24`; the pc at `96`. -/
def NewErrAt (d : DataMem) (out : BitVec 64) (f : Nat → Option UInt8) (pc : Nat) (eb : List Region) :
    Prop :=
  ∃ cap ptr : Nat, WordAt d out 8 cap ∧ cap < 2 ^ 63 ∧ WordAt d (out + 8#64) 8 ptr ∧
    ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(BitVec.ofNat 64 ptr, cap)])) ∧
    (∀ i < faultBytes, d.get? (out + BitVec.ofNat 64 (24 + i)) = f i) ∧
    WordAt d (out + 96#64) 4 pc

/-- **`ExecError::new`'s postcondition**, the fault's bytes `f`: memory changed only in the
result, which the runtime does not take; the new site `String`'s block `eb` handed out and live;
the hole left alone (`HoleKept`). -/
def ErrNewPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : Nat → Option UInt8)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ' eb, RtPost rt S σ σ' (InRange (reg m .rdi) errBytes) m m' ∧
    NotOwned σ' [(reg m .rdi, errBytes)] ∧ NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb ∧ LiveSwap σ σ' [] eb ∧
    HandedAll S σ σ' m m' eb ∧ HoleKept m m'

/-- `alloc::fmt::format::format_inner`, the standard library's `format!`. -/
def formatInnerLabel : Label := "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"

/-- `<&T as Display>::fmt` at `T = str`, `format!`'s formatter of a `&str` argument. -/
def strDisplayLabel : Label :=
  "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier"

/-- `<u32 as Display>::fmt`. -/
def u32DisplayLabel : Label := "_RNvXs8_NtNtNtCskADBYZwJmSU_4core3fmt3num3impmNtB9_7Display3fmt"

/-- **`n` bytes at `a` a call reads**, besides its result at `out` (24 bytes): data memory that does
not wrap around; each byte none of the runtime's, off the call's stack and its return address, and
not the result's. Stated byte by byte, so that an empty range (a `&str` of length `0`) may lie
anywhere. -/
def ReadOk [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (out : BitVec 64) (r : Region) :
    Prop :=
  Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
    ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ InRange out 24 (r.1 + BitVec.ofNat 64 i)

/-- **A new `String`'s words at `out`**: its capacity below `2^63` at `0` and its pointer at `8`;
it owns the block `eb`, none for capacity `0`. Its content is not stated. -/
def NewStringAt (d : DataMem) (out : BitVec 64) (eb : List Region) : Prop :=
  ∃ cap ptr : Nat, WordAt d out 8 cap ∧ cap < 2 ^ 63 ∧ WordAt d (out + 8#64) 8 ptr ∧
    ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(BitVec.ofNat 64 ptr, cap)]))

/-- `format_inner`'s postcondition: memory changed only in the result, which the runtime does not
take, the runtime's memory, the stack and what was unmapped; the result a new `String`
(`NewStringAt`), its block, if any, handed out and live; the direction flag clear; the hole left
alone (`HoleKept`). -/
def SiteFormatPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) :
    Prop :=
  m'.df = false ∧ ∃ σ' eb, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧
    NotOwned σ' [(reg m .rdi, 24)] ∧ NewStringAt m'.dmem (reg m .rdi) eb ∧ LiveSwap σ σ' [] eb ∧
    HandedAll S σ σ' m m' eb ∧ HoleKept m m'

/-- **The program's sites' bytes are a call's to read**: none of the runtime's, none of the call's
stack or its return address. -/
def SitesOff [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  ∀ q, sitesFoot m.dmem p q → ¬ σ.own q ∧ ¬ scratchRet m S q

/-- A byte of the sites' header (the 40 bytes from `p + 32`) by its offset from `p`. -/
theorem sites_hdr_off (p : BitVec 64) {k o j : Nat} (hk : k = 32 + o) :
    p + BitVec.ofNat 64 k + BitVec.ofNat 64 j = p + 32#64 + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hk,
    Nat.add_assoc]

/-- **The program's sites' bytes in `d'`** are their bytes in `d`, where memory agrees on these. -/
theorem sitesFoot_of_agree {d d' : DataMem} {p q : BitVec 64}
    (hag : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) (h : sitesFoot d' p q) :
    sitesFoot d p q := by
  rcases h with h | ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩
  · exact .inl h
  have back : ∀ {a : BitVec 64} {v : Nat}, WordAt d' a 8 v →
      (∀ j < 8, sitesFoot d p (a + BitVec.ofNat 64 j)) → WordAt d a 8 v := fun hw hf ↦
    hw.of_agree fun j hj ↦ (hag _ (hf j hj)).symm
  have hdr : ∀ {k o : Nat}, k = 32 + o → o + 8 ≤ 40 → ∀ j < 8,
      sitesFoot d p (p + BitVec.ofNat 64 k + BitVec.ofNat 64 j) :=
    fun hk ho j hj ↦ .inl ⟨_, by omega, sites_hdr_off p hk⟩
  have hfp' := back hfp (hdr (o := 0) rfl (by omega))
  have hfl' := back hfl (hdr (o := 8) rfl (by omega))
  have hlp' := back hlp (hdr (o := 24) rfl (by omega))
  have hll' := back hll (hdr (o := 32) rfl (by omega))
  refine .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll', ?_⟩
  rcases h with h | h | ⟨i, hi, h | h | ⟨sp, sl, hsp, hsl, hj⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨i, hi, .inl h⟩)
  · exact .inr (.inr ⟨i, hi, .inr (.inl h)⟩)
  · refine .inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, back hsp fun j hj ↦ ?_, back hsl fun j hj ↦ ?_,
      hj⟩)⟩)
    · exact .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll', .inr (.inr ⟨i, hi, .inl ⟨j, hj, rfl⟩⟩)⟩
    · exact .inr ⟨fp, fl, lp, ll, hfp', hfl', hlp', hll',
        .inr (.inr ⟨i, hi, .inr (.inl ⟨j, hj, rfl⟩)⟩)⟩

/-- **`ExecError::new`'s precondition** (RDI, RSI, EDX, RCX): `out`'s 104 bytes (`OutOk`); the
fault's 72 bytes data memory apart from `out` and a `ConstArea` (none of the runtime's, off the
stack), so that they stay what the error copies; the program's sites (`SitesAt`) and their bytes
(`SitesOff`); the strings it reads (`ErrConstsAt`). -/
def ErrNewPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    OutOk σ m S (reg m .rdi) errBytes ∧ Mapped m.dmem (reg m .rcx) faultBytes ∧
    ConstArea σ m S (reg m .rcx) faultBytes ∧
    Apart (reg m .rcx) faultBytes (reg m .rdi) errBytes ∧ SitesAt m.dmem (reg m .rsi) ∧
    SitesOff σ m S (reg m .rsi) ∧ ErrConstsAt σ m S

/-- **`ExecError::new(out, program, pc, &fault)`** (RDI, RSI, EDX, RCX, `execute.rs:214`): `out`'s
104 bytes the error (`NewErrAt`) of the program's site at `pc` and the 72 bytes of `fault`
(`ErrNewPre`, `ErrNewPost`). -/
def ExecErrorNewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! execErrorNewLabel) (ErrNewPre rt S σ)
    (fun m m' ↦ ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m')

/-- A fault's tag (`enum Fault`'s order), the `u32` at the fault's `0`. -/
def faultTag : ProverAsm.Model.Execute.Fault → Nat
  | .conflict .. => 0
  | .wildPointer .. => 1
  | .notInK .. => 2
  | .notAGPower .. => 3
  | .backSolveThroughZero => 4
  | .witness .. => 5
  | .outOfMemory => 6
  | .haltOutsideMain .. => 7
  | .stepLimit => 8
  | .keccakInput => 9

/-- **The program's sites hold in every memory that agrees on their bytes.** -/
theorem SitesAt.of_foot {d d' : DataMem} {p : BitVec 64} (hs : SitesAt d p)
    (he : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) : SitesAt d' p := by
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hmh, hnh, hmf, hnf, hml, hnl, hn⟩ := hs
  have hdr : ∀ {o : Nat}, o + 8 ≤ 40 → ∀ j < 8,
      d'.get? (p + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 j) =
        d.get? (p + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 j) :=
    fun ho j hj ↦ by rw [sites_hdr_off p rfl]; exact he _ (.inl ⟨_, by omega, rfl⟩)
  have foot : ∀ {q}, ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
      (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
      ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
        (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
        ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
          WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
          ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j) → d'.get? q = d.get? q :=
    fun h ↦ he _ (.inr ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩)
  have mapped : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n →
      (∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      Mapped d' a n :=
    fun hm he j hj ↦ by rw [he j hj]; exact hm j hj
  refine ⟨fp, fl, lp, ll, hfp.of_agree (hdr (o := 0) (by omega)),
    hfl.of_agree (hdr (o := 8) (by omega)), hlp.of_agree (hdr (o := 24) (by omega)),
    hll.of_agree (hdr (o := 32) (by omega)),
    mapped hmh fun j hj ↦ he _ (.inl ⟨j, hj, rfl⟩), hnh,
    mapped hmf fun j hj ↦ foot (.inl ⟨j, hj, rfl⟩), hnf,
    mapped hml fun j hj ↦ foot (.inr (.inl ⟨j, hj, rfl⟩)), hnl, fun i hi ↦ ?_⟩
  obtain ⟨sp, sl, hsp, hsl, hlt, hm, hnw⟩ := hn i hi
  exact ⟨sp, sl, hsp.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inl ⟨j, hj, rfl⟩⟩)),
    hsl.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inl ⟨j, hj, rfl⟩)⟩)), hlt,
    mapped hm fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, hsp, hsl, j, hj, rfl⟩)⟩)),
    hnw⟩

end

end ProverX64V3Clmul.Execute.SegWalk
