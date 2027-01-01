module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.PKit
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# C12.18: `rawVecNullFailureSource` on a record

`finish_grow`, at each copy `ρ fgSym` of `FinishGrowCore.code`, meets `FgSpecAl`-style `Spec (FgPreAl rt S size σ)` when `MallocSpec rt Sr`, `ReallocSpec rt Sr` and
`Sr + 80 ≤ S`. The row checks the entry of the copy `FinishGrowIsa.code` (`ρ = relabelOf core copy`), the first arrival.

**Variables**: `ρ`, as said; `k`: the copy's placement on the host; `rt` free; `Sr = libStack`, `S = Sr + 80` (so `Sr + 80 ≤ S` holds); `size = R9`; `σ = Stop.σ`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.FinishGrow ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The renaming from the core to the copy of the image. -/
def fgRho : Label → Label :=
  NativeRustcX64.Sym.relabelOf ProverX64V3Clmul.Runtime.FinishGrowCore.code ProverX64V3Clmul.Runtime.FinishGrowIsa.code

/-- The code that the theorem places: the core renamed by `ρ`. -/
def fgCode : List Directive := ProverX64V3Clmul.Runtime.FinishGrowCore.code.map (NativeRustcX64.Sym.relabel fgRho)

/-- The stack of `finish_grow` in the row: `Sr + 80`. -/
def fgStack : Nat := libStack + 80

/-- The old block, as `old size m` has it. -/
def fgOld (s : Stop) (size : Nat) : List (BitVec 64 × Nat) :=
  if s.reg .rsi = 0 then [] else [(s.reg .rdx, size * (s.reg .rsi).toNat)]

/-- `BlocksLive` of the blocks at the stop: each is traced live, mapped, and does not wrap. -/
def blocksLiveB (s : Stop) (bs : List (BitVec 64 × Nat)) : Bool :=
  bs.all fun b ↦ decide (b ∈ (s.liveBV).getD []) && mappedAtB s b.1 b.2 && noWrapB b.1 b.2

/-- Each block is apart from the `S` bytes below RSP (and the return address) and from the 24 bytes at `out`. -/
def blocksApartB (s : Stop) (S : Nat) (out : BitVec 64) (bs : List (BitVec 64 × Nat)) : Bool :=
  bs.all fun r ↦ apartB r.1 r.2 (s.reg .rsp - BitVec.ofNat 64 S) (S + 8) && apartB r.1 r.2 out 24

end

public section

theorem fgOld_eq (s : Stop) (size : Nat) : old size s.data = fgOld s size := rfl

theorem blocksLive_of {R : Rec} {s : Stop} {bs : List (BitVec 64 × Nat)} (h : blocksLiveB s bs = true) :
    BlocksLive (s.σ R) s.data.dmem bs := by
  simp only [blocksLiveB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro b hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := h b hb
  exact ⟨h1, mappedAt_of h2, noWrap_of h3⟩

theorem blocksApart_of {s : Stop} {S : Nat} {out : BitVec 64} {bs : List (BitVec 64 × Nat)}
    (h : blocksApartB s S out bs = true) :
    ∀ r ∈ bs, Apart r.1 r.2 (rspOf s.data - BitVec.ofNat 64 S) (S + 8) ∧ Apart r.1 r.2 out 24 := by
  simp only [blocksApartB, Bool.and_eq_true, List.all_eq_true] at h
  intro r hr
  exact ⟨by rw [Stop.rsp_data]; exact apart_of (h r hr).1, apart_of (h r hr).2⟩

/-- **`FgPreAl` from its checks.** -/
theorem fgPreAl_of [Kraken.Labels] {R : Rec} {s : Stop} {rt : Runtime}
    (hdf : dfB s = true) (hal : decide ((s.reg .rsp).toNat % 16 = 8) = true) (hrt : rtPreB R s fgStack = true) (hinv : rt.Inv (s.σ R) s.data.dmem)
    (hlt : decide (0 < (s.reg .r8).toNat) = true) (hle : decide ((s.reg .r8).toNat ≤ 8) = true)
    (hle2 : decide ((s.reg .r8).toNat ≤ (s.reg .r9).toNat * (s.reg .rcx).toNat) = true)
    (hbl : blocksLiveB s (fgOld s (s.reg .r9).toNat) = true)
    (hm : mappedAtB s (s.reg .rdi) 24 = true) (hnw : noWrapB (s.reg .rdi) 24 = true)
    (hap : apartB (s.reg .rdi) 24 (s.reg .rsp - BitVec.ofNat 64 fgStack) (fgStack + 8) = true)
    (hno : notOwnedB R s (s.reg .rdi) 24 = true)
    (hba : blocksApartB s fgStack (s.reg .rdi) (fgOld s (s.reg .r9).toNat) = true)
    (hg : gotApartB (s.reg .rdi) 24 = true) :
    FgPreAl rt fgStack (s.reg .r9).toNat (s.σ R) s.data := by
  exact ⟨(.of (by rw [Stop.rsp_data]; exact of_decide_eq_true hal) (df_of hdf)), rtPre_of hrt hinv, ⟨of_decide_eq_true hlt, of_decide_eq_true hle⟩, rfl, of_decide_eq_true hle2,
    blocksLive_of hbl, mappedAt_of hm, noWrap_of hnw, by rw [Stop.rsp_data]; exact apart_of hap, notOwned_of hno,
    blocksApart_of hba, gotApart_of hg⟩

/-- The symbol of the copy. -/
def fgSymCopy : String := symOf ProverX64V3Clmul.Runtime.FinishGrowIsa.code

/-- **C12.18, `rawVecNullFailureSource`.** -/
def rowC1218Vec : Row where
  id := "C12.18:rawVecNullFailureSource"
  thm := "Deployment.C12.Target.rawVecNullFailureSource"
  work := ["C12.18"]
  stops := [{ id := fgSymCopy, sym := some fgSymCopy }]
  premises :=
    let e := fgSymCopy
    let size := fun (s : Stop) ↦ regNat s "r9"
    [placedPremise "Placed" fgCode,
     { codeAt fgSymCopy e with name := "+ the code in memory" },
     { name := "+ the copy is the core renamed by ρ", check := fun _ ↦
         (verdictOf (decide (fgCode = ProverX64V3Clmul.Runtime.FinishGrowIsa.code)) "the renamed core differs from the copy", "ρ = relabelOf core copy") },
     .notChecked "MallocSpec" "a contract over all states",
     .notChecked "ReallocSpec" "a contract over all states",
     atStop e "le" (fun _ ↦ decide (libStack + 80 ≤ fgStack)) (fun _ ↦ "") s!"Sr = {libStack}, S = {fgStack}",
     atStop e "pre.FgPreAl.CallRule" callRuleB fun s ↦ showRegs s ["rsp"],
     { name := "pre.FgPreAl.RtPre", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (rtPreB c.rcd s fgStack) s!"rsp = {(s.reg .rsp).toNat}, live: {s.live.isSome}",
           s!"S = {fgStack}; {s.σText c.rcd}") },
     atStop e "pre.FgPreAl.lt" (fun s ↦ decide (0 < regNat s "r8")) fun s ↦ showRegs s ["r8"],
     atStop e "pre.FgPreAl.le" (fun s ↦ decide (regNat s "r8" ≤ 8)) fun s ↦ showRegs s ["r8"],
     atStop e "pre.FgPreAl.toNat" (fun _ ↦ true) (fun _ ↦ "") "size = r9",
     atStop e "pre.FgPreAl.le#2" (fun s ↦ decide (regNat s "r8" ≤ size s * regNat s "rcx")) fun s ↦ showRegs s ["r8", "r9", "rcx"],
     atStop e "pre.FgPreAl.BlocksLive" (fun s ↦ blocksLiveB s (fgOld s (size s))) fun s ↦ showRegs s ["rsi", "rdx", "r9"],
     atStop e "pre.FgPreAl.Mapped" (fun s ↦ mappedAtB s (reg64 s "rdi") 24) fun s ↦ showRegs s ["rdi"],
     atStop e "pre.FgPreAl.NoWrap" (fun s ↦ noWrapB (reg64 s "rdi") 24) fun s ↦ showRegs s ["rdi"],
     atStop e "pre.FgPreAl.Apart"
       (fun s ↦ apartB (reg64 s "rdi") 24 (s.reg .rsp - BitVec.ofNat 64 fgStack) (fgStack + 8)) fun s ↦ showRegs s ["rdi", "rsp"],
     { name := "pre.FgPreAl.forall", stops := [e]
       check := fun c ↦ c.at e fun s ↦ (verdictOf (notOwnedB c.rcd s (reg64 s "rdi") 24) (showRegs s ["rdi"]), "") },
     atStop e "pre.FgPreAl.forall#2" (fun s ↦ blocksApartB s fgStack (reg64 s "rdi") (fgOld s (size s)))
       fun s ↦ showRegs s ["rsi", "rdx", "rdi", "rsp"],
     { name := "pre.FgPreAl.GotApart", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (gotApartB (reg64 s "rdi") 24) (showRegs s ["rdi"]), "") }]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
