module

public import ProverX64V3Clmul.Shim.Start.WalkD
public import ProverX64V3Clmul.Shim.Start.Main
public import ProverX64V3Clmul.Shim.Start.Err
public import ProverX64V3Clmul.Shim.Start.PNew
public import ProverX64V3Clmul.Shim.Start.FGLoopG
import ProverAsm.Heavy

/-!
# `start`'s entry walk, phases A to E, and `start`'s contract from its phases

`entryWalk`: `EntryWalk` (`Shim/Start/Main.lean`) from the phases' walks (`phaseA`, `phaseB`,
`phaseC`, `phaseD`, `stepE65`, `stepKR`, `r67Walk`).

`start_spec`: `start` meets `StartSpecStop` from its callees' contracts (`StartCallees`), the
entry's `KEYS` facts (`KeysEntry`), the entry's facts `Program::new`'s precondition reads
(`TailEntry`, for `tailWalk`); every phase's walk is proved (`entryWalk`, `fgWalk`, `tailWalk`,
`errWalk`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverAsm.Statement.Commit.X64 (RegionsApart)

@[expose] public section

section
variable [Host] {c : SC}

/-- **The entry's facts phase H's `Program::new` reads**: RSP `8` modulo `16` (D), the stack off
the live blocks (B0), `TABLES` apart from them (C), from the read-only tables `Program::new`'s
callees read (F) and from its initializer's vtable slot (G), and in the statics memory, which
`Program::new`'s `g_pow` writes (H). -/
def TailEntry (c : SC) : Prop :=
  (rspOf c.m0).toNat % 16 = 8 ∧
    StackOffLive c.σ₀ (rspOf c.m0 - BitVec.ofNat 64 (c.S + fsz)) (c.S + fsz + 8) ∧
    (∀ b ∈ c.σ₀.live, Apart b.1 b.2 ProgramNew.tablesRegion.1 56) ∧
    RegionsApart [ProgramNew.tablesRegion] (tableRegions Bus.clmulRodata ++
      tableRegions Keccak.keccakFTables ++
      (ProgramNew.jumpTables ++ [ProgramNew.compiledDropJt]).map fun t ↦
        ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ∧
    Apart (ProverAsm.Runtime.addrOf Build.X64.gPowInitVtableLabel + 32#64) 8 ProgramNew.tablesRegion.1 56 ∧
    ∀ i < 56, c.SM (ProgramNew.tablesRegion.1 + BitVec.ofNat 64 i)

/-- **Phases A to E**: `EntryWalk` from the phases' walks. -/
theorem entryWalk (h : SHyp c) (hp : Placed code c.k) (hl : Kraken.label! startLabel = Host.addrOf c.k)
    {tb : BitVec 64} (C : StartCallees c.rt c.S c.H c.SM tb)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.opSym 8 48 c.rt c.S) (hS : 88 ≤ c.S) (hke : KeysEntry c tb) :
    EntryWalk c := by
  intro kG kM kO kN
  rw [hl]
  exact toC56 h hp C.finishGrow C.fromUtf8 hS (phaseC h hp hvw C.decodeOpAt hS kN kO
    (phaseD h hp kO (stepE65 h hp hke C.randomState (stepKR h hp kG (r67Walk h hp C.rehash kM kG)))))

end

/-- **`start`'s contract** from its callees' contracts, for every call: the entry's `KEYS` facts,
a callee stack of at least `88` bytes, and the entry's facts phase H reads (`TailEntry`). -/
theorem start_spec [Host] {rt : Runtime} {S : Nat} {H : Hasher} {SM : BitVec 64 → Prop} {k : Nat}
    {tb : BitVec 64} (hp : Placed code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (C : StartCallees rt S H SM tb) (hS : 88 ≤ S)
    (hw : ∀ c : SC, c.k = k → c.rt = rt → c.S = S → c.H = H → c.SM = SM → SHyp c →
      KeysEntry c tb ∧ TailEntry c) :
    StartSpecStop shimRepr rt (S + fsz) SM :=
  start_spec_of hp hl fun c hk hrt hS' hH hSM h hp' hl' ↦ by
    obtain ⟨hke, hD, hB0, hC, hF, hVt, hTS⟩ := hw c hk hrt hS' hH hSM h
    rw [← hrt, ← hS', ← hH, ← hSM] at C
    rw [← hS'] at hS
    exact ⟨entryWalk h hp' hl' C C.vecOp hS hke,
      fgWalk h hp' C.decodeHint C.pushRHint C.insert C.rhintVecDrop C.optRHintVecDrop C.vecRHint
        C.vecOp C.stringOf C.vecF192 C.extend C.pushCol C.pushElem C.f192VecVecDrop C.free,
      tailWalk h hp' C hD hB0 hC hF hVt hTS, errWalk h hp' C⟩

#guard_axioms entryWalk
#guard_axioms start_spec

end

end ProverX64V3Clmul.Shim.Start
