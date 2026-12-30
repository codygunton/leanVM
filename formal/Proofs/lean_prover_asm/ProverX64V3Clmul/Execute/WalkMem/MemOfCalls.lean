module

public import ProverX64V3Clmul.Runtime.GrowOneAborts
public import ProverAsm.Runtime.X64.Fmt.Spec
public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverX64V3Clmul.Execute.FormatOf
public import ProverX64V3Clmul.Execute.LibSpecs
public import ProverX64V3Clmul.Execute.Links.OfContracts
public import ProverX64V3Clmul.Execute.Links.Rehash
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Conflict
public import ProverX64V3Clmul.Execute.WalkMem.Callee.PagesGrow
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Main
public import ProverX64V3Clmul.Execute.WalkMem.Placed
import ProverX64V3Clmul.Execute.ErrNew.Bare
import ProverAsm.Heavy

/-!
# The functions on the `Mem`, from the C library's contracts and the placed code (x86-64)

Each contract at a budget `S` above the C library's `S0` (`LibSpecs`), given the program's code (`MemFnsPlaced`):

| Function | `S` |
|---|---|
| `Mem::grow` | `S0 + 176` |
| `Mem::link` | `S0 + 248` |
| `Links::reserve_rehash` | `S0 + 184` |
| `ExecError::new` | `S0 + 576` |
| `Mem::conflict` | `S0 + 656` |
| `Mem::spread` | `S0 + 1008` |

The runtime `rt` is any: a caller that must leave the hole alone takes them at `rt.holed H` (`WalkMem/CallHoleOf.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`Mem::grow`.** -/
theorem memGrow_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 176 ≤ S) : MemGrowSpec rt S := by
  obtain ⟨_, hg⟩ := hp.memGrow
  obtain ⟨_, hcg⟩ := hp.cellGrowOne
  obtain ⟨_, hf⟩ := hp.finishGrow
  obtain ⟨T, rfl⟩ : ∃ T, S = T + Grow.growFrame := ⟨S - Grow.growFrame, by unfold Grow.growFrame; omega⟩
  have hT : S0 + 128 ≤ T := by unfold Grow.growFrame at hS; omega
  exact Swap.memGrow_spec (GrowOne.grow_spec_alloc hg hcg hf (hc.calloc.up (by omega)) hc.malloc hc.realloc hT)

/-- **The links' `reserve_rehash`.** -/
theorem linksRehash_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 184 ≤ S) :
    Links.LinksRehashKept rt S := by
  obtain ⟨_, hr⟩ := hp.linksRehash
  obtain ⟨_, hfc⟩ := hp.fallibleCapacity
  exact Links.linksRehash_of_run (rt := rt.withBudget S0) hr hfc hc.seqOk hS

/-- **`Mem::link`.** -/
theorem memLink_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 248 ≤ S) : MemLinkSpec rt S := by
  obtain ⟨_, hl⟩ := hp.memLink
  obtain ⟨_, hg⟩ := hp.memGrow
  obtain ⟨_, hcg⟩ := hp.cellGrowOne
  obtain ⟨_, hu⟩ := hp.u32GrowOne
  obtain ⟨_, hf⟩ := hp.finishGrow
  have h := Links.memLink_of_contracts hl hg hcg hu hf hc.malloc hc.calloc hc.realloc
    (linksRehash_of_lib hp hc (S := S - 64) (by omega)) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- **`ExecError::new`.** -/
theorem execErrorNew_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 576 ≤ S) :
    ExecErrorNewAllocSpec rt S := by
  obtain ⟨_, he⟩ := hp.execErrorNew
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 144 := ⟨S - 144, by omega⟩
  have hc := hc.up (Nat.le_add_right S0 32)
  have hfmt : SegWalk.SiteFormatSpec rt S' := siteFormatSpec_of_inner
    (Fmt.formatInner_spec (S := S0 + 32 + 400) hp.format hc.malloc hc.realloc hc.memcpy (Nat.le_refl _) (by omega))
    (by omega)
  exact fun σ ↦ (ErrNew.execErrorNew_spec (rt := rt.withBudget (S0 + 32)) he hc.seqOk
    (show S0 + 32 ≤ S' by omega) hfmt σ)

/-- **`Mem::conflict`**: a capacity overflow only for a long name. -/
theorem memConflict_of_lib_short (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 656 ≤ S) :
    MemConflictSpecOf NoLongName rt S := by
  obtain ⟨_, hk⟩ := hp.conflict
  obtain ⟨_, he⟩ := hp.execErrorNew
  have h := Conflict.memConflict_specOf hk framed_noLong (ErrNew.execErrorNew_short he hp.format hc (S := S - 80) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- **`Mem::conflict`.** -/
theorem memConflict_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 656 ≤ S) :
    MemConflictBareSpec rt S :=
  (memConflict_of_lib_short hp hc hS).of_imp fun _ _ ↦ BareAt.noLongName

/-- **`Mem::spread`**, the table of `g`'s powers kept by a failed call too: a capacity overflow only for a long name. -/
theorem memSpread_of_lib_short (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 1008 ≤ S) :
    Spread.MemSpreadKeepSpecOf NoLongName rt S := by
  obtain ⟨_, hk⟩ := hp.spread
  obtain ⟨_, hu⟩ := hp.u32GrowOne
  obtain ⟨_, hf⟩ := hp.finishGrow
  have h := Spread.mem_spread_keepOf framed_noLong hk (S := S - 352) (hc.malloc.up (by omega)) (hc.free.up (by omega))
    (memGrow_of_lib hp hc (by omega)) (memConflict_of_lib_short hp hc (by omega))
    (ProverX64V3Clmul.Runtime.u32_abort hu (FinishGrow.fg_spec hf hc.malloc hc.realloc (Nat.le_refl _)) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- **`Mem::spread`**, the table of `g`'s powers kept by a failed call too. -/
theorem memSpread_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 1008 ≤ S) :
    Spread.MemSpreadKeepSpec rt S :=
  (memSpread_of_lib_short hp hc hS).of_imp fun _ _ ↦ BareAt.noLongName

end

#guard_axioms memGrow_of_lib
#guard_axioms linksRehash_of_lib
#guard_axioms memLink_of_lib
#guard_axioms execErrorNew_of_lib
#guard_axioms memConflict_of_lib_short
#guard_axioms memConflict_of_lib
#guard_axioms memSpread_of_lib_short
#guard_axioms memSpread_of_lib

end ProverX64V3Clmul.Execute.WalkMem
