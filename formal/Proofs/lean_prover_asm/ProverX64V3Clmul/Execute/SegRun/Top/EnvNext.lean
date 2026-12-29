module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
import ProverAsm.Heavy

/-!
# The callees' environment at a later cut (x86-64)

`RunEnv.next`: the environment that `segments::run`'s callees read (`RunEnv`) at a later cut of the call. Its bytes are read-only bytes, which
`Sofar` keeps, `TABLE`'s memory and the `Mem`'s plan word.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' : List Region} {tb : Option GPowHdr} {d d' : DataMem}

/-- **The callees' environment at a later cut**, `TABLE` the same and in place (`htb`), its memory and the `Mem`'s plan word kept (`hag`);
the workers' kit's data are read-only bytes (`hkit`). -/
theorem RunEnv.next (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (h' : Sofar c σ' lv' tb d')
    (htb : DlogTableAt σ' d' tb) (hkit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → RoByte c q)
    (hag : ∀ q, TableMem tb q ∨ InRange (c.ma + 728#64) 8 q → d'.get? q = d.get? q) : RunEnv c σ' tb d' := by
  have hma : ∀ q, InRange (c.ma + 728#64) 8 q → InRegions (objRegions c ++ lv') q := fun q hq ↦ by
    refine ⟨(c.ma, WalkMem.memBytes), List.mem_append_left _ (by simp [objRegions]), ?_⟩
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (show 728 + i < 768 by omega)
  have ro : ∀ {q}, RoByte c q → d'.get? q = d.get? q := fun hq ↦ (h'.image _ hq).2.2.trans (h.image _ hq).2.2.symm
  refine (henv.swapOn (fun q hq ↦ ?_) fun g hg x hx ↦ table_live htb hg hx).agree (fun q hq ↦ ?_) fun q hq ↦ ?_
  · rcases hq with hq | hq
    · rcases hq.ro with h1 | h1 | h1
      · exact (h'.ro_quiet h1).1
      · exact (table_good htb h'.apart h1).1
      · exact (h'.wOk q (.inr (hma q h1))).1
    · exact (h'.ro_quiet (hkit q hq)).1
  · rw [ro (hkit q hq)]
    exact (henv.kitSafe q hq).1
  · rcases hq.ro with h1 | h1 | h1
    · exact ro h1
    · exact hag q (.inl h1)
    · exact hag q (.inr h1)

end

#guard_axioms RunEnv.next

end ProverX64V3Clmul.Execute.SegRun.Top
