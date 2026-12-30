module

public import ProverX64V3Clmul.Ntt.Transform.MdDeep
public import ProverX64V3Clmul.Ntt.Transform.WpPasses
import ProverAsm.Heavy

/-!
# `transform`: from the gathered passes to the code after them

The gathered passes end at directive 820 (`Call.Past`, cut `c820p`). The code after them starts there at the cut `c820r`
(`Call.AtM`). `Call.Past.atM` is the step between the two records.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat} {d : DataMem}

omit [Host] in
/-- **The record between two passes** is the record from 820 on. -/
theorem Call.LateP.toM [Kraken.Labels] (h : c.LateP it σ ls d) : c.LateM it σ ls d :=
  ⟨h.core.mono fun _ => Or.inl, h.words, h.new⟩

/-- The facts at a cut of the passes, as the code from 820 on takes them. -/
theorem Call.WAt.mid {s t : Nat} {g : Nat → BitVec 64} {m : MachineData} (h : c.WAt it s t g m) : c.MidAt it g m where
  df := h.df
  logD := h.plan.logD
  deepStart := h.plan.deepStart
  maxG := h.plan.maxG
  num := h.plan.num
  addr := h.addr
  stk := h.stk
  tls := h.tls

omit [Host] in
theorem c820_mid : MidOk [] c820p c820r c820p.S :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **After the gathered passes**, at the start of the code from 820 on. -/
theorem Call.Past.atM (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) {st : MachineState} (h : c.Past k it st) : c.AtM k it c820r (fun _ => True) st := by
  obtain ⟨s, t, ⟨g, hA⟩, σ, ls, hL, hR⟩ := h
  exact Call.midEdge hp hit hin hs hc hcp (A := c820p) (Q := fun _ => True) rfl rfl rfl rfl
    ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p.mid, trivial⟩
    hL.toM hR hA.m hA.pc c820_mid (fun _ _ => rfl) trivial

end

end

#guard_axioms Call.Past.atM

end ProverX64V3Clmul.Ntt.Transform
