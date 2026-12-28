module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCore
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts
public import Elf.X64.Sym.Cfg.Div
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts

/-!
# A level of the climb: from `Cl` to the cut knowing the parent

`cl_clk`: at `Cl`, the left node at its parent's edge `pi`, the parent of `n` entries; the machine is
at `Clk pi n` (the same directive, `pi` and `n` known words, its calls' return the level's) with
`PK pi n`: the level's context (`Ctx`), the left node, the parent `P`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

variable {rel : Option (BitVec 64 → Prop)}

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At the climb knowing the parent**: the context in the memory at hand, the left node `nL` at
the parent `P`'s edge `pi`, `P` of `n` entries; the split at height `h`, the root's `H`. -/
def PK (cj w h H pi n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns nL nR nT v P, Ctx rt r cj w (vecBlock 2 (g 91).toNat (g 92).toNat) 0 (· = g 95) ns nR nT v
      d.dmem g d ∧
    nL ∈ ns ∧ nL.a = g 88 ∧ nL.h = (g 90).toNat ∧ nL.p = g 89 ∧ g 89 ≠ 0 ∧
    (g 90).toNat < (g 70).toNat ∧ nR.h = (g 90).toNat ∧ P ∈ ns ∧ P.a = g 89 ∧
    P.vals.length = n ∧ nL.pi = pi ∧ P.h = nL.h + 1 ∧ P.edges[pi]? = some nL.a ∧
    (g 90).toNat = h ∧ (g 70).toNat = H

end

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz' : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Another return for the cut's calls**, its state not reading the return address. -/
theorem at2_withRet (hA : At2 k m0 fsz' Out H A P g st rel) (x : Nat) (hS : stFree none A.S = true) :
    At2 k m0 fsz' Out H { A with ret := x } P g st rel :=
  ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩, Match.ret hA.m hS, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **More known words at a cut** (first), which the machine holds. -/
theorem at2_addWords (hA : At2 k m0 fsz' Out H A P g st rel) {ws : List Write}
    (hk : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz' Out H { A with words := ws ++ A.words } P g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf,
    { hA.m with
      known := fun w hw i hi => (List.mem_append.mp hw).elim (fun h => hk w h i hi)
        fun h => hA.m.known w h i hi },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

end

theorem stFree_Cl : stFree none Cl.S = true := by decide +kernel

/-- A word's bytes, as a known word's of literal value. -/
theorem wordAt_bytes {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hv : v < 2 ^ 64) : ∀ i < n,
      d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i) := fun i hi => by
  rw [WordAt.get? h hi, ProverAsm.Bus.X64.byteOf_ofNat hv]

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **From `Cl` to the cut knowing the parent.** -/
theorem cl_clk {cj w h H : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S Cl (fun g d ↦ PC rt r cj w g d ∧ (g 90).toNat = h ∧ (g 70).toNat = H) g st) :
    ∃ pi n, pi ≤ n ∧ n ≤ 11 ∧ r.At S (Clk pi n) (PK rt r cj w h H pi n) g st := by
  obtain ⟨⟨ns, nL, nR, nT, v, hB, hl, he, hat, hT, hTa, hTv, hTh, hL, hLa, hLh, hLp, h89, h9070,
    hR, hRa, hRh, hRp, h9569, hmid⟩, hh, hH⟩ := hA.p
  obtain ⟨P, hP, hPa, hPh, hPe⟩ := hl.up nL hL (by rw [hLp]; exact h89)
  have hPat := hat P hP
  have hPh0 : 0 < P.h := by omega
  obtain ⟨hel, -⟩ := hPat.2.2.2.2.2.2 hPh0
  have hpi : nL.pi < P.edges.length := (List.getElem?_eq_some_iff.mp hPe).1
  have hn := hPat.1
  refine ⟨nL.pi, P.vals.length, by omega, hn, ?_⟩
  have h1 := at2_addWords (at2_withRet hA (if P.vals.length < 11 then label_171Offset + 29 else label_193Offset + 4)
    stFree_Cl) (ws := [⟨11, 360, 2, .lit nL.pi⟩, lenW 12 P.vals.length]) ?_
  · exact at_facts h1 ⟨ns, nL, nR, nT, v, P, ⟨hB, hl.toD, by rw [Nat.add_zero]; exact he, hat, hT, hTa,
      hTv, hTh, hR, hRa, hRp, h9569, hmid⟩, hL, hLa, hLh, hLp, h89, h9070, hRh, hP, hPa.trans hLp,
      rfl, rfl, hPh, hPe, hh, hH⟩
  · intro wd hwd i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwd
    rcases hwd with rfl | rfl
    · show st.data.dmem.get? (Env.base _ 11 + BitVec.ofNat 64 (360 + i)) =
        some (byteOf (BitVec.ofNat 64 nL.pi) i)
      rw [Env.base_eq (b := g 88) (n := 368) rfl, ← hLa, ← Repr.addr_add]
      exact wordAt_bytes ((hat nL hL).2.2.2.1 (by rw [hLp]; exact h89)) (by omega) i hi
    · show st.data.dmem.get? (Env.base _ 12 + BitVec.ofNat 64 (362 + i)) =
        some (byteOf (BitVec.ofNat 64 P.vals.length) i)
      rw [Env.base_eq (b := g 89) (n := 464) rfl, ← hLp, ← hPa, ← Repr.addr_add]
      exact wordAt_bytes hPat.2.1 (by omega) i hi

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
