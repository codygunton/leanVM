module

public import ProverAsm.Bus.X64.Products.RowText
public import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# The ends of `prove_products_with`, from its steps

- `sub_stop`: a refused allocation inside a function that the body calls.
- `lib_stop`: a refused allocation that the body asked for itself, at the exit for it.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- The functions that the code calls by name. -/
abbrev calls : List (Nat × Option Label) := callsIn productsCode 0 productsCode.length

end

section

variable [Host] {F : List Directive} {k lo hi : Nat} {s0 c st : MachineState} {l : Label}

theorem stage_sub (hl : ((callsIn F lo hi).any fun c ↦ c.2 == some l) = true) (hn : l ∉ stopEntries ∧ '@' ∉ l.toList) (h1 : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h2 : Reaches c st) (h : AllocAbort st) :
    StageStop (stageOf F k lo hi) s0 st := by
  obtain ⟨⟨i, l'⟩, hm, he⟩ := List.any_eq_true.mp hl
  exact .sub (d := .place l AllocAbort) (c := c) (List.mem_map.mpr ⟨l, List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hm, eq_of_beq he⟩, decide_eq_true hn⟩), rfl⟩) h1 hc ⟨h2, h⟩

theorem stage_lib {i : Nat} {f : Label} {fails : BitVec 64 → Prop} (hl : ((callsIn F lo hi).any fun c ↦ c == (i, some l)) = true) (hf : allocOf.lookup l = some (f, fails))
    (h : AnsweredVia s0 f (Host.addrOf (k + (i + 1))) fails (fun _ _ ↦ True) st) (he : RefusedExit st) : StageStop (stageOf F k lo hi) s0 st := by
  obtain ⟨c, hm, hc⟩ := List.any_eq_true.mp hl
  obtain rfl := eq_of_beq hc
  refine .lib (c := ⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩) (List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨_, hm, rfl⟩, ?_⟩) he h
  show (allocOf.lookup l).map _ = _
  rw [hf]
  rfl

end

public section

variable [Host] {k : Nat} {s0 c st : MachineState} {l : Label}

/-- **A refused allocation inside the callee `l`**, which the run from `s0` entered at `c`. -/
theorem sub_stop (hl : (calls.any fun c ↦ c.2 == some l) = true) (hn : l ∉ stopEntries ∧ '@' ∉ l.toList) (h1 : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h2 : Reaches c st) (h : AllocAbort st) :
    ProductsRefused k s0 st := stage_sub hl hn h1 hc h2 h

/-- **The body's own call at the directive `i` of the allocation `f`**, by the name `l`, was refused, and the run is at the exit for it. -/
theorem lib_stop {i : Nat} {f : Label} {fails : BitVec 64 → Prop} (hl : (calls.any fun c ↦ c == (i, some l)) = true) (hf : allocOf.lookup l = some (f, fails))
    (h : AnsweredVia s0 f (Host.addrOf (k + (i + 1))) fails (fun _ _ ↦ True) st) (he : RefusedExit st) : ProductsRefused k s0 st := stage_lib hl hf h he

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.sub_stop
#guard_axioms ProverAsm.Bus.X64.Products.Kit.lib_stop
