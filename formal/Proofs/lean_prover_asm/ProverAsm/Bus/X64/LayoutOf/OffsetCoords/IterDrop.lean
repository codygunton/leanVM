module

public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Callees.Frame
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordMap
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordMap

/-!
# `drop_glue` of `offset_coords`' spent iterator

`drop_glue::<Map<vec::IntoIter<Coord>, offset_coords::{closure}>>(&mut it)` (assembly line 178177,
`ProverX64V3Clmul.Bus.LeafCoordMap`): it drops the `Coord`s from `it.ptr` to `it.end` (calling
`drop_glue::<Vec<Coord>>` on each `Sum`'s terms), then frees the buffer when the capacity is not `0`.

`offset_coords` calls it once, on the iterator its in-place `collect` left behind: the constant
`.LCPI469_0`, `buf = ptr = end = 8` (dangling) and capacity `0`. So the contract here is that case
(`IterDropPre`): no element left and no buffer. The walk from the entry (`wEntry`) has three leaves:
the return; the loop (directive 24), which needs `ptr ≠ end`; and the tail jump to `free`
(directive 41), which needs a nonzero capacity. Only the return is reached, and it changes nothing
but the stack.

The frame is the seven pushes (56 bytes); the iterator's 32 bytes at RDI are region 1, read only:
`buf` at `0`, `ptr` at `8`, `cap` at `16`, `end` at `24`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.OffsetCoords

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.Callees
open ProverX64V3Clmul.Bus.LeafCoordMap (code)

set_option Elab.async false

@[expose] public section

/-- `drop_glue::<Map<vec::IntoIter<Coord>, offset_coords::{closure#0}>>`. -/
def iterDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters3map3MapINtNtNtCsgFX3jaOk65H_5alloc3vec9into_iter8IntoIterNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5CoordENCNvNtNtB21_3cpu6layout13offset_coords0EEB21_"

/-- The drop's entry, the runtime at `σ` with `S` bytes of stack: the direction flag clear; RDI an
`IntoIter<Coord>`'s 32 bytes, its `ptr` and `end` equal (no element left) and its capacity `0` (no
buffer), apart from the stack, none of it the runtime's nor of its GOT slots. -/
def IterDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ Mapped m.dmem (reg m .rdi) 32 ∧
    (∃ p, UsizeAt m.dmem (off (reg m .rdi) 8) p ∧ UsizeAt m.dmem (off (reg m .rdi) 24) p) ∧
    UsizeAt m.dmem (off (reg m .rdi) 16) 0 ∧ Regions σ m S [(reg m .rdi, 32)]

/-- The drop's return: memory as it was but for the stack, the runtime unchanged. -/
def IterDropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  RtPost rt S σ σ (fun _ ↦ False) m m' ∧ m'.df = false

/-- **The spent iterator's drop**: it returns, having changed nothing. -/
def IterDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! iterDropLabel) (IterDropPre rt S σ) (IterDropPost rt S σ)

/-- The object: the iterator at RDI. -/
def objs : List (Reg64 × Nat) := [(.rdi, 32)]

/-- The entry: the seven pushes, the iterator read only. -/
def entry : Cut2 := entryC 56 objs 0 [1]

/-- The loop's head, the walk's cut. -/
def cuts : List Nat := [24]

end

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The return writes only the pushes, in the frame. -/
theorem exit_ok : exitOk 56 entry.toCut wEntry.S0 (.var 16) [(0, 0, 56)] = true := by decide +kernel

theorem exit_lim : (entry.dirty ++ [(0, 0, 56)]).all (okq 56 objs []) = true := by decide +kernel

theorem exit_lim' : (entry.dirty ++ [(0, 0, 56)]).all (fun q => q.1 != 0 || decide (q.2.2 ≤ 56)) = true := by
  decide +kernel

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- `IterDropPre` is the frame library's precondition on the iterator. -/
theorem fpre_of {σ : RtState} {m0 : MachineData} (h : IterDropPre rt S σ m0) : FPre rt S σ objs m0 := by
  obtain ⟨hrt, hdf, hmap, -, -, ⟨hr, -⟩⟩ := h
  obtain ⟨⟨hnw, hap⟩, hown, hgot⟩ := hr _ List.mem_cons_self
  refine ⟨hdf, hrt, fun o ho => ?_, List.pairwise_singleton _ _⟩
  simp only [objAddrs, objs, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hnw, hap, hown, hgot⟩

/-- The entry's region 1 is the iterator. -/
theorem base1 {m0 : MachineData} : ((entryC 56 objs 0 [1]).envAt k (g0 56 m0) m0).base 1 = reg m0 .rdi := by
  show (((entryC 56 objs 0 [1]).regions (g0 56 m0))[1]?.map (·.1)).getD 0 = _
  rw [entry_regions]
  rfl

/-- A word of the iterator at the entry. -/
theorem load_it {m0 : MachineData} (hmap : Mapped m0.dmem (reg m0 .rdi) 32) {o v : Nat} (ho : o + 8 ≤ 32)
    (h : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) :
    ((entryC 56 objs 0 [1]).envAt k (g0 56 m0) m0).load 1 o 8 = BitVec.ofNat 64 v := by
  rw [LayoutTables.load_word (by rw [base1]; exact hmap.shift (by omega)), base1]
  exact LayoutTables.word_of_usizeAt h

/-- **The spent iterator's drop meets `IterDropSpec`** with `S ≥ 56` bytes of stack. -/
theorem iterDrop_spec (hp : Placed code k) (hS : 56 ≤ S) : IterDropSpec rt S := by
  intro σ m0 hpre
  have hl : Kraken.label! iterDropLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hf := fpre_of hpre
  have hA := entry_at (k := k) (old := []) 0 [1] hf (oldOk_nil S objs m0) hS
  obtain ⟨-, -, hmap, ⟨p, h8, h24⟩, h16, -⟩ := id hpre
  have e8 := load_it (k := k) hmap (by decide) h8
  have e24 := load_it (k := k) hmap (by decide) h24
  have e16 := load_it (k := k) hmap (by decide) h16
  refine At2.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]) ⟨?_, ?_, ?_, trivial⟩
  all_goals intro st' ⟨hm, hc, hpc⟩
  · -- the return
    have hrt : RtAt rt σ m0 [] σ m0 := by
      obtain ⟨-, hinv, hla, -, hg, -⟩ := hpre.1
      exact ⟨hinv, hla, hg, fun _ h => .inl h⟩
    obtain ⟨h1, h2, h3, -, hpost, -⟩ :=
      exit_rt hf (oldOk_nil S objs m0) hS hA (entry_regions 56 objs 0 [1] m0) hm hpc exit_ok exit_lim
        exit_lim' hpre.2.1 hrt
    refine .done _ ⟨h1, h2, ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1.mono fun a h => ?_,
      fun a ha => ?_, hpost.2.2.2.2.2⟩, h3⟩
    · rcases h with h | h | (⟨j, hj, -⟩ | ⟨r, hr, -⟩) | h
      · exact .inl h
      · exact .inr (.inl h)
      · cases hj
      · cases hr
      · exact .inr (.inr (.inr h))
    · rcases hpost.2.2.2.2.1 a ha with h | h | (⟨j, hj, -⟩ | ⟨r, hr, -⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · cases hj
      · cases hr
  -- the tail jump to `free` and the loop: unreachable
  all_goals
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc
    simp [e8, e16, e24] at hc

end

end

#guard_axioms iterDrop_spec

end ProverAsm.Bus.X64.LayoutOf.OffsetCoords
