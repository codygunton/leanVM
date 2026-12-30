module

public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverAsm.Contract.Prove.ReadyState
public import ProverAsm.Heavy
public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Contract.Prove.HoldWarm
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.GPowersSite
import ProverAsm.Heavy

/-!
# The constant that the build's first dispatch reads

`layout::build` dispatches the filling of `g_pow`'s powers. Its closure reads the 16-byte constant `.LCPI766_0`
(`gPowersConst`) while the pool's threads run. `gPowersConst_word` and `gPowersConst_align` give its word and its
alignment from the image. `poolMem_live` and `line_live`: the pool's memory and the scratches' lines are live blocks.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable {cold : Option Nat}
variable [Kraken.Labels] {S T : Nat} {σ σe : RtState} {pool wp cell tb : BitVec 64} {off n unit : Nat}
  {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {sc : Scratches} {rs : List (BitVec 64 × Nat)}
  {m me mE : MachineData} {d : DataMem}

/-! ## The heap blocks of the pool -/

theorem poolMem_live (hP : PoolAtStart cold σ T pool wp cell sc d) {q : BitVec 64} (h : PoolMem pool wp T d q) :
    ∃ b ∈ σ.live, InRange b.1 b.2 q := by
  obtain ⟨hT, hq⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := hP.live hT
  rcases hq with hq | hq | ⟨i, hi, ho, hq⟩
  · exact ⟨_, h1, hq⟩
  · exact ⟨_, h2, hq⟩
  · exact ⟨_, (h3 i hi ho).1, inRange_parker hq⟩

theorem line_live (hP : PoolAtStart cold σ T pool wp cell sc d) {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) : lineBlock (sc.lines i) ∈ σ.live := by
  refine (hP.tls i hi).2.1 (Nat.pos_of_ne_zero fun h0 => ?_)
  have h : (q - (sc.lines i).1).toNat < lineBytes * (sc.lines i).2 := h
  rw [h0, Nat.mul_zero] at h
  exact Nat.not_lt_zero _ h

/-! ## The constant -/

omit [Kraken.Labels] in
theorem gPowers_mem : gPowersTables.head (by decide) ∈ proveImageAll.tables := by
  refine List.mem_append_right _ ?_
  show _ ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  exact List.mem_append_right _ (List.head_mem _)

/-- **The constant's word**, in a memory with the image's bytes. -/
theorem gPowersConst_word (h : FileAt proveImageAll d) :
    ProverAsm.Runtime.WordAt d (addrOf gPowersConst) 16 gPowersConstWord := by
  have hb : ∀ i < 16, d.get? (addrOf gPowersConst + BitVec.ofNat 64 i) =
      some ((gPowersTables.head (by decide)).2.getD i 0) := fun i hi => by
    refine ((h.table _ gPowers_mem).1 i hi).trans (congrArg some ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  refine ⟨fun i hi => by rw [hb i hi]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun i => ((gPowersTables.head (by decide)).2.getD i 0).toNat * 256 ^ i) fun i hi => by
    rw [hb i (List.mem_range.mp hi)]
    rfl]
  decide +kernel

theorem gPowersConst_align (h : LinkOk proveImageAll) : (addrOf gPowersConst).toNat % 16 = 0 :=
  h.align (gPowersConst, 16) (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))

end

end

#guard_axioms gPowersConst_word
#guard_axioms gPowersConst_align

end ProverAsm.Contract.Prove.EntryImage
