module

public import ProverX64V3Clmul.Execute.ExecOnce.PostKit
public import ProverX64V3Clmul.Execute.ExecOnce.Steps1

/-!
# `execute_once` (x86-64): the facts of memory the steps past the dispatch keep

Past `Plan::new`'s dispatch (381 on) the code reads what earlier parts of the function left: the parts, the
events, the index table, and the hints' names in the program. A step that writes only the frame, and a call into
the runtime given nothing, change none of these bytes. So the steps carry them as one fact `M` of data memory:

- `Held c bl a`: `a` is a byte of a block of the function's (`bl`) or of an area of the entry;
- `HeldM c bl M`: `M` reads only such bytes;
- `held_leaf`, `held_call`: a leaf that writes the frame, a call into the runtime, keep them;
- `PAft c g0 bl M`: the facts at a cut past the dispatch, from the ghosts `g0` at 381: the direction flag clear,
  the ghosts below 53 as at 381, the runtime with the function's blocks `bl`, `M` of memory.

A step that writes a block of its own (`hint_streams`, `streams`, `pops`, `stream_of`) states `M` over the other
blocks and the block's own facts beside it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)

@[expose] public section

/-- **A byte the steps past the dispatch keep**: of one of the function's blocks `bl`, or of an area of the
entry. -/
def Held (c : Call) (bl : List Region) (a : BitVec 64) : Prop :=
  InRegions bl a ∨ ∃ (b : BitVec 64) (n : Nat), c.fr.Area b n ∧ InRange b n a

/-- `M` reads only bytes the steps keep. -/
def HeldM (c : Call) (bl : List Region) (M : DataMem → Prop) : Prop :=
  ∀ d d', (∀ a, Held c bl a → d'.get? a = d.get? a) → M d → M d'

/-- **At a cut past the dispatch**, `g0` the ghosts at 381. -/
structure PAft [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  ghosts : ∀ j < 53, g j = g0 j
  rt : ∃ σ', c.fr.RtNow σ' bl d
  mem : M d.dmem

end

public section

theorem Held.mono {c : Call} {bl bl' : List Region} {a : BitVec 64} (h : Held c bl a)
    (hb : ∀ X ∈ bl, X ∈ bl') : Held c bl' a :=
  h.imp_left fun ⟨X, hX, hin⟩ ↦ ⟨X, hb X hX, hin⟩

theorem HeldM.mono {c : Call} {bl bl' : List Region} {M : DataMem → Prop} (h : HeldM c bl M)
    (hb : ∀ X ∈ bl, X ∈ bl') : HeldM c bl' M :=
  fun d d' hag ↦ h d d' fun a ha ↦ hag a (ha.mono hb)

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}

/-- **A leaf that writes only the frame** keeps the held bytes. -/
theorem held_leaf (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtD k c D B P g st) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data)
    (hW : writesWithin S lim0 = true) {σ' : RtState} (hrt : c.fr.RtNow σ' bl st.data) {a : BitVec 64}
    (ha : Held c bl a) : st1.data.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hW a ?_
  rcases ha with ⟨X, hX, hin⟩ | ⟨b, n, hb, hin⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    rintro ⟨q, hq, b, sz, hbr, h1, h2⟩
    rw [lim0, List.mem_singleton] at hq
    subst hq
    rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq,
      show g 17 = c.fr.base from hA.fixed.base_eq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    dsimp only at h1 h2
    obtain ⟨j, hj, he'⟩ := addr_of_range (b := c.fr.base) (a := X.1 + BitVec.ofNat 64 i)
      (n := frameSize + 8) (by omega) (by omega)
    exact Fr.heapish_not_clean (hrt.heapish hX i hi) he.ok.frame_clean hj he'
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact not_frame he hrs (hA.fixed.base_eq.trans rfl) hb hi

/-- **A call into the runtime**, given nothing, from the frame's base keeps the held bytes. -/
theorem held_call (he : Entry c) {σ' σ'' : RtState} {d1 d2 : MachineData} (hrt : c.fr.RtNow σ' bl d1)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1)
    (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2) {a : BitVec 64} (ha : Held c bl a) :
    d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.2.2.2.1 _ ?_
  rcases ha with ⟨X, hX, hin⟩ | ⟨b, n, hb, hin⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    obtain ⟨hmap, -, hH⟩ := hrt.handed X hX
    rintro (h | h | h | h)
    · exact (hH i hi).2.1 h
    · exact he.ok.not_scratchRet_of_heapish (hrt.heapish hX i hi)
        (he.ok.scratch_sub hd (scratchRet_of_scratch' h))
    · exact h
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    have hcl := he.ok.clean_of_area hb
    rintro (h | h | h | h)
    · exact Fr.not_own_clean hrt.own hcl hi h
    · exact hcl.2.2 i hi (he.ok.scratch_out hd h)
    · exact h
    · have := hcl.mapped hk i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)

/-- **`PAft` after a leaf** that writes only the frame, the ghosts below 53 kept. -/
theorem PAft.leaf (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' g0 : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtD k c D B P g st) (hM : HeldM c bl M) (h : PAft c g0 bl M g st.data) {S : SState}
    (hm : Match (B.envAt k g st.data) S st1.data) (hW : writesWithin S lim0 = true)
    (hg : ∀ j < 53, g' j = g j) : PAft c g0 bl M g' st1.data := by
  obtain ⟨σ', hrt⟩ := h.rt
  exact
    { df := hm.df.trans h.df
      ghosts := fun j hj ↦ (hg j hj).trans (h.ghosts j hj)
      rt := ⟨σ', rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)⟩
      mem := hM _ _ (fun _ ha ↦ held_leaf he hrs hA hm hW hrt ha) h.mem }

end

end ProverX64V3Clmul.Execute.ExecOnce
