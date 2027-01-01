module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota.Path

/-!
# `quota_v2` in `perf_cores`: the state

In each parent directory of the cgroup's, the code appends `cpu.max` to the path (`Quota2/Name.lean`), reads the file
(`Quota2/File.lean`), parses it (`Quota2/Parse.lean`) and drops the last two names (`Quota2/Loop.lean`).

- `JL`: the words that stay; `JL.al`, `JL.dl` are the first multiple of `8` from `320(%rsp)` on, and its distance.
- `Cpu`: the path ends in `/cpu.max`, the `/` at `e`.
- `FB`: the state while it does.
- `FileEnd`: the file is read into the text, at `1872`, or it could not be read, at `1866`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack (PathOrd bt)

@[expose] public section

/-- **What stays**: the cgroup file's buffer, the cgroup's path, the aligned address and its distance. -/
structure JL where
  (cb pb cg ag al dl : BitVec 64)

/-- The blocks besides the path and the text. -/
abbrev JL.B (l : JL) : List Blk := endB l.cb l.pb l.cg l.ag

/-- The words besides theirs. -/
abbrev JL.ws (l : JL) : List (Nat × BitVec 64) := (56, l.al) :: (64, l.dl) :: endW l.cb l.pb l.cg l.ag

/-- The words while a file is opened: `OpenOptions` at `280`, and its address at `320`. -/
abbrev JL.fs (l : JL) (m0 : MachineData) : List (Nat × BitVec 64) :=
  (280, 1881195675648#64) :: (288, 1#64) :: (320, HashSet.fr fsz m0 + BitVec.ofNat 64 280) :: l.ws

/-- The aligned address and its distance. -/
def JL.Ok (l : JL) (m0 : MachineData) : Prop :=
  l.dl.toNat ≤ 7 ∧ l.al = HashSet.fr fsz m0 + BitVec.ofNat 64 328 + l.dl

/-- **The path ends in `/cpu.max`**: a `/` at `e`, then seven bytes that are none. -/
def Cpu (d : DataMem) (P : BitVec 64) (e : Nat) : Prop :=
  1 ≤ e ∧ bt d (P + BitVec.ofNat 64 e) = 47 ∧ ∀ i, e < i → i < e + 8 → bt d (P + BitVec.ofNat 64 i) ≠ 47

/-- **The state while the path ends in `/cpu.max`.** -/
structure FB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (l : JL) (ws : List (Nat × BitVec 64)) (d : Nat) (C P E D Q N : BitVec 64) (e : Nat) (m : MachineData) : Prop where
  pv : PV rt S σ0 tb R m0 l.B ws d C P E D Q N m
  cpu : Cpu m.dmem P e
  len : E.toNat = e + 8

/-- **After the file**: its text is there, or the next parent is due. -/
def FileEnd [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (l : JL)
    (C P E : BitVec 64) (e : Nat) (st : MachineState) : Prop :=
  ((st.pc = Host.addrOf (k + 1866) ∨ st.pc = Host.addrOf (k + 1872)) ∧
    ∃ D Q N, FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) ∨ TopoOut rt st

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S d : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 m m' :
  MachineData} {l : JL} {C P E D Q N : BitVec 64} {e : Nat} {ws ws' : List (Nat × BitVec 64)}

omit [Kraken.Labels] in
theorem JL.wk (l : JL) : ∀ q ∈ l.ws, q.1 ∈ PerfCores.wk := fun q hq ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [Kraken.Labels] in
theorem JL.fsk (l : JL) (m0 : MachineData) : ∀ q ∈ l.fs m0, q.1 ∈ PerfCores.wk := fun q hq ↦ by
  rcases List.mem_cons.mp hq with rfl | hq
  · simp
  rcases List.mem_cons.mp hq with rfl | hq
  · simp
  rcases List.mem_cons.mp hq with rfl | hq
  · simp
  · exact l.wk q hq

/-- The state with fewer words. -/
theorem PV.less {B : List Blk} (h : PV rt S σ0 tb R m0 B ws d C P E D Q N m) (hs : ∀ q ∈ ws', q ∈ ws) :
    PV rt S σ0 tb R m0 B ws' d C P E D Q N m :=
  let ⟨σ, hC⟩ := h.cr
  ⟨⟨σ, hC.withFr (hC.fr.sub (pW_sub hs))⟩, h.le, h.le2, fun q hq ↦ h.wk q (hs q hq)⟩

/-- **The state after a stretch** that keeps the path's block. -/
theorem FB.move {d' : Nat} {D' Q' N' : BitVec 64} (h : FB rt S σ0 tb R m0 l ws d C P E D Q N e m)
    (hv : PV rt S σ0 tb R m0 l.B ws' d' C P E D' Q' N' m') (hk : SameB (bufBlk P C.toNat) m m') :
    FB rt S σ0 tb R m0 l ws' d' C P E D' Q' N' e m' := by
  obtain ⟨σ, hC⟩ := h.pv.cr
  have hle := h.pv.le
  have hl := h.len
  have e1 : ∀ i < e + 8, bt m'.dmem (P + BitVec.ofNat 64 i) = bt m.dmem (P + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold bt
    rw [hk _ (hC.in_buf mem_path (by omega))]
  exact ⟨hv, ⟨h.cpu.1, (e1 e (by omega)).trans h.cpu.2.1, fun i h1 h2 ↦ by rw [e1 i h2]; exact h.cpu.2.2 i h1 h2⟩,
      h.len⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
