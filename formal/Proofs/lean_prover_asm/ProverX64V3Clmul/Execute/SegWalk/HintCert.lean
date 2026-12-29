module

public import ProverX64V3Clmul.Execute.SegWalk.CacheIn
public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.CovKit
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined

/-!
# A hint handler's regions under a run (x86-64)

`cut_regs`: a cut whose regions are the list `l` is within the run's bytes, given each region of `l` (`RegsIn`): one that the run may read and write
(`Has.reg`), or one that it may read and the cut does not write (`Reads.reg`).

The regions of a hint handler `z` that runs under `ρ` (`On ρ k z`): `On.frameR`, `On.hintN`, `On.lookup`, and the two words of a g-power product,
`On.stride` and `On.first` (`CovKit`).

`CacheSound.gGrow`: `g_grow` keeps the cache sound.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The regions `l`, numbered from `j`, are the run's bytes: to read, and to write unless the cut only reads them (`ro`). -/
def RegsIn (ρ : RunCfg) (d : DataMem) (ro : List Nat) : Nat → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | j, q :: l => (∀ i < q.2, ρ.Rd d (q.1 + BitVec.ofNat 64 i) ∧ (j ∉ ro → ρ.Wr d (q.1 + BitVec.ofNat 64 i))) ∧ RegsIn ρ d ro (j + 1) l

end

public section

variable {ρ : RunCfg} {d : DataMem} {ro : List Nat}

theorem RegsIn.get {l : List (BitVec 64 × Nat)} : ∀ {j : Nat}, RegsIn ρ d ro j l → ∀ {r : Nat} {b : BitVec 64} {n : Nat}, l[r]? = some (b, n) → ∀ i < n,
    ρ.Rd d (b + BitVec.ofNat 64 i) ∧ (j + r ∉ ro → ρ.Wr d (b + BitVec.ofNat 64 i)) := by
  induction l with
  | nil => intro j _ r b n hb; simp at hb
  | cons q l ih =>
    intro j h r b n hb
    cases r with
    | zero =>
      obtain rfl : q = (b, n) := by simpa using hb
      exact h.1
    | succ r =>
      have := ih h.2 (r := r) (by simpa using hb)
      rwa [show j + 1 + r = j + (r + 1) by omega] at this

/-- **A cut over the regions `l` is within the run's bytes.** -/
theorem cut_regs [Host] {B : Cut2} {g : Nat → BitVec 64} {m : MachineData} {l : List (BitVec 64 × Nat)} (hr : (B.envAt 0 g m).regions = l)
    (h : RegsIn ρ d B.ro 0 l) : B.In (ρ.Rd d) (ρ.Wr d) g := fun r b n hb i hi ↦ by
  have hb' : (B.envAt 0 g m).regions[r]? = some (b, n) := hb
  rw [hr] at hb'
  have := h.get hb' i hi
  rwa [Nat.zero_add] at this

/-- A region that the run may read and write. -/
theorem Has.reg {b : BitVec 64} {n : Nat} {p : Prop} (h : Has ρ d b n) : ∀ i < n, ρ.Rd d (b + BitVec.ofNat 64 i) ∧ (p → ρ.Wr d (b + BitVec.ofNat 64 i)) :=
  fun i hi ↦ (h i hi).imp_right fun h _ ↦ h

/-- A region that the cut only reads. -/
theorem Reads.reg {b : BitVec 64} {n j : Nat} (h : Reads ρ (InRange b n)) (hj : j ∈ ro) :
    ∀ i < n, ρ.Rd d (b + BitVec.ofNat 64 i) ∧ (j ∉ ro → ρ.Wr d (b + BitVec.ofNat 64 i)) :=
  fun _ hi ↦ ⟨h d _ (inRange_at _ hi), fun h ↦ absurd hj h⟩

/-- `g_grow` keeps the cache sound: it may only give the segment up. -/
theorem CacheSound.gGrow {s : SegMem GPow} (h : CacheSound s) (x : Nat) : CacheSound (s.gGrow x) := by
  unfold SegMem.gGrow
  split
  · exact h
  · exact h

variable [Host] {k : Nat} {z : HCtx}

/-- A cut over the frame, the segment and `n` bytes at `b` (ghost `x`), which the code only reads. -/
theorem On.roC {X : PutKit.PCtx} {g : Nat → BitVec 64} {B : Cut2} {x n : Nat} {b : BitVec 64} (hg : PutKit.Gh X g) (hx : g x = b) (h : On ρ k X.d)
    (hrs : B.rs = PutKit.rs ++ [(x, n)]) (hro : 2 ∈ B.ro) (hb : Reads ρ (InRange b n)) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  PutKit.cut_in h.ok h.hin hrs hg fun j q hq i hi ↦ by
    match j with
    | 0 =>
      obtain rfl : (x, n) = q := by simpa using hq
      dsimp only at hi ⊢
      rw [hx]
      exact hb.reg hro i hi
    | j + 1 => simp at hq

/-- The handler's frame, with a callee's return slot. -/
theorem On.frameR (h : On ρ k z) (d : DataMem) : Has ρ d (z.R - 8#64) (FrameAddress.frameBytes + 8) :=
  fun _ hi ↦ h.ok.stk d _ (h.hin.frame _ (inRange_at _ hi))

/-- The segment's own words. -/
theorem On.segR (h : On ρ k z) (d : DataMem) : Has ρ d z.sa segBytes := h.hin.seg.has d

/-- The hint's first `n` bytes. -/
theorem On.hintN (h : On ρ k z) {n : Nat} (hn : n ≤ hintBytes) : Reads ρ (InRange z.q n) := fun d q hq ↦ h.hint d q (Nat.lt_of_lt_of_le hq hn)

/-- A lookup of the code. -/
theorem On.lookup (h : On ρ k z) {l : Label} (hl : l ∈ lookupLabels) : Reads ρ (InRange (addrOf l) 16) := fun d q hq ↦ h.hin.consts d q (.inl ⟨l, hl, hq⟩)

/-- The stride's word of the g-power table that covers `x`. -/
theorem On.stride (h : On ρ k z) (H : HFrame z) {x : Nat} (hj : x / 64 < z.s.mem.g.strides.size) : Reads ρ (InRange (CovKit.strideAt z x) 8) := fun d q hq ↦ by
  have hm : (z.gh.strides, 8 * z.gh.cap.toNat) ∈ z.gh.blocks z.s.mem.g := List.mem_cons_self
  have hcap : z.s.mem.g.strides.size ≤ z.gh.cap.toNat := H.on.held.gpow.1.2.2.2
  exact h.hin.gblocks d _ ⟨_, hm, inRange_of_off (H.on.held.disj.1 _ (by simp [segRegions, hm])) (by omega) hq⟩

/-- The first power's word of the g-power table. -/
theorem On.first (h : On ρ k z) (H : HFrame z) (x : Nat) : Reads ρ (InRange (CovKit.firstAt z x) 8) := fun d q hq ↦ by
  have := Nat.mod_lt x (show 0 < 64 by decide)
  exact h.hin.ga d _ (inRange_of_off (H.on.held.disj.1 (z.ga, gpowBytes) (by simp [segRegions])) (by simp only [gpowBytes]; omega) hq)

/-- **A cut's certificate** (`run_cut`), also for a cut without aligned words. -/
macro "obs_cut " h:term:max p:term:max : term => `(by first
  | exact run_cut $h $p
  | exact PutKit.cut_pg (os := []) ($h).ok ($h).hin ⟨rfl, rfl, rfl⟩ (by decide) $p
  | exact PutKit.cut_cell (os := []) ($h).ok ($h).hin ⟨rfl, rfl, rfl⟩ $p
  | exact PutKit.cut_cell (os := []) ($h).ok ($h).hin ⟨rfl, rfl, rfl⟩ ($p).1
  | exact PutKit.cut_ev (os := []) ($h).ok ($h).hin ⟨rfl, rfl, rfl⟩ $p)

end

end ProverX64V3Clmul.Execute.SegWalk
