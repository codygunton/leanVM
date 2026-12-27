module

public import ProverX64V3Clmul.Ntt.GatheredRun.Calls
public import ProverAsm.Commit.X64.RunLayers.Lone.Spec
public import ProverAsm.Commit.X64.RunLayers.Quad.Spec
public import ProverAsm.Commit.X64.RunLayers.Oct.Spec
public import ProverAsm.Commit.X64.TwiddleCorrect
public import Elf.X64.Sym.WalkIn
import ProverAsm.Heavy

/-!
# `run_layers`' leaves within the caller's bytes

`lone_in : LoneIn N0`, from 400 bytes, `quad_in : QuadIn N0`, from 800 bytes, and `oct_in : OctIn N0`, from 1600 bytes:
the leaves `s2`, `s1` and `s0` meet `LeafIn`, given only that the leaf's code and `twiddle`'s are placed.
`loopCalls_placed` is `loopCalls_of` with them.
They are `lone_run`, `quad_run` and `oct_run` under the step relation `RunStepIn` of the task:

- an instruction within the claim's bytes is a step of `RunStepIn` (`Conf.lift`);
- a call of `memcpy` is one step of it (`mcR_in`);
- a call of `twiddle` runs its code (`twR_in`, from `twiddle_run`): the table is the caller's, because the leaf keeps
  the table's header (`nttAt_bufs`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.RunLayers (LoneArgs QuadArgs OctArgs LonePre QuadPre OctPre nttRegionsL OffStackL
  TablesAtL twiddleTablesL tableAlignL TwiddlePreT twiddleStackL CutBase Conf SrcB TwR McR Layout Agree)

set_option Elab.async false

public section

/-! ## The table's buffers -/

/-- A `usize` has one value. -/
theorem usize_one {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : UsizeAt d a n) (h' : UsizeAt d a n') : n = n' := by
  have e := congrArg BitVec.toNat ((ProverAsm.Bus.X64.word_of_usizeAt h).symm.trans
    (ProverAsm.Bus.X64.word_of_usizeAt h'))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at e

/-- **The table's header has its buffers**: two memories that agree on the header give the same buffers. -/
theorem nttAt_bufs {d d' : DataMem} {p ev tb ev' tb' : BitVec 64} {D D' : Nat} (h : NttAt d p ev tb D)
    (h' : NttAt d' p ev' tb' D') (hg : Agree d d' p nttBytes) : ev' = ev ∧ tb' = tb := by
  obtain ⟨⟨⟨_, -, h1, -⟩, -⟩, ⟨_, -, h2, -⟩, -⟩ := h
  obtain ⟨⟨⟨_, -, h1', -⟩, -⟩, ⟨_, -, h2', -⟩, -⟩ := h'
  have mv : ∀ {o v : Nat}, o + 8 ≤ nttBytes → UsizeAt d (off p o) v → UsizeAt d' (off p o) v := fun {o v} ho hu =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by
      have e : off p o + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (o + i) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [e]
      exact hg (o + i) (by omega)
  have e32 : off (off p 24) 8 = off p 32 := by
    show p + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 32
    rw [BitVec.add_assoc]
    rfl
  rw [e32] at h2 h2'
  exact ⟨BitVec.eq_of_toNat_eq (usize_one h1' (mv (by decide) h1)),
    BitVec.eq_of_toNat_eq (usize_one h2' (mv (by decide) h2))⟩

/-! ## `twiddle` and `memcpy` -/

/-- `twiddle`'s tables, as the leaves' contracts and the trusted contract write them. -/
theorem twiddle_tables : twiddleTables = twiddleTablesL ∧ ∀ t ∈ twiddleTables, tableAlign t.1 = tableAlignL t.1 := by
  decide +kernel

/-- `twiddle`'s precondition, as the trusted contract writes it. -/
theorem twiddlePre_of [Kraken.Labels] {dim layer block : Nat} {m : MachineData}
    (h : TwiddlePreT dim layer block m) : TwiddlePre dim layer block m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun t ht => ?_, h3, h4⟩
  obtain ⟨hb, hm, ho, ha⟩ := h2 t (twiddle_tables.1 ▸ ht)
  exact ⟨⟨hb, by rw [twiddle_tables.2 t ht]; exact ha⟩, hm, ho.1, ho.2⟩

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop}

/-- An instruction within the bytes is a step of the task. -/
theorem lift_in : ∀ s P, step1Acc Rd Wr Host.exe s P → RunStepIn Host.exe rt Rd Wr s P :=
  fun _ _ h => .inl (step1Acc_iff.mp h)

/-- A call of `memcpy` is one step of the task. -/
theorem mcR_in : McR (RunStepIn Host.exe rt Rd Wr) Rd Wr rt.budget := fun m h =>
  .step _ (fun st => RetOf (fun m m' => UpToScratch rt.budget MemcpyPost m m' ∧ m'.df = false) m st)
    (Or.inr (Or.inl ⟨rt.budget, Nat.le_refl _, rfl, h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2, fun _ hs => hs⟩))
    fun _ hs => .done _ hs

/-- **A call of `twiddle` runs within the bytes**, for the table at `self` with the buffers `ev` and `tb`. -/
theorem twR_in {kt : Nat} (ht : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kt) {S N n : Nat}
    {m0 : MachineData} {blk self ev tb : BitVec 64} (h0 : StackOk m0 S) (hN : NttAt m0.dmem self ev tb N)
    (hblk : NoWrap blk n) (hoff : OffStackL m0 S self nttBytes) (hap : Apart self nttBytes blk n)
    (hst : ∀ q, scratchRet m0 S q → Rd q ∧ Wr q)
    (hrd : ∀ r ∈ nttRegionsL self ev tb N, ∀ q, InRange r.1 r.2 q → Rd q)
    (htab : ∀ t ∈ twiddleTables, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → Rd q) :
    TwR (RunStepIn Host.exe rt Rd Wr) S m0 blk n self N := fun Lr b d ⟨hpre, hself, hb, hsc⟩ =>
  ProverAsm.Commit.X64.twiddle_run ht (dim := N) (layer := Lr) (block := b) (twiddlePre_of hpre)
    fun ev' tb' hN' => by
    rw [hself] at hN'
    obtain ⟨rfl, rfl⟩ := nttAt_bufs hN hN'
      (ProverAsm.Commit.X64.RunLayers.agree_of h0.1 hblk hb hoff hap)
    exact {
      lift := lift_in
      stack := fun q hq => hst q (hsc q hq)
      table := fun r hr q hq => hrd r (by rw [← hself]; exact hr) q hq
      pools := htab }

end

/-! ## The leaves -/

section
variable [Host] {α : Type} {pre : Nat → α → MachineData → Prop} {tab : Label} {env self blk : α → BitVec 64}
  {N be b : α → Nat} {cells : α → List (BitVec 64 × BitVec 64)} {cellRegions offs : α → List (BitVec 64 × Nat)}
  [L : Layout pre tab env self blk N be b cells cellRegions offs]

include L in
/-- **The bytes of `LeafIn` are those of the leaf's run**, and the two callees' contracts hold in them. -/
theorem leaf_conf {kt : Nat} (ht : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kt)
    (hl : tab ∈ [".LCPI635_0", ".LCPI636_0", ".LCPI637_0"]) {S start : Nat} {src : Option (BitVec 64 × Nat)}
    {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {a : α} {m : MachineData} {ev tb : BitVec 64} (h : pre S a m)
    (hN : NttAt m.dmem (self a) ev tb (N a))
    (hR : ∀ q, LeafRd S (nttRegionsL (self a) ev tb (N a) ++ cellRegions a) (blk a, 8 * be a)
      (src.map fun s => (s.1 + BitVec.ofNat 64 (8 * start), 8 * be a)) m q → Rd q)
    (hW : ∀ q, InRange (blk a) (8 * be a) q ∨ scratchRet m S q → Wr q) :
    Conf (RunStepIn Host.exe rt Rd Wr) Rd Wr S m (blk a) (8 * be a) (offs a) (SrcB src start (8 * be a)) ∧
      TwR (RunStepIn Host.exe rt Rd Wr) S m (blk a) (8 * be a) (self a) (N a) := by
  obtain ⟨-, h0, -, -, -, -, ⟨_, _, -, hreg⟩, -, -, -, -, -, hbo⟩ := Layout.parts h
  have hself := hreg (self a, nttBytes) (List.mem_cons_self ..)
  have hrs : ∀ r ∈ nttRegionsL (self a) ev tb (N a) ++ cellRegions a, ∀ q, InRange r.1 r.2 q → Rd q :=
    fun r hr q hq => hR q (.inl ⟨r, List.mem_append_left _ hr, hq⟩)
  have hts : ∀ t ∈ runLayersTables, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → Rd q :=
    fun t ht q hq => hR q (.inl ⟨((Kraken.label! t.1).toBitVec, t.2.length),
      List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), hq⟩)
  have hst : ∀ q, scratchRet m S q → Rd q ∧ Wr q := fun q hq => ⟨hR q (.inr (.inr (.inr (.inr hq)))), hW q (.inr hq)⟩
  refine ⟨{
    lift := lift_in
    stack := hst
    block := fun q hq => ⟨hR q (.inr (.inr (.inl hq))), hW q (.inl hq)⟩
    ro := fun x hx q hq => ?_
    src := fun q hq => ?_ }, twR_in ht h0 hN hbo.1 hself.1 hself.2 hst
      (fun r hr => hrs r (List.mem_append_left _ hr)) fun t ht => hts t (List.mem_append_left _ ht)⟩
  · rcases Layout.offs_mem (pre := pre) a x hx with hx | rfl | rfl | rfl
    · exact hrs x (List.mem_append_right _ hx) q hq
    · exact hR q (.inr (.inl hq))
    · exact hts (tab, ProverAsm.Commit.X64.RunLayers.layersShuffleBytes)
        (leaf_tables hl (tab, ProverAsm.Commit.X64.RunLayers.layersShuffleBytes)
          (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1 q hq
    · exact hrs (self a, nttBytes) (List.mem_append_left _ (List.mem_cons_self ..)) q hq
  · obtain ⟨s, hs, hq⟩ := hq
    have hs' : src = some s := hs
    refine hR q (.inr (.inr (.inr (.inl ⟨(s.1 + BitVec.ofNat 64 (8 * start), 8 * be a), ?_, hq⟩))))
    show Option.map _ src = some _
    rw [hs']
    rfl

end

/-- **`s2` within the caller's bytes.** -/
theorem lone_in [Host] {k kt : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code k)
    (ht : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kt) {N0 : Nat} (h0 : 400 ≤ N0) :
    LoneIn N0 :=
  fun a ev tb rt Rd Wr m h hN hR hW => by
    obtain ⟨C, htw⟩ := leaf_conf (pre := LonePre) (tab := ".LCPI637_0") ht (by decide) (start := a.start) (src := a.src)
      (rt := rt) h hN hR hW
    exact (ProverAsm.Commit.X64.RunLayers.Lone.lone_run hp (lone := loneL) rfl C htw mcR_in (by omega) h).monoR
      fun _ hf => Or.symm hf

/-- **`s1` within the caller's bytes.** -/
theorem quad_in [Host] {k kt : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k)
    (ht : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kt) {N0 : Nat} (h0 : 800 ≤ N0) :
    QuadIn N0 :=
  fun a ev tb rt Rd Wr m h hN hR hW => by
    obtain ⟨C, htw⟩ := leaf_conf (pre := QuadPre) (tab := ".LCPI636_0") ht (by decide) (start := a.start) (src := a.src)
      (rt := rt) h hN hR hW
    exact (ProverAsm.Commit.X64.RunLayers.Quad.quad_run hp (quad := quadL) rfl C htw mcR_in (by omega) h).monoR
      fun _ hf => Or.symm hf

/-- **`s0` within the caller's bytes.** -/
theorem oct_in [Host] {k kt : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k)
    (ht : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kt) {N0 : Nat} (h0 : 1600 ≤ N0) :
    OctIn N0 :=
  fun a ev tb rt Rd Wr m h hN hR hW => by
    obtain ⟨C, htw⟩ := leaf_conf (pre := OctPre) (tab := ".LCPI635_0") ht (by decide) (start := a.start) (src := a.src)
      (rt := rt) h hN hR hW
    -- the leaf reads the table's evaluations
    have hev : ProverAsm.Commit.X64.RunLayers.Oct.evP a m = ev := by
      obtain ⟨⟨⟨_, -, h8, -⟩, -⟩, -⟩ := hN
      show BitVec.ofNat 64 (wordOf m.dmem (a.self + BitVec.ofNat 64 8) 8) = ev
      rw [ProverAsm.Commit.X64.RunLayers.Oct.wordOf_usize h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine (ProverAsm.Commit.X64.RunLayers.Oct.oct_run hp (oct := octL) rfl C (fun q hq => ?_) htw mcR_in
      (by omega) h).monoR fun _ hf => Or.symm hf
    rw [hev] at hq
    exact hR q (.inl ⟨(ev, 8 * (nttEvals a.N).length),
      List.mem_append_left _ (List.mem_append_left _ (by simp [nttRegionsL])), hq⟩)

/-- **What is left of the closure's code**, from the placed code and `run_layers`' contract, which stays open. -/
theorem loopCalls_placed [Host] {k kf k0 k1 k2 kt N NR : Nat}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hf : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kf)
    (h0 : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k0)
    (h1 : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k1)
    (h2 : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code k2)
    (ht : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kt) (hR : RunLayersWide NR)
    (hN : 2112 ≤ N) (hNR : NR + 560 ≤ N) : LoopCalls k N :=
  loopCalls_of hk hf hR (oct_in h0 ht (N0 := 1600) (by omega)) (quad_in h1 ht (by omega)) (lone_in h2 ht (by omega))
    (by omega) hNR (by omega)

#guard_axioms loopCalls_placed
#guard_axioms lone_in
#guard_axioms quad_in
#guard_axioms oct_in

end

end ProverX64V3Clmul.Ntt.GatheredRun
