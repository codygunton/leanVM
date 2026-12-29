module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Bridge
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.HeapSpec
public import ProverX64V3Clmul.Execute.HeapBaseSpec

/-!
# `heap_base::<Mem>` as a call on the `Mem` (x86-64)

`memHeapBase_spec`: `heap_base::<Mem>`'s full contract (`HeapBase.HeapFullSpec`, `S` below its
frame and `GPow::log_miss`'s) gives `MemHeapBaseSpec` at its budget (`HeapBase.budget S`).

- `heapPre`: from the call on the `Mem` (`MemCallPre`), the result's slot (`OutArgs`) and
  `Cell::UNWRITTEN`'s copy (`UnwrittenOk`), `HeapFullPre` with the `Mem`'s headers;
- `heapPost`: `HeapFullPost` as `MemHeapBaseSpec`'s postcondition, through the bridge
  (`MemCallPost.of_gpow`), the result's 48 bytes the call's other writes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.HeapBase
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)
open ProverX64V3Clmul.Execute.SegRun (pageCells cellAddr cellBytes)
open ProverAsm.Model.Execute (Mem heapBase inK Fault)
open ProverAsm.Model.Hints (GPow)

public section

/-- A range inside a larger one is apart from what the larger one is apart from. -/
theorem apart_shrink {a b : BitVec 64} {n n' k : Nat} (h : Apart a n b k) (hn : n' ≤ n) :
    Apart a n' b k := by
  unfold Apart at h ⊢; omega

/-- The cell, as `heap_base` reads it (`cellOf`) and as the walk passes it (`u32Arg`). -/
theorem cellOf_eq (m : MachineData) : cellOf m = u32Arg m .rdx := by
  unfold cellOf u32Arg
  rw [BitVec.toNat_setWidth]

/-- **`heap_base`'s table is sound.** -/
theorem heapG_inv {x : Mem GPow} (h : x.g.Inv) (c : Nat) : (heapG x c).Inv := by
  rcases hk : inK (x.word c) with f | y
  · rw [heapG, hk, gAfter]
    exact h
  · rw [heapG, hk, gAfter, GPow.log]
    exact (h.logBelow y (by decide)).2.1

/-- `heap_base`'s match on `in_k`, its logarithm `L` abstracted, is `gAfter`. -/
theorem match_gAfter (L : LeanVM.Parameters.K → Option Nat × GPow) (g : GPow)
    (e : Except Fault LeanVM.Parameters.K) :
    (match e with | .ok y => (L y).2 | .error _ => g) = gAfter L g e := by
  cases e <;> rfl

/-- `heapMem` is the `Mem` with `heap_base`'s table. -/
theorem heapMem_eq (x : Mem GPow) (c : Nat) : heapMem x c = { x with g := heapG x c } := by
  -- Step by step: a single `rfl` sends the kernel into a deep recursion.
  have h1 : heapMem x c = { x with g := (heapMem x c).g } := rfl
  have h2 : (heapMem x c).g =
      (match inK (x.word c) with | .ok y => (x.g.log y).2 | .error _ => x.g) := rfl
  have h3 : heapG x c = gAfter x.g.log x.g (inK (x.word c)) := rfl
  rw [h1, h2, h3, match_gAfter]

/-- `Cell::UNWRITTEN`'s 24 bytes are mapped. -/
theorem zero_mapped {d : DataMem} {a : BitVec 64} (h : ∀ i < 3, WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 0) :
    Mapped d a 24 := fun i hi ↦ by
  have := (h (i / 8) (by omega)).1 (i % 8) (Nat.mod_lt _ (by decide))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {hm : MemHdrs} {x : Mem GPow}
  {tb : Option GPowHdr} {m : MachineData}

/-- **`heap_base`'s precondition from a call on the `Mem`** at RSI. -/
theorem heapPre (P : MemCallPre rt (budget S) σ (reg m .rsi) hm x tb m)
    (hO : OutArgs σ (budget S) (reg m .rsi) hm x tb (reg m .rdi) 48 m) (hU : UnwrittenOk (budget S) m) :
    HeapFullPre rt S σ hm.pt hm.pg x hm.gh tb m := by
  have H := P.held
  set ma := reg m .rsi with hma
  have hnwM : NoWrap ma memBytes := (show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)
  obtain ⟨hh, hc, ho⟩ := P.gpowHeap
  -- A sub-range of a region of the `Mem`: away from the stack and the result.
  have away : ∀ r ∈ memRegions ma hm x, ∀ o k, o + k ≤ r.2 → 0 < k →
      Away m S (r.1 + BitVec.ofNat 64 o) k := fun r hr o k hk hk0 ↦
    ⟨E3.sub_noWrap (H.disj.1 r hr) hk hk0, E3.sub_apart (H.disj.1 r hr) hk hk0 (P.stack r hr),
      E3.sub_apart (H.disj.1 r hr) hk hk0 (hO.2.1 r hr).symm⟩
  have hMem := away _ List.mem_cons_self 0 744 (by show 0 + 744 ≤ memBytes; decide) (by decide)
  rw [BitVec.add_zero] at hMem
  have hout : ∀ b ∈ hm.gh.blocks x.g, Apart (reg m .rdi) 48 b.1 b.2 := fun b hb ↦
    hO.2.1 b (List.mem_cons_of_mem _ (mem_blocks_gh hb))
  refine {
    rt := P.rt
    df := P.df
    align := P.align
    out := hO.1.1
    outNW := hO.1.2.1
    outStack := hO.1.2.2.2.2
    outOwn := hO.1.2.2.1
    outGot := hO.1.2.2.2.1
    mem := fun i hi ↦ H.mapped i (by unfold memBytes; omega)
    memAway := hMem
    memOwn := fun p ⟨r, hr, hp⟩ ↦ by
      rw [List.mem_singleton.1 hr] at hp
      exact H.notOwned p ⟨_, List.mem_cons_self, lt_of_lt_of_le hp (by decide : 744 ≤ memBytes)⟩
    memFar := fun b hb ↦ apart_shrink ((List.pairwise_cons.1 H.disj.2).1 b (mem_blocks_gh hb))
      (show 744 ≤ memBytes by decide)
    const := zero_mapped hU.2.2.2
    constAway := ⟨hU.1, hU.2.1, hU.2.2.1⟩
    consts := P.consts
    gpow := H.full.gpow
    inv := H.full.inv
    heap := hh
    constsOff := hc
    table := H.table
    tableStack := P.tableOff.1
    vtable := P.vtable.1
    vtableStack := P.vtable.2
    constsTable := P.constsOff
    offTable := ho
    tableBlocks := P.tableOff.2
    outFar := ⟨hO.2.2.1, (H.gpow_apart (hO.2.1 _ List.mem_cons_self).symm).symm, hout⟩
    pages := H.full.mem.pages
    used := H.full.mem.used
    usedLe := H.full.mem.usedLe
    zero := hU.2.2.2
    covered := fun hcu ↦ ?_ }
  -- A covered cell: its page's entry in the page table's block, its 24 bytes in its page.
  have hP := H.full.mem.pages
  have hcp : cellOf m < pageCells * x.pages := lt_of_lt_of_le hcu H.full.mem.usedLe
  have hpg : cellOf m / pageCells < x.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hcp
  have hpos : 0 < x.pages := lt_of_le_of_lt (Nat.zero_le _) hpg
  have hcap : hm.pt.cap ≠ 0 := fun h0 ↦ by
    have h1 := hP.le
    rw [h0] at h1
    exact absurd (lt_of_lt_of_le hpos h1) (by decide)
  have hpt : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ memRegions ma hm x :=
    List.mem_cons_of_mem _ (mem_blocks_pt (by
      simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]))
  have hpage : (hm.pg (cellOf m / pageCells), pageBytes) ∈ memRegions ma hm x :=
    List.mem_cons_of_mem _ (mem_blocks_page hpg)
  have hmod := Nat.mod_lt (cellOf m) (show 0 < pageCells by decide)
  refine ⟨away _ hpt _ 8 (by have := hP.le; dsimp only; omega) (by decide),
    away _ hpage _ 24 (by dsimp only; unfold pageBytes cellBytes pageCells at *; omega) (by decide),
    fun h0 ↦ ?_⟩
  -- The cell's address is past its page's, which is not null.
  obtain ⟨-, hnwp, hne, -⟩ := P.rt.2.2.1.2.2 _ (H.live _ (mem_blocks_page hpg)).1
  have hto := E3.sub_toNat (o := cellBytes * (cellOf m % pageCells)) (n := 24) hnwp
    (by unfold pageBytes cellBytes pageCells at *; omega) (by decide)
  have hz : (cellAddr hm.pg (cellOf m)).toNat = 0 := by rw [h0]; rfl
  unfold cellAddr at hz
  rw [hto] at hz
  have h00 : (0 : BitVec 64).toNat = 0 := rfl
  exact hne (BitVec.eq_of_toNat_eq (by omega))

end

variable [Host] {rt : Runtime} {S : Nat}

/-- **`heap_base`'s postcondition as a call on the `Mem`.** -/
theorem heapPost {σ : RtState} {hm : MemHdrs} {x : Mem GPow}
    {tb : Option GPowHdr} {m m' : MachineData}
    (P : MemCallPre rt (budget S) σ (reg m .rsi) hm x tb m)
    (hO : OutArgs σ (budget S) (reg m .rsi) hm x tb (reg m .rdi) 48 m)
    (hpost : HeapFullPost rt S σ x hm.gh tb m m') :
    match heapBase x (u32Arg m .rdx) with
    | .ok (k, x') => MemCallPost rt (budget S) σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) 48) []
        (fun _ m' ↦ WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧
          WordAt m'.dmem (reg m .rdi + 4#64) 4 k) m m'
    | .error e => MemCallPost rt (budget S) σ (reg m .rsi) hm x tb (heapMem x (u32Arg m .rdx))
        (InRange (reg m .rdi) 48) [] (fun _ m' ↦ ∃ ft, WordAt m'.dmem (reg m .rdi) 4 ft ∧ ft ≠ 5 ∧
          ft ≠ 2 ^ 32 - 1 ∧ ft = SegWalk.faultTag e) m m' := by
  rw [HeapFullPost, cellOf_eq] at hpost
  obtain ⟨⟨σ', h', tb', hP, htab, hstep, hoff, hown⟩, hres⟩ := hpost
  have G : GPowStep rt (budget S) σ σ' (reg m .rsi) hm x tb tb' h' (heapG x (u32Arg m .rdx))
      (InRange (reg m .rdi) 48) m m' :=
    GPowStep.of_post hP (fun _ h ↦ h) (heapG_inv P.held.full.inv _) htab hstep hoff hown
  have hWo : ∀ p, InRange (reg m .rdi) 48 p → ¬ memFoot (reg m .rsi) hm x p := fun p hp ↦
    (P.held.out_off hO.1.2.1 hO.2.1 hO.2.2.2 hO.2.2.1 p hp).1
  revert hres
  cases hb : heapBase x (u32Arg m .rdx) with
  | ok kx =>
    obtain ⟨k, x'⟩ := kx
    obtain rfl := heapBase_ok hb
    exact fun hres ↦ MemCallPost.of_gpow P G hWo hres
  | error f =>
    intro hres
    rw [heapMem_eq]
    refine MemCallPost.of_gpow (x := x) P G hWo ?_
    -- `heap_base`'s faults: `NotInK` (tag `2`) and `NotAGPower` (`3`); `FaultOut` is `False` else.
    cases f <;> first
      | exact ⟨2, hres.1, by decide, by decide, rfl⟩
      | exact ⟨3, hres.1, by decide, by decide, rfl⟩
      | exact hres.elim

/-- **`heap_base::<Mem>` as a call on the `Mem`**, from its full contract. -/
theorem memHeapBase_spec (hH : HeapFullSpec rt S) :
    MemHeapBaseSpec rt (budget S) := by
  intro σ hm x tb m ⟨P, hO, hU⟩
  have e : Kraken.label! heapBaseLabel = Kraken.label! ExecuteMem2.entryLabel := rfl
  rw [e]
  exact ((hH σ hm.pt hm.pg x hm.gh tb) m (heapPre P hO hU)).mono fun st hs ↦
    hs.imp_left fun ⟨h1, h2, hpost⟩ ↦ ⟨h1, h2, heapPost P hO hpost⟩

/-- **`heap_base::<Mem>` as a call on the `Mem`**, from `GPow::log_miss`'s contract. -/
theorem memHeapBase_spec_of {k : Nat} (hp : Placed ExecuteMem2.code k) (hlm : LogMissSpec rt S) :
    MemHeapBaseSpec rt (budget S) :=
  memHeapBase_spec (heap_full_spec hp hlm)

#guard_axioms memHeapBase_spec
#guard_axioms memHeapBase_spec_of

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
