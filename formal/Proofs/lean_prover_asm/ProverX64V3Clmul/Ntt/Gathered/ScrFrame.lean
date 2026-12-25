module

public import ProverX64V3Clmul.Ntt.Gathered.Kit
public import ProverX64V3Clmul.Ntt.Scratch.Regrow
public import ProverAsm.Witness.X64.Tramp.Run.Facts

/-!
# `GatheredPass::run`'s task closure: the cuts' regions, a step and a call on the way to the scratch

- `GCtx.addr`: the address each region's base ghost holds. `Lay ro L`: the regions `L`, with the read-only
  indices `ro`, are regions of the closure (`rsG`), each once, and all but the frame and the cell are
  read-only. `RegAt c g L`: a cut's first regions are `L`'s at those addresses.
- `Ok.region`: what a byte of such a region is. From it `Ok.wf` (a cut's environment is well formed),
  `Ok.fresh` (new regions of an edge) and `Ok.callEff` (a callee's effect, its stack overlapping the
  frame's first 48 bytes).
- `entry_at`: the entry is at the cut `entry`.
- `Ok.run_to`: a step on the claim's stack, in the cell and in the runtime's memory keeps the claim;
  `Ok.run_stack`, `Ok.pre_call`, `Ok.run_call`: the frame's writes and a call that keeps the live blocks.
- `Ok.words_le`: the scratch's words fit in the address space.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Model.Ntt (Gathered)
open ProverX64V3Clmul.Ntt (ScrCtx RtIn RtNow rtNow_iff)
open ProverX64V3Clmul.Ntt.Transform (gaInvR)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one some_none isNone_of_kept)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne byteOf_eq)

@[expose] public section

/-- **The regions `L`**, the read-only ones at the indices `ro`: regions of the closure, no two the same, and
all but the frame (`17`) and the cell (`21`) read-only. -/
abbrev Lay (ro : List Nat) (L : List (Nat × Nat)) : Prop :=
  (∀ q ∈ L, q ∈ rsG) ∧
    (∀ r < L.length, ∀ r2 < L.length, r ≠ r2 → (L.getD r (0, 0)).1 ≠ (L.getD r2 (0, 0)).1) ∧
    ∀ r < L.length, r ∈ ro ∨ (L.getD r (0, 0)).1 = 17 ∨ (L.getD r (0, 0)).1 = 21

namespace GCtx

variable (x : GCtx)

/-- **The address each region's base ghost holds.** -/
def addr [Kraken.Labels] (j : Nat) : BitVec 64 :=
  match j with
  | 17 => x.fb
  | 5 => x.env
  | 18 => gotAddr "memcpy"
  | 19 => gotAddr "memset"
  | 20 => x.pass
  | 21 => x.cell0
  | 23 => x.win
  | 24 => x.basep
  | 25 => addrOf ".LJTI627_0"
  | _ => 0

/-- **A cut's first regions are `L`'s**, at the closure's addresses. -/
def RegAt [Kraken.Labels] (c : Cut2) (g : Nat → BitVec 64) (L : List (Nat × Nat)) : Prop :=
  ∀ (r : Nat) (q : Nat × Nat), L[r]? = some q → (c.regions g)[r]? = some (x.addr q.1, q.2)

/-- The memory the runtime could change at the entry. -/
abbrev Rt0 (p : BitVec 64) : Prop := RtMem x.σ0 x.T x.lines x.m0.dmem p

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] : Nat → BitVec 64 := entryG x.m0 fsz entryLabs

/-- The entry's regions, as `rsG` names them. -/
def rsE : List (Nat × Nat) := [(17, 568), (5, 32), (18, 8), (19, 8), (25, 16)]

/-- The scratch's words. -/
def total : Nat := x.stageLen + x.scratchLen

end GCtx

end

public section

theorem lt_of_regions {c : Cut2} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (c.regions g)[r]? = some (b, n)) : r < c.rs.length := by
  rw [Cut.regions_get] at h
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

namespace GCtx

section
variable [Kraken.Labels] {x : GCtx}

/-- **A cut's regions from its ghosts.** -/
theorem regAt_of {c : Cut2} {g : Nat → BitVec 64} {L : List (Nat × Nat)} (hL : c.rs.take L.length = L)
    (hg : ∀ q ∈ L, g q.1 = x.addr q.1) : x.RegAt c g L := by
  intro r q hq
  have hr : r < L.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hq
    cases hq
  rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hL, hq, Option.map_some, hg q (List.mem_of_getElem? hq)]

/-- `Gh` names the regions of every cut from the borrow on. -/
theorem Gh.addr {g : Nat → BitVec 64} (h : x.Gh g) : ∀ q ∈ rsG, g q.1 = x.addr q.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  intro q hq
  simp only [rsG, rs0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end

section
variable [Host] {x : GCtx} {k : Nat} (hx : x.Ok)
include hx

/-! ## What a region's byte is -/

/-- A GOT slot of the runtime's: no byte of it on the claim's stack, in the cell, or the runtime's. -/
theorem Ok.got_byte {s : Label} (hs : s ∈ runtimeSyms) {p : BitVec 64} (hp : InRange (gotAddr s) 8 p) :
    (x.m0.dmem.get? p).isSome ∧ ¬ scratchRet x.m0 x.S p ∧ ¬ InRange x.cell0 scratchCellBytes p ∧ ¬ x.Rt0 p := by
  obtain ⟨e, hi⟩ := inRange_base hp
  have hg := hx.got.1 s hs
  have hm : (x.m0.dmem.get? p).isSome := by rw [← e]; exact hg.1.1 _ hi
  refine ⟨hm, fun h ↦ hx.stack_got h hs hi e, fun h ↦ ?_, ?_⟩
  · exact ((hx.tls 0 hx.T_pos).2.2.2 p h).2.1 s hs _ hi (inRange_one.mpr e)
  · rintro (h | h | ⟨i, hi', h⟩)
    · exact hg.2.2 _ hi (by rw [e]; exact h)
    · exact some_none hm h
    · have hpos : 0 < (x.lines i).2 := by
        rcases Nat.eq_zero_or_pos (x.lines i).2 with h' | h'
        · have hi2 : (p - (x.lines i).1).toNat < lineBytes * (x.lines i).2 := h
          rw [h'] at hi2; omega
        · exact h'
      exact hx.rtAt.2.2.2.1 _ ((hx.tls i hi').2.1 hpos) s hs _ hi (by rw [e]; exact h)

/-- **What a region of the closure is**: not empty, not wrapping, its bytes data memory at the entry and the
claim's own, and each on the claim's stack (the frame), in the cell, or in neither and none of the runtime's. -/
theorem Ok.region {q : Nat × Nat} (hq : q ∈ rsG) : 0 < q.2 ∧ NoWrap (x.addr q.1) q.2 ∧
    ∀ p, InRange (x.addr q.1) q.2 p → (x.m0.dmem.get? p).isSome ∧ x.Own p ∧
      ((q.1 = 17 ∧ InRange x.fb 568 p) ∨ (q.1 = 21 ∧ InRange x.cell0 scratchCellBytes p) ∨
        (q.1 ≠ 17 ∧ q.1 ≠ 21 ∧ ¬ scratchRet x.m0 x.S p ∧ ¬ InRange x.cell0 scratchCellBytes p ∧ ¬ x.Rt0 p)) := by
  have hI : ∀ r ∈ x.rsI, ∀ p, InRange r.1 r.2 p → (x.m0.dmem.get? p).isSome ∧ x.Own p ∧
      ¬ scratchRet x.m0 x.S p ∧ ¬ InRange x.cell0 scratchCellBytes p ∧ ¬ x.Rt0 p := fun r hr p hp ↦ by
    have h : InRegions x.rsI p := ⟨r, hr, hp⟩
    exact ⟨hx.rsI_mapped h, .inr (.inr (.inr (.inr h))), hx.rsI_stack h, fun hc ↦ hx.cell_rs hc (rsI_rs h),
      hx.rsI_rtMem h⟩
  have mE : (x.env, 32) ∈ x.rsI := by simp [GArgs.rsI, gaInvR]
  have mP : (x.pass, 193) ∈ x.rsI := by simp [GArgs.rsI, gaInvR]
  have mW : (x.win, windowHdrBytes) ∈ x.rsI := by simp [GArgs.rsI, gaInvR]
  have mB : (x.basep, 8) ∈ x.rsI := by simp [GArgs.rsI, gaInvR]
  have mJ : (addrOf ".LJTI627_0", 16) ∈ x.rsI := by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨gatheredJt, by simp [gatheredTables], ?_⟩)))
    simp only [gatheredJt, gatheredArms, List.length_map, List.length_range, List.length_cons, List.length_nil]
    rfl
  simp only [rsG, rs0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, ?_, fun p hp ↦ ⟨hx.stack_mapped (hx.frame_stack hp), .inl hp, .inl ⟨rfl, hp⟩⟩⟩
    show x.fb.toNat + 568 ≤ 2 ^ 64
    have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sc
    omega
  · exact ⟨by decide, hx.rsI_nw mE, fun p hp ↦
      let ⟨h1, h2, h3⟩ := hI _ mE p hp; ⟨h1, h2, .inr (.inr ⟨by decide, by decide, h3⟩)⟩⟩
  · exact ⟨by decide, (hx.got.1 _ memcpy_mem).2.1, fun p hp ↦
      let ⟨h1, h2⟩ := hx.got_byte memcpy_mem hp
      ⟨h1, .inr (.inl hp), .inr (.inr ⟨by decide, by decide, h2⟩)⟩⟩
  · exact ⟨by decide, (hx.got.1 _ memset_mem).2.1, fun p hp ↦
      let ⟨h1, h2⟩ := hx.got_byte memset_mem hp
      ⟨h1, .inr (.inr (.inl hp)), .inr (.inr ⟨by decide, by decide, h2⟩)⟩⟩
  · exact ⟨by decide, hx.rsI_nw mP, fun p hp ↦
      let ⟨h1, h2, h3⟩ := hI _ mP p hp; ⟨h1, h2, .inr (.inr ⟨by decide, by decide, h3⟩)⟩⟩
  · exact ⟨by decide, hx.cell_nw, fun p hp ↦
      ⟨hx.cell_map hp, .inr (.inr (.inr (.inl hp))), .inr (.inl ⟨rfl, hp⟩)⟩⟩
  · have hnw := hx.rsI_nw mW
    refine ⟨by decide, ?_, fun p hp ↦ ?_⟩
    · show x.win.toNat + 32 ≤ 2 ^ 64
      unfold NoWrap windowHdrBytes at hnw
      dsimp only at hnw
      omega
    · obtain ⟨h1, h2, h3⟩ := hI _ mW p (Nat.lt_of_lt_of_le hp (show 32 ≤ 33 by decide))
      exact ⟨h1, h2, .inr (.inr ⟨by decide, by decide, h3⟩)⟩
  · exact ⟨by decide, hx.rsI_nw mB, fun p hp ↦
      let ⟨h1, h2, h3⟩ := hI _ mB p hp; ⟨h1, h2, .inr (.inr ⟨by decide, by decide, h3⟩)⟩⟩
  · exact ⟨by decide, hx.rsI_nw mJ, fun p hp ↦
      let ⟨h1, h2, h3⟩ := hI _ mJ p hp; ⟨h1, h2, .inr (.inr ⟨by decide, by decide, h3⟩)⟩⟩

/-- **Two regions of the closure are apart** when one is the frame or the cell. -/
theorem Ok.reg_apart {q q' : Nat × Nat} (hq : q ∈ rsG) (hq' : q' ∈ rsG) (hne : q.1 ≠ q'.1)
    (h : q.1 = 17 ∨ q.1 = 21 ∨ q'.1 = 17 ∨ q'.1 = 21) : Apart (x.addr q.1) q.2 (x.addr q'.1) q'.2 := by
  obtain ⟨h0, -, h1⟩ := hx.region hq
  obtain ⟨h0', -, h1'⟩ := hx.region hq'
  refine apart_of_ne h0 h0' fun i hi j hj e ↦ ?_
  have a := (h1 _ (inRange_add' hi)).2.2
  have b := (h1' _ (inRange_add' hj)).2.2
  rw [← e] at b
  rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, -⟩ <;>
    rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3, b4, -⟩
  · exact hne (a1.trans b1.symm)
  · exact hx.cell_stack b2 (hx.frame_stack a2)
  · exact b3 (hx.frame_stack a2)
  · exact hx.cell_stack a2 (hx.frame_stack b2)
  · exact hne (a1.trans b1.symm)
  · exact b4 a2
  · exact a3 (hx.frame_stack b2)
  · exact a4 b2
  · omega

omit hx in
/-- A region of a cut laid out by `L`. -/
theorem lay_get {c : Cut2} {g : Nat → BitVec 64} {L : List (Nat × Nat)} (hR : x.RegAt c g L) {r : Nat}
    (hr : r < L.length) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    L.getD r (0, 0) ∈ L ∧ b = x.addr (L.getD r (0, 0)).1 ∧ n = (L.getD r (0, 0)).2 := by
  have hq : L[r]? = some (L.getD r (0, 0)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  rw [hR r _ hq, Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨List.mem_of_getElem? hq, hb.1.symm, hb.2.symm⟩

/-- **Two regions of a cut laid out by `L`** are apart, unless both are read-only. -/
theorem Ok.lay_apart {ro : List Nat} {L : List (Nat × Nat)} (hL : Lay ro L) {r r2 : Nat} (hr : r < L.length)
    (hr2 : r2 < L.length) (hne : r2 ≠ r) (hro : r ∉ ro ∨ r2 ∉ ro) :
    Apart (x.addr (L.getD r (0, 0)).1) (L.getD r (0, 0)).2 (x.addr (L.getD r2 (0, 0)).1) (L.getD r2 (0, 0)).2 := by
  have hm : ∀ {r}, r < L.length → L.getD r (0, 0) ∈ rsG := fun {r} h ↦ hL.1 _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h)
  refine hx.reg_apart (hm hr) (hm hr2) (hL.2.1 r hr r2 hr2 (Ne.symm hne)) ?_
  rcases hro with h | h
  · rcases (hL.2.2 r hr).resolve_left h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr ((hL.2.2 r2 hr2).resolve_left h))

/-- **A cut's environment is well formed** where the entry's data memory is kept. -/
theorem Ok.wf {c : Cut2} {g : Nat → BitVec 64} {L : List (Nat × Nat)} (hR : x.RegAt c g L) (hL : Lay c.ro L)
    (hlen : c.rs.length ≤ L.length) {d : MachineData} (hk : Kept x.m0.dmem d.dmem) :
    (c.envAt k g d).WFRo := by
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · obtain ⟨hm, rfl, rfl⟩ := lay_get hR (Nat.lt_of_lt_of_le (lt_of_regions h) hlen) h
    exact (hx.region (hL.1 _ hm)).2.1
  · obtain ⟨hm, rfl, rfl⟩ := lay_get hR (Nat.lt_of_lt_of_le (lt_of_regions h) hlen) h
    exact hk _ ((hx.region (hL.1 _ hm)).2.2 _ (inRange_add' hi)).1
  · have h1 := Nat.lt_of_lt_of_le (lt_of_regions h) hlen
    have h2 := Nat.lt_of_lt_of_le (lt_of_regions h') hlen
    obtain ⟨-, rfl, rfl⟩ := lay_get hR h1 h
    obtain ⟨-, rfl, rfl⟩ := lay_get hR h2 h'
    exact hx.lay_apart hL h1 h2 (Ne.symm hne) (.inl hr)

/-- **The new regions of an edge** to a cut laid out by `L`, none of them born. -/
theorem Ok.fresh {B : Cut2} {g' : Nat → BitVec 64} {L : List (Nat × Nat)} (hR : x.RegAt B g' L)
    (hL : Lay B.ro L) (hlen : B.rs.length ≤ L.length) (hborn : B.born = []) {d : MachineData}
    (hk : Kept x.m0.dmem d.dmem) (p : Nat) : Fresh2 x.m0 d x.Out B g' p := by
  intro r _ b n h
  have h1 := Nat.lt_of_lt_of_le (lt_of_regions h) hlen
  obtain ⟨hm, rfl, rfl⟩ := lay_get hR h1 h
  obtain ⟨-, hnw, hb⟩ := hx.region (hL.1 _ hm)
  refine ⟨fun i hi ↦ hk _ (hb _ (inRange_add' hi)).1, hnw, fun r2 b2 n2 hne h' hro ↦ ?_,
    fun _ i hi ho ↦ ho (hb _ (inRange_add' hi)).2.1, fun h ↦ by rw [hborn] at h; cases h⟩
  have h2 := Nat.lt_of_lt_of_le (lt_of_regions h') hlen
  obtain ⟨-, rfl, rfl⟩ := lay_get hR h2 h'
  exact hx.lay_apart hL h1 h2 hne hro

/-! ## A cut's ranges -/

omit [Host] hx in
/-- A byte in ranges of one region, from its base. -/
theorem lim_get [Kraken.Labels] {env : Env} {lim : List (Nat × Nat × Nat)} {r e : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) (hl : ∀ q ∈ lim, q.1 = r ∧ q.2.2 ≤ e) {a : BitVec 64}
    (h : InLim env lim a) : b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + e := by
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  obtain ⟨hq0, hq2⟩ := hl q hq
  rw [hq0, hb] at hb'
  cases hb'
  exact ⟨by omega, by omega⟩

/-- **The frame's bytes below the return address**: the claim's stack. -/
theorem Ok.lim_frame {env : Env} (hb : env.regions[0]? = some (x.fb, 568)) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 560) {a : BitVec 64} (h : InLim env lim a) : scratch x.m0 x.S a := by
  have := lim_get hb hl h
  have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sc
  rw [hx.scratch_iff]
  omega

/-- **The cell's bytes in a cut's coordinates.** -/
theorem Ok.lim_cell {env : Env} {r : Nat} (hb : env.regions[r]? = some (x.cell0, 40))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = r ∧ q.2.2 ≤ 40) {a : BitVec 64} (h : InLim env lim a) :
    InRange x.cell0 scratchCellBytes a := by
  have := lim_get hb hl h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by exact hx.cell_nw)]
  unfold scratchCellBytes
  omega

/-! ## A callee's effect -/

/-- The claim's own bytes are none of the memory the runtime could change at the entry. -/
theorem Ok.own_rt {p : BitVec 64} (h : x.Own p) : ¬ x.Rt0 p := by
  rcases h with h | h | h | h | h
  · exact hx.stack_rtMem (hx.frame_stack h)
  · exact (hx.got_byte memcpy_mem h).2.2.2
  · exact (hx.got_byte memset_mem h).2.2.2
  · exact hx.cell_rtMem h
  · exact hx.rsI_rtMem h

/-- A byte of the claim's own on its stack is the frame's. -/
theorem Ok.own_stack {p : BitVec 64} (h : x.Own p) (hs : scratchRet x.m0 x.S p) : InRange x.fb 568 p := by
  rcases h with h | h | h | h | h
  · exact h
  · exact absurd hs (hx.got_byte memcpy_mem h).2.1
  · exact absurd hs (hx.got_byte memset_mem h).2.1
  · exact absurd hs (hx.cell_stack h)
  · exact absurd hs (hx.rsI_stack h)

/-- **A callee's effect**: it writes the memory the runtime could change at the entry, its stack (which overlaps
the frame's first `48` bytes) and the ranges `clim`. -/
theorem Ok.callEff {A B : Cut2} {g g' : Nat → BitVec 64} {L : List (Nat × Nat)} (hR : x.RegAt A g L)
    (hL : Lay A.ro L) (hlen : A.rs.length ≤ L.length) (h0 : L[0]? = some (17, 568)) {p : Nat}
    {clim : List (Nat × Nat × Nat)} (hcl : (0, 0, 48) ∈ clim) {S' : Nat} (hS' : S' + 512 ≤ x.S)
    {d d1 d2 : MachineData} (hrsp : rspOf d1 = rspOf x.m0 - 512#64)
    (hs : SameOutside d1.dmem d2.dmem fun a ↦ x.Rt0 a ∨ scratch d1 S' a ∨ InLim (A.envAt k g d) clim a)
    (hk : Kept d1.dmem d2.dmem) (hsv : ∀ r, calleeSaved r = true → d2.regs.get64 r = d1.regs.get64 r) :
    CallEff (A.envAt k g d) x.Out x.m0 B g' p clim
      (fun a ↦ (x.Rt0 a ∨ scratch d1 S' a) ∧ ¬ InLim (A.envAt k g d) clim a) d1 d2 := by
  have hb0 : (A.envAt k g d).regions[0]? = some (x.fb, 568) := hR 0 _ h0
  have key : ∀ a, (x.Rt0 a ∨ scratch d1 S' a) ∧ ¬ InLim (A.envAt k g d) clim a → ¬ x.Own a := by
    rintro a ⟨h | h, hl⟩ ho
    · exact hx.own_rt ho h
    · obtain ⟨h1, -, h2⟩ := hx.callee_stk (n := 512) hrsp hS' h
      have hf := hx.own_stack ho (hx.scratch_ret h1)
      have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sc
      rw [hx.frame_iff] at hf
      exact hl ⟨_, hcl, x.fb, 568, hb0, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨hs.mono fun a h ↦ ?_, fun a h ↦ .inl (key a h), fun r b n hr i hi h ↦ ?_, hk, hsv⟩
  · by_cases hl : InLim (A.envAt k g d) clim a
    · exact .inl hl
    · exact .inr (.inl ⟨h.elim .inl fun h ↦ h.elim .inr fun h ↦ absurd h hl, hl⟩)
  · obtain ⟨hm, rfl, rfl⟩ := lay_get hR (Nat.lt_of_lt_of_le (lt_of_regions hr) hlen) hr
    exact key _ h ((hx.region (hL.1 _ hm)).2.2 _ (inRange_add' hi)).2.1

/-! ## The entry -/

omit hx in
/-- The entry's regions. -/
theorem entry_regAt (he : reg x.m0 .rdi = x.env) : x.RegAt entry x.g0 rsE := by
  have lo : ∀ j, j < 18 → x.g0 j = fixedG x.m0 fsz j := fun j hj ↦ entryG_low hj
  have h17 : x.g0 17 = x.fb := by rw [lo 17 (by decide)]; rfl
  have h5 : x.g0 5 = x.env := by rw [lo 5 (by decide), ← he]; rfl
  have h18 : x.g0 18 = gotAddr "memcpy" := by
    show entryG _ _ _ 18 = _
    unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  have h19 : x.g0 19 = gotAddr "memset" := by
    show entryG _ _ _ 19 = _
    unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  have h20 : x.g0 20 = addrOf ".LJTI627_0" := by
    show entryG _ _ _ 20 = _
    unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  intro r q hq
  rw [Cut.regions_get, show entry.rs = [(17, 568), (5, 32), (18, 8), (19, 8), (20, 16)] from rfl]
  rcases r with _ | _ | _ | _ | _ | r
  · cases hq; exact congrArg (fun a ↦ some (a, 568)) h17
  · cases hq; exact congrArg (fun a ↦ some (a, 32)) h5
  · cases hq; exact congrArg (fun a ↦ some (a, 8)) h18
  · cases hq; exact congrArg (fun a ↦ some (a, 8)) h19
  · cases hq; exact congrArg (fun a ↦ some (a, 16)) h20
  · simp [rsE] at hq

theorem Ok.env_eq : reg x.m0 .rdi = x.env := hx.pre.1.1

/-- **The entry** is at the cut `entry`. -/
theorem entry_at : At2 k x.m0 fsz x.Out NoH entry (fun _ _ ↦ True) x.g0 ⟨x.m0, Host.addrOf k⟩ := by
  have hR := entry_regAt hx.env_eq
  have hL : Lay entry.ro rsE := by decide
  refine At2.entry2 (hx.wf hR hL (by decide) fun _ h ↦ h) (fun w hw i hi ↦ ?_) (fun r b n h i hi ho ↦ ?_) trivial
  · have hG : ∀ l ∈ runtimeSyms, ∀ i < 8, x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        some (Sym.byteOf (Kraken.label! l).toBitVec i) := fun l hl i hi ↦ by
      rw [byteOf_eq]
      exact ProverAsm.Runtime.WordAt.byte (hx.got.1 l hl).1 hi
    have hbase : ∀ r q, rsE[r]? = some q → (entry.envAt k x.g0 x.m0).base r = x.addr q.1 := fun r q hq ↦
      Env.base_eq (env := entry.envAt k x.g0 x.m0) (hR r q hq)
    simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · show x.m0.dmem.get? ((entry.envAt k x.g0 x.m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
      rw [hbase 2 (18, 8) rfl, Nat.zero_add]
      exact hG _ memcpy_mem i hi
    · show x.m0.dmem.get? ((entry.envAt k x.g0 x.m0).base 3 + BitVec.ofNat 64 (0 + i)) = _
      rw [hbase 3 (19, 8) rfl, Nat.zero_add]
      exact hG _ memset_mem i hi
  · have h1 : r < rsE.length := lt_of_regions (c := entry) h
    obtain ⟨hm, rfl, rfl⟩ := lay_get hR h1 h
    exact ho ((hx.region (hL.1 _ hm)).2.2 _ (inRange_add' hi)).2.1

/-! ## The claim along a step and a call -/

/-- **A step of the claim that leaves the window**: it writes the claim's stack, the cell and the memory the runtime
could change at the entry, and leaves the scratch as `RtIn` says. -/
theorem Ok.run_to {D : Nat → Nat → Prop} {l l' : BitVec 64 × Nat} {len f len' f' : Nat} {d d' : MachineData}
    (h : x.RunG D l len f d)
    (hr : RtIn x.scr d' l' len' f') (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratch x.m0 x.S p ∨ InRange x.cell0 scratchCellBytes p ∨ x.Rt0 p) (hdf : d'.df = false) :
    x.RunG D l' len' f' d' :=
  ⟨hr, h.kept.trans hk, h.win.of_agree fun p hp ↦ hs p fun hw ↦ by
      rcases hW p hw with h' | h' | h'
      · exact hx.win_stack hp (hx.scratch_ret h')
      · exact hx.cell_rs h' (win_rs hp)
      · exact hx.win_rtMem hp h',
    (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ (hW p hw).elim .inl fun h' ↦
      h'.elim (fun h' ↦ .inr (.inl h')) fun h' ↦ .inr (.inr (.inr h')), hdf⟩

/-- **The claim at the entry**, its scratch free. -/
theorem Ok.run_start : ∃ l len, x.RunG D0 l len 0 x.m0 := by
  have hn : RtNow x.scr x.m0 := by
    refine ⟨x.σ0, x.scr.lines x.scr.w, ?_, fun _ _ ↦ .inl trivial, ?_, fun p _ hu ↦ hu⟩ <;>
      rw [ScrCtx.linesW_lines (x := x.scr)]
    · exact ProverX64V3Clmul.Runtime.rtStep_of_offRt hx.rtAt hx.tls (fun _ h ↦ h)
        (W := fun _ ↦ False) (fun _ _ ↦ rfl) fun _ h ↦ h.elim
    · exact fun b hb hn ↦ .inr (hn.resolve_left fun h' ↦ h' hb)
  obtain ⟨l, len, hr⟩ := (rtNow_iff hx.scr).mp hn
  exact ⟨l, len, hx.runG_of hr (fun _ h ↦ h) (fun _ _ ↦ rfl) hx.df⟩

/-- **The frame's writes** keep the claim. -/
theorem Ok.run_frame {env : Env} (hb : env.regions[0]? = some (x.fb, 568)) {l : BitVec 64 × Nat} {len f : Nat}
    {d d' : MachineData} (h : x.RunG D0 l len f d) (hk : Kept d.dmem d'.dmem) {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside d.dmem d'.dmem (InLim env lim)) (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 560)
    (hdf : d'.df = d.df) : x.RunG D0 l len f d' :=
  hx.runG_stack h hk hs (fun _ hp ↦ .inl (hx.lim_frame hb hl hp)) (hdf.trans h.df)

/-- **The runtime's precondition of a call from the frame**, `Sc + 56` bytes of stack, at the runtime's state
along the claim: its memory is memory the runtime could change at the entry. -/
theorem Ok.pre_call {σ : RtState} {l : BitVec 64 × Nat} {d : MachineData} (hrt : RtAt x.rt σ d.dmem)
    (hR : ProverX64V3Clmul.Ntt.RtFacts x.scr σ l) (hk : Kept x.m0.dmem d.dmem)
    (hrsp : rspOf d = rspOf x.m0 - 512#64) :
    RtPre x.rt (x.Sc + 56) σ d ∧ RtPre x.rt x.Sc σ d ∧ ∀ p, σ.own p → x.Rt0 p := by
  have h1 : RtPre x.rt (x.Sc + 56) σ d := hx.scr.rtPreCall hrt hR.2.2.2.1 hk hrsp
  exact ⟨h1, ⟨ProverX64V3Clmul.Runtime.StackOk.mono h1.1 (Nat.le_add_right _ _), h1.2.1, h1.2.2.1,
    fun p hp ↦ h1.2.2.2.1 p (ProverX64V3Clmul.Ntt.scratchRet_mono h1.1.1 (Nat.le_add_right _ _) hp),
    h1.2.2.2.2.1, fun s hs i hi hp ↦ h1.2.2.2.2.2 s hs i hi
      (ProverX64V3Clmul.Ntt.scratchRet_mono h1.1.1 (Nat.le_add_right _ _) hp)⟩, hR.2.2.2.1⟩

omit hx in
/-- A runtime call's writes, as `Ok.callEff` takes them. -/
theorem post_same {S' : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hpost : RtPost x.rt S' σ σ' G d1 d2) (hk : Kept x.m0.dmem d1.dmem) (hown : ∀ p, σ.own p → x.Rt0 p)
    {W : BitVec 64 → Prop} (hG : ∀ p, G p → x.Rt0 p ∨ W p) :
    SameOutside d1.dmem d2.dmem fun a ↦ x.Rt0 a ∨ scratch d1 S' a ∨ W a :=
  hpost.2.2.2.1.mono fun a h ↦ by
    rcases h with h | h | h | h
    · exact .inl (hown a h)
    · exact .inr (.inl h)
    · exact (hG a h).imp_right .inr
    · exact .inl (.inr (.inl (isNone_of_kept hk h)))

/-- **A runtime call that keeps the live blocks** keeps the claim, its scratch free: for every state `σ` the
runtime may be in, the precondition and the claim after the call. -/
theorem Ok.run_call {l : BitVec 64 × Nat} {len : Nat} {d1 : MachineData} (h : x.RunG D0 l len 0 d1)
    (hrsp : rspOf d1 = rspOf x.m0 - 512#64) :
    ∃ σ, RtPre x.rt (x.Sc + 56) σ d1 ∧ RtPre x.rt x.Sc σ d1 ∧ (∀ p, σ.own p → x.Rt0 p) ∧
      ∀ S' ≤ x.Sc + 56, ∀ σ' d2, RtPost x.rt S' σ σ' (fun _ ↦ False) d1 d2 → σ'.live = σ.live → HoleKept d1 d2 →
        d2.df = false → ∃ l' len', x.RunG D0 l' len' 0 d2 := by
  obtain ⟨σ, l1, hst, ho, hnl, hh⟩ := (rtNow_iff hx.scr).mpr ⟨l, len, h.rtIn⟩
  have hR : ProverX64V3Clmul.Ntt.RtFacts x.scr σ l1 :=
    ⟨fun i hi ↦ (hst.2.1 i hi).2, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2, ho, hnl⟩
  obtain ⟨hp1, hp2, hown⟩ := hx.pre_call hst.1 hR h.kept hrsp
  refine ⟨σ, hp1, hp2, hown, fun S' hS' σ' d2 hpost hlive hhk hdf ↦ ?_⟩
  have hsc : ∀ p, scratch d1 S' p → scratch x.m0 x.S p := fun p hp ↦
    (hx.callee_stk (n := 512) hrsp (by have := hx.sc; omega) hp).1
  obtain ⟨l', len', hr⟩ := (rtNow_iff hx.scr).mp
    (RtNow.of_post hx.scr hst ho hnl h.kept hh hpost hlive hhk fun p hp ↦ hx.scratch_ret (hsc p hp))
  exact ⟨l', len', hx.run_to h hr hpost.1.2
    (post_same hpost h.kept hown (W := fun _ ↦ False) fun _ h ↦ h.elim)
    (fun p hp ↦ hp.elim (.inr ∘ .inr) fun hp ↦ hp.elim (fun hp ↦ .inl (hsc p hp)) False.elim) hdf⟩

/-! ## The scratch's words -/

/-- **The stage and the scratch fit in the window's bytes.** -/
theorem Ok.words_le : 8 * x.total ≤ 2 ^ 64 := by
  have hw := hx.win_nw
  have hB := Gathered.B_eq x.gp hx.gpOk.layer_g
  obtain ⟨m, hm⟩ := hx.gpOk.held
  have hBpos : 0 < x.gp.B := by unfold Gathered.B; exact Nat.pow_pos (by decide)
  have hnB : x.nB = m := by unfold GArgs.nB; rw [hm, Nat.mul_div_cancel_left _ hBpos]
  have hm0 : 0 < m := by
    have := hx.geo.held
    rw [hm] at this
    exact Nat.pos_of_mul_pos_left this
  -- a group is at most a block's words
  have hg : x.group ≤ x.gp.B * x.n := by
    unfold GArgs.group GArgs.width
    rw [hB, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    split
    · next hs =>
      obtain ⟨⟨c, hc⟩, hl⟩ := hx.staged hs
      have h8 : 8 ≤ x.gp.step := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hl
        exact this
      have hn8 : 8 ≤ x.n := by have := hx.nPos; omega
      calc 64 = 8 * 8 := rfl
        _ ≤ x.gp.step * x.n := Nat.mul_le_mul h8 hn8
    · have := Gathered.step_pos x.gp
      exact Nat.le_mul_of_pos_left _ this
  have hlen : x.len = m * (x.gp.B * x.n) := by
    unfold GArgs.len; rw [hm, Nat.mul_comm x.gp.B m, Nat.mul_assoc]
  have ht : x.total ≤ x.len := by
    rw [hlen]
    unfold total GArgs.stageLen GArgs.scratchLen
    rw [hnB]
    have h1 : x.gp.B * x.n ≤ m * (x.gp.B * x.n) := Nat.le_mul_of_pos_left _ hm0
    by_cases hu : x.usesStage = true
    · by_cases h2 : 1 < m
      · have h3 : 2 * (x.gp.B * x.n) ≤ m * (x.gp.B * x.n) := Nat.mul_le_mul_right _ h2
        simp only [hu, ↓reduceIte, Bool.not_true, Bool.false_or, h2, decide_true]
        omega
      · simp only [hu, ↓reduceIte, Bool.not_true, Bool.false_or, h2, decide_false, Bool.false_eq_true]
        omega
    · simp only [hu, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.false_eq_true]
      omega
  omega

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
