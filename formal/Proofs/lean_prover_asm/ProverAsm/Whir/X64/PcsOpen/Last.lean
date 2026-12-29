module

public import ProverAsm.Whir.X64.PcsOpen.Head
import all ProverAsm.Whir.X64.PcsOpen.Edges

/-!
# `pcs::open`: the out-of-domain claim

From cut 221 to cut 266. The code copies the point of the `Committed` into a new block (`to_c229`, `to_c239`), writes
    the
last claim and frees the old point (`to_c266`). The two leaves for an empty point and an empty buffer are dead: the
    point
has `μ ≥ 16` coordinates. `last_step` is the whole segment.

At 266 region 6 is the 16 bytes below the frame, where the opening's two stack arguments go.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

theorem rdi221 : w221.S1.reg .rdi = some (sz24 (.var 49)) := by decide +kernel

theorem rbx221 : rv w221.S1 .rbx = sz24 (.var 49) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sg : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat}
  {Stp : MachineState → Prop}

theorem mu_bounds (hE : Entry rt S σ0 a m0) : 16 ≤ a.μ ∧ a.μ ≤ 30 := by
  obtain ⟨i, j, h, -⟩ := admissible_iff.mp hE.adm
  have := i.isLt
  omega

/-- The facts at 229. -/
def Q229 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Conf a m0 g ∧ g 61 = BitVec.ofNat 64 (24 * a.μ) ∧ ∃ qs, Copied a qs a.rest.length ∧
    Got rt S σ0 m0 (g 60) (24 * a.μ) (Bl a g qs) (Tx a g qs) d

/-- The facts at 239. -/
def Q239 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Conf a m0 g ∧ g 60 ≠ 0 ∧ (g 60).toNat % 8 = 0 ∧ g 62 = off (g 45) (56 * a.rest.length) ∧
    ∃ qs, Copied a qs a.rest.length ∧
      HeapAt rt S σ0 m0 [] ((g 60, 24 * a.μ) :: Bl a g qs) ((g 60, a.z.flatMap E.toBytes) :: Tx a g qs) d

/-- All claims of the opening, the out-of-domain one last. -/
abbrev allPts (a : PcsOpenArgs) : List StackPoint := pts a ++ [⟨0, a.z, a.v⟩]

/-- The facts at 266: `qs` are the copies of all claims, the last one first; the old point's block is freed. -/
def Q266 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Conf a m0 g ∧ ∃ qs : List Copy, qs.map (·.2) = (allPts a).reverse ∧ (∀ q ∈ qs, q.1 ≠ 0 ∧ q.1.toNat % 8 = 0) ∧
    HeapAt rt S σ0 m0 [a.oodBlock m0.dmem] (Bl a g qs) (Tx a g qs) d

/-- **From 221**: `malloc` for the point's copy. -/
theorem to_c229 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hSg : Sg + 336 ≤ S)
    (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c229 (Q229 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  have hmu := mu_bounds hE
  obtain ⟨hc, qs, hq, hH⟩ := hA.p
  refine hA.walk hp w221 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, hcd, _⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have h0 : g 49 = 0 := (test_zero hcd.1).mp rfl
    rw [hc.zlen] at h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have h1 : a.μ = 0 := this
    omega
  · have hv : (Sym.var 49).eval (c221.envAt k g st.data) = BitVec.ofNat 64 a.μ := hc.zlen
    have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (24 * a.μ) := (hm.regs .rdi _ rdi221).trans (sz24_eval hv)
    have hrdiN : (reg st1.data .rdi).toNat = 24 * a.μ := by
      rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hb : BornIn c221 g (Bl a g qs) := .nil rfl
    have hH1 := frame_heap hE hS (fun _ h => no_old h) hA hm (lim := [dR]) (by decide +kernel) hH
    refine (malloc_call (Stp := Stp) (P' := Q229 rt S σ0 a m0) (B := c229) (σ := σ229) hmal hSg hE
      (fun _ h => no_old h) hA hm hpc rfl e229 (by decide +kernel) hH1 hb (by rw [hrdiN]; omega) fun d2 h => ?_).mono
        fun _ h => h.imp_left fun h => ⟨_, h⟩
    have hg : ∀ j < 51, gC σ229 [(.rax, 60)] [] (c221.envAt k g st.data) d2 j = g j := fun j hj =>
      gC_lt (n := 51) (by decide) (by decide) hj
    refine ⟨fresh2_none (Nat.le_refl 6), fun q hq => by cases hq, hc.congr hg, ?_, qs, hq, ?_⟩
    · show (rv w221.S1 .rbx).eval (c221.envAt k g st.data) = _
      rw [rbx221]
      exact sz24_eval hv
    · rw [Bl_congr hg, Tx_congr hg]
      rw [hrdiN] at h
      exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2 3 (by decide) (by omega), h3⟩

/-- **The last claim's slot as region 6 at 239.** -/
theorem fresh_last239 (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k A P g st) (hcA : cutOk A = true)
    (hg : ∀ j < 21, g' j = g j) {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {d : MachineData}
    (hH : HeapAt rt S σ0 m0 [] new txt d) (hCB : CB a g' ∈ new) (h62 : g' 62 = off (g' 45) (56 * a.rest.length)) :
    Fresh2 m0 d (Out a m0) c239 g' 6 := by
  obtain ⟨⟨τ, h⟩, -, -⟩ := hH
  obtain ⟨c1, c2, -⟩ := h.rtAt.2.1.2.2 _ (h.mem_live hCB)
  have c2' : (g' 45).toNat + 56 * (a.rest.length + 1) ≤ 2 ^ 64 := c2
  have e7 : (off (g' 45) (56 * a.rest.length)).toNat = (g' 45).toNat + 56 * a.rest.length :=
    toNat_add_ofNat _ _ (by omega)
  have b7 : ∀ j < 56, InRange (CB a g').1 (CB a g').2 (off (g' 45) (56 * a.rest.length) + BitVec.ofNat 64 j) :=
    fun j hj => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt (by show _ < 56 * (a.rest.length + 1); omega)
  have o7 : ∀ j < 56, Out a m0 (off (g' 45) (56 * a.rest.length) + BitVec.ofNat 64 j) := fun j hj =>
    base_out hE hS (fun _ h => no_old h) (h.base _ hCB _ (b7 j hj))
  intro r hr b n hb
  have hr8 : r < 7 := regions_lt hb
  obtain rfl : r = 6 := by omega
  have hb' : (g' 62, 56) = (b, n) := Option.some.inj hb
  rw [h62, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨fun j hj => (h.blk hCB (b7 j hj)).1, by show _ + 56 ≤ _; rw [e7]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h' => absurd (by decide : 6 ∈ c239.born) h', fun _ j hj => .inl (o7 j hj)⟩
  have hr2 : r2 < 7 := regions_lt hb2
  obtain ⟨h1, -, h3⟩ := low_mine hA hcA (by decide +kernel) hg (by omega : r2 < 6) hb2
  exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Out a m0) (by decide) h1 o7 fun j hj h' => h' (h3 j hj)

/-- **From 229**: `memcpy` of the point. -/
theorem to_c239 (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec Sg) (hSg : Sg + 336 ≤ S)
    (hE : Entry rt S σ0 a m0) (hStp : ∀ st, AllocStop st → Stp st) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c229 (Q229 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c239 (Q239 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  have hmu := mu_bounds hE
  obtain ⟨hc, h61, qs, hq, h⟩ := hA.p
  obtain ⟨-, -, -, -, -, hes, -, hcap⟩ := ood_words hE
  refine hA.walk hp w229 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact (stop_leaf hp hE hS hA (by decide +kernel) hm hpc e376 w376 (.inr ⟨rfl, by decide +kernel⟩)).mono
      fun _ h => .inr (hStp _ h)
  obtain ⟨h0, -⟩ | ⟨h0, hal, hH⟩ := h
  · exact absurd ((test_zero hcd.1).mpr h0) (by decide)
  have hrdi : reg st1.data .rdi = g 60 := hm.regs .rdi (.var 60) (by decide +kernel)
  have hrsi : reg st1.data .rsi = a.zBuf := (hm.regs .rsi (.var 48) (by decide +kernel)).trans hc.zbuf
  have hrdx : (reg st1.data .rdx).toNat = 24 * a.μ := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 61) (by decide +kernel)]
    show (g 61).toNat = _
    rw [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : BornIn c229 g (Bl a g qs) := .nil rfl
  have hap := (List.pairwise_cons.mp hH.2.2).1
  have hH1 := frame_heap hE hS (fun _ h => no_old h) hA hm (lim := [dR]) (by decide +kernel) hH
  have hesm : Mapped m0.dmem a.zBuf (24 * a.μ) := by rw [← hE.zlen]; exact es_mapped hes
  have hesw : NoWrap a.zBuf (24 * a.μ) := by rw [← hE.zlen]; exact hes.1
  refine (memcpy_call (Stp := Stp) (P' := Q239 rt S σ0 a m0) (B := c239) (σ := σ239) (new' := Bl a g qs) hcpy hSg hE
    (fun _ h => no_old h) hA hm hpc rfl e239 (by decide +kernel) hH1 (by rw [hrdi]; exact List.mem_cons_self) hrsi hrdx
    hesm hesw (src_ok hE (r := a.oodBlock m0.dmem) (.inr rfl) (Nat.mul_le_mul_left _ hcap) hesm) (fun x hx => ?_) hb
    (Tx_in hc.lad (Nat.le_succ_of_le (Nat.le_of_eq hq.1))) fun d2 h => ?_).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
  · rw [hrdi]
    refine ⟨List.mem_cons_of_mem _ hx, fun he => ?_⟩
    have := hap x hx
    rw [he] at this
    unfold Apart at this
    simp only at this
    omega
  · rw [hrdi, bytesOf_eq hes.2 ((len_Es _).trans (by rw [hE.zlen]))] at h
    have hg : ∀ j < 62, gC σ239 [] [] (c229.envAt k g st.data) d2 j = g j := fun j hj =>
      gC_lt (n := 62) (by decide) (by decide) hj
    have hslot : ∀ {B : Cut2} {g1 : Nat → BitVec 64} {d : MachineData}, g1 8 = g 8 → g1 45 = g 45 →
        (mkAdd64 (.var 45) (mkBin .mul .W64 (.var 8) (.lit 56))).eval (B.envAt k g1 d) =
          off (g 45) (56 * a.rest.length) := fun {B g1 d} h8 h45 => by
      rw [eval_mkAdd64, eval_mkBin]
      show g1 45 + BinOp.mul.apply .W64 (g1 8) (BitVec.ofNat 64 56) = _
      rw [h8, h45, ghost8 hE hA.fixed, mul64, ← BitVec.ofNat_mul, Nat.mul_comm]
      rfl
    have h62 : gC σ239 [] [] (c229.envAt k g st.data) d2 62 = off (g 45) (56 * a.rest.length) := hslot rfl rfl
    have hH2 : HeapAt rt S σ0 m0 [] ((g 60, 24 * a.μ) :: Bl a (gC σ239 [] [] (c229.envAt k g st.data) d2) qs)
        ((g 60, a.z.flatMap E.toBytes) :: Tx a (gC σ239 [] [] (c229.envAt k g st.data) d2) qs) d2 := by
      rw [Bl_congr fun j hj => hg j (by omega), Tx_congr fun j hj => hg j (by omega)]
      exact h
    refine ⟨fresh_last239 hE hS hA (by decide +kernel) (fun j hj => hg j (by omega)) hH2
      (List.mem_cons_of_mem _ mem_CB) (by rw [h62, hg 45 (by decide)]), fun q hq => ?_,
      hc.congr fun j hj => hg j (by omega), by rw [hg 60 (by decide)]; exact h0, by rw [hg 60 (by decide)]; exact hal,
      by rw [h62, hg 45 (by decide)], qs, hq, by rw [hg 60 (by decide)]; exact hH2⟩
    rw [List.mem_singleton.mp hq]
    refine (hslot (hg 8 (by decide)) (hg 45 (by decide))).trans ?_
    rw [← h62]
    refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 0) (Env.base_eq (n := 56) rfl).symm)
    exact (BitVec.add_zero _).symm

/-- **The 16 bytes below the frame as region 6 at 266.** -/
theorem fresh_266 (hE : Entry rt S σ0 a m0) (hS : 352 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k A P g st) (hcA : cutOk A = true)
    (hg : ∀ j < 21, g' j = g j) {old new : List (BitVec 64 × Nat)} (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem)
    {txt : List (BitVec 64 × List UInt8)} {d : MachineData} (hH : HeapAt rt S σ0 m0 old new txt d)
    (h63 : g' 63 = rspOf m0 - BitVec.ofNat 64 352) : Fresh2 m0 d (Out a m0) c266 g' 6 := by
  obtain ⟨⟨τ, h⟩, -, -⟩ := hH
  have hst := stk hE
  have hN := rsp_sub hE hS
  have hb7 : ∀ j < 16, (rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 352 + j :=
    fun j hj => by rw [toNat_add_ofNat _ _ (by omega), hN]
  have o7 : ∀ j < 16, Out a m0 (rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 j) := fun j hj =>
    below_out hE (by omega) (by rw [hb7 j hj]; omega) (by rw [hb7 j hj]; omega)
  intro r hr b n hb
  have hr8 : r < 7 := regions_lt hb
  obtain rfl : r = 6 := by omega
  have hb' : (g' 63, 16) = (b, n) := Option.some.inj hb
  rw [h63, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨fun j hj => ?_, by show _ + 16 ≤ _; rw [hN]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h' => absurd (by decide : 6 ∈ c266.born) h', fun _ j hj => .inl (o7 j hj)⟩
  · have hq : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 j) :=
      (scr_iff hE).mpr (by rw [hb7 j hj]; omega)
    cases he : d.dmem.get? (rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 j) with
    | none => exact absurd (h.none (by rw [he]; rfl)) ((stOk hE ho) _ hq).1
    | some _ => rfl
  · have hr2 : r2 < 7 := regions_lt hb2
    obtain ⟨h1, -, h3⟩ := low_mine hA hcA (by decide +kernel) hg (by omega : r2 < 6) hb2
    exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Out a m0) (by decide) h1 o7 fun j hj h' => h' (h3 j hj)

/-- **From 239**: the last claim is written, the old point freed. -/
theorem to_c266 (hp : NativeRustcX64.Placed code k) (hfree : FreeSpec rt Sg) (hSg : Sg + 336 ≤ S) (hS2 : 352 ≤ S)
    (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c239 (Q239 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c266 (Q266 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  have hmu := mu_bounds hE
  obtain ⟨hc, h0, hal, h62, qs, hq, hH⟩ := hA.p
  obtain ⟨u1, -, -, -, hv, hes, hz0, hcap⟩ := ood_words hE
  refine hA.walk hp w239 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, hcd, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h47 : g 47 = 0 := (eq64 hcd.1).mp rfl
    rw [hc.zcap] at h47
    have := congrArg BitVec.toNat h47
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt u1.1] at this
    have h1 : wordOf m0.dmem (off a.committed proverDataBytes) 8 = 0 := this
    omega
  have hzl : a.z.length = a.μ := hE.zlen
  have hblk : ptBlk (g 60, ⟨0, a.z, a.v⟩) = [(g 60, 24 * a.μ)] := by
    unfold ptBlk
    rw [ite_eq_right (show ¬a.z.length = 0 by omega)]
    show [(g 60, 24 * a.z.length)] = _
    rw [hzl]
  have hCB : CB a g ∈ (g 60, 24 * a.μ) :: Bl a g qs := List.mem_cons_of_mem _ mem_CB
  have hb6 : (c239.regions g)[6]? = some (off (g 45) (56 * a.rest.length), 56) := by
    rw [← h62]
    rfl
  have hb : ∀ {new}, CB a g ∈ new → BornIn c239 g new := fun hCB r hr' b n hb => by
    have hr' : r ∈ [6] := hr'
    rw [List.mem_singleton] at hr'
    subst hr'
    rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨_, hCB, fun j hj => ?_⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt (by show _ < 56 * (a.rest.length + 1); omega)
  have hnw : NoWrap (g 45) (56 * (a.rest.length + 1)) := by
    obtain ⟨⟨τ, hh⟩, -, -⟩ := hH
    exact (hh.rtAt.2.1.2.2 _ (hh.mem_live hCB)).2.1
  have hoff := loop_off (pre := [(g 60, 24 * a.μ)]) hc.lad hH (qs := qs) (by rw [hq.1]; omega)
  rw [hq.1] at hoff
  have hoff2 : ∀ t ∈ (g 60, a.z.flatMap E.toBytes) :: Tx a g qs, ∀ j < t.2.length,
      ¬InRange (off (g 45) (56 * a.rest.length)) 56 (t.1 + BitVec.ofNat 64 j) := by
    intro t ht j hj h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hH.off_apart List.mem_cons_self hCB ((List.pairwise_cons.mp hH.2.2).1 _ mem_CB)
        (TxtIn.self (g 60, 24 * a.μ) _ (by rw [len_Es, hzl])) hj (slot_in (by omega) hnw h).1
    · exact hoff t ht j hj h
  have mem : (a.committed, committedBytes) ∈
      [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)] := by simp
  have hb1 : (c239.envAt k g st.data).regions[1]? = some (a.committed, 240) := by
    show some (g 4, 240) = _
    rw [show g 4 = a.committed from (hA.fixed.regs .rsi).trans hE.rsi]
  have hv1 : BytesAt (c239.envAt k g st.data).mem0 (off a.committed 200) a.v.toBytes := fun j hj => by
    have hj' : j < 24 := hj
    rw [← hv j hj]
    show st.data.dmem.get? (off a.committed 200 + BitVec.ofNat 64 j) = _
    rw [show off a.committed 200 + BitVec.ofNat 64 j = off a.committed (200 + j) from off_off _ _ _]
    exact mine_same hE hS (fun _ h => no_old h) hH mem (by show _ < 240; omega)
  have hby := slot_bytes hm (show (c239.envAt k g st.data).regions[6]? = _ from hb6) hb1
    (vl := .var 49) (vp := .var 60) (vo := .var 50) (r := 6) (s := 1) (o := 200) (by decide +kernel)
    (q := (g 60, ⟨0, a.z, a.v⟩)) (by rw [hzl]; exact hc.zlen) (by rw [hzl]; omega) rfl hc.zoff (by decide) hv1
  have h1 := heap_slot hE hS (fun _ h => no_old h) hA hm hb6 (by decide +kernel) (hb hCB) hH hoff2
    ⟨_, hCB, 56 * a.rest.length, rfl, by rw [len_cl]; exact Nat.le_refl _⟩ hby
  have e1 : Bl a g ((g 60, ⟨0, a.z, a.v⟩) :: qs) = (g 60, 24 * a.μ) :: Bl a g qs := by
    unfold Bl ptBlocks
    rw [List.flatMap_cons, hblk]
    rfl
  have e2 : Tx a g ((g 60, ⟨0, a.z, a.v⟩) :: qs) = (off (g 45) (56 * a.rest.length), clBytes (g 60, ⟨0, a.z, a.v⟩)) ::
      (g 60, a.z.flatMap E.toBytes) :: Tx a g qs := by
    unfold Tx
    rw [clTxt, hblk, hq.1]
    rfl
  rw [← e1, ← e2] at h1
  have hrdi : reg st1.data .rdi = (a.oodBlock m0.dmem).1 := (hm.regs .rdi (.var 48) (by decide +kernel)).trans hc.zbuf
  refine (free_call (Stp := Stp) (P' := Q266 rt S σ0 a m0) (B := c266) (σ := σ266) hfree hSg hE
    (fun _ h => no_old h) hA hm hpc rfl e266 (by decide +kernel) h1 hrdi
    (.inr ⟨rfl, List.not_mem_nil, rfl, rfl⟩) (List.Sublist.refl _) (hb mem_CB) (fun t ht => ⟨ht, ?_⟩) fun d2 h =>
        ?_).mono
      fun _ h => h.imp_left fun h => ⟨_, h⟩
  · obtain ⟨⟨τ, hh⟩, -, -⟩ := h1
    exact (hh.txt t ht).1
  · have hg : ∀ j < 63, gC σ266 [] [] (c239.envAt k g st.data) d2 j = g j := fun j hj =>
      gC_lt (n := 63) (by decide) (by decide) hj
    have b0 : ∀ {B : Cut2} {g1 : Nat → BitVec 64} {d : MachineData}, B.rs[0]? = some (17, 344) → g1 17 = g 17 →
        (B.envAt k g1 d).base 0 = rspOf m0 - BitVec.ofNat 64 336 := fun {B g1 d} h h' => by
      refine (Env.base_eq (n := 344) ?_).trans (base17 hA.fixed)
      show (B.regions g1)[0]? = _
      rw [Cut.regions_get, h, ← h']
      rfl
    have h63 : gC σ266 [] [] (c239.envAt k g st.data) d2 63 = rspOf m0 - BitVec.ofNat 64 352 := by
      show (c239.envAt k g st.data).base 0 + BitVec.ofInt 64 (-16) = _
      rw [b0 rfl rfl, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have hH2 : HeapAt rt S σ0 m0 [a.oodBlock m0.dmem]
        (Bl a (gC σ266 [] [] (c239.envAt k g st.data) d2) ((g 60, ⟨0, a.z, a.v⟩) :: qs))
        (Tx a (gC σ266 [] [] (c239.envAt k g st.data) d2) ((g 60, ⟨0, a.z, a.v⟩) :: qs)) d2 := by
      rw [Bl_congr fun j hj => hg j (by omega), Tx_congr fun j hj => hg j (by omega)]
      exact h
    refine ⟨fresh_266 hE hS2 hA (by decide +kernel) (fun j hj => hg j (by omega)) (fun _ h => List.mem_singleton.mp h)
        hH2
      h63, fun q hq => ?_, hc.congr fun j hj => hg j (by omega), (g 60, ⟨0, a.z, a.v⟩) :: qs, ?_, fun q hq' => ?_, hH2⟩
    · have hb63 : (c266.envAt k (gC σ266 [] [] (c239.envAt k g st.data) d2) d2).base 6 =
          rspOf m0 - BitVec.ofNat 64 352 := (Env.base_eq (n := 16) rfl).trans h63
      have hq' : q ∈ [((.ptr 0 (-8) : Sym), 6, (8 : Int)), (.ptr 0 (-16), 6, 0)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · show (c266.envAt k _ d2).base 0 + BitVec.ofInt 64 (-8) = (c266.envAt k _ d2).base 6 + BitVec.ofInt 64 8
        rw [hb63, b0 rfl (hg 17 (by decide)), BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          BitVec.add_assoc]
        rfl
      · show (c266.envAt k _ d2).base 0 + BitVec.ofInt 64 (-16) = (c266.envAt k _ d2).base 6 + BitVec.ofInt 64 0
        rw [hb63, b0 rfl (hg 17 (by decide)), BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          BitVec.add_assoc]
        rfl
    · have hall : (pts a).take a.rest.length = pts a := List.take_of_length_le (by rw [List.length_map])
      rw [List.map_cons, hq.2.1, hall, List.reverse_append]
      rfl
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨h0, hal⟩
      · exact hq.2.2 q hq'

/-- **From the copied claims to the opening's call.** -/
theorem last_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec Sg)
    (hfree : FreeSpec rt Sg) (hSg : Sg + 336 ≤ S) (hS2 : 352 ≤ S) (hE : Entry rt S σ0 a m0)
    (hStp : ∀ st, AllocStop st → Stp st) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c266 (Q266 rt S σ0 a m0) g st) ∨ Stp st) st := by
  refine Eventually.bind (to_c229 (Stp := Stp) hp hmal hSg hE hA) fun st h => h.elim (fun ⟨g, hA⟩ => ?_)
    fun h => .done _ (.inr h)
  refine Eventually.bind (to_c239 hp hcpy hSg hE hStp hA) fun st h => h.elim (fun ⟨g, hA⟩ => ?_)
    fun h => .done _ (.inr h)
  exact to_c266 hp hfree hSg hS2 hE hA

end

end

end ProverAsm.Whir.X64.PcsOpen
