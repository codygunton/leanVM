module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.RawVecAlloc
public import NativeRustcX64.Hasher.Bytes
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.X64.GotSlots
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOfClosure2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOfClosure2

namespace ProverAsm.Bus.X64.LayoutOf.Bytecode

open ProverAsm.Commit.X64 (toNat_sub_ofNat add_ofNat_sub wfro_of unm_of_kept)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutOfClosure2

set_option Elab.async false

@[expose] public section

/-- The entry: the frame (3 pushes, 32 bytes, the callee's return slot: 64 bytes), region 1 the
`Block` (RDI, 40 bytes), region 2 the count (RDX, 32 bytes), region 3 `malloc`'s GOT slot; the call
returns to directive 10. -/
def entry : Cut2 := Cut2.entryGot 64 [(5, 40), (3, 32)] ["malloc"] 10

/-- The callee-saved registers the closure does not touch. -/
def keep : List (Reg64 × Sym) := [.rbp, .r12, .r13].map fun r => (r, .var r.idx)

/-- The frame's words: the return address, the pushed R15, R14, RBX. -/
def frameWords : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 1⟩]

/-- After `malloc`: RAX its result (ghost 19); the call to `handle_alloc_error` returns to 75. -/
def post : Cut2 where
  i := 10
  rs := [(17, 72), (5, 40), (3, 32)]
  regs := ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.r15, .ptr 2 0), (.rax, .var 19)] :
    List (Reg64 × Sym)) ++ keep
  words := frameWords
  dirty := [(0, 0, 64)]
  ret := 75

/-- The block `malloc` handed out (region 3, born, base ghost 19); `do_reserve_and_handle` returns
to 27. -/
def blk : Cut2 where
  i := 12
  rs := [(17, 72), (5, 40), (3, 32), (19, 96)]
  regs := ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.r15, .ptr 2 0), (.rax, .ptr 3 0)] :
    List (Reg64 × Sym)) ++ keep
  words := frameWords
  dirty := [(0, 0, 64), (3, 0, 96)]
  born := [3]
  ret := 27

/-- After `do_reserve_and_handle`: the `Vec`'s capacity (ghost 20) and its new block (region 3,
born, base ghost 21, its first 512 bytes), which holds the old block's first 96: the separator and
the index's tag here, the count in `Ppost2` (a load does not carry over a call). -/
def post2 : Cut2 where
  i := 27
  rs := [(17, 72), (5, 40), (3, 32), (21, 512)]
  regs := ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.r15, .ptr 2 0)] :
    List (Reg64 × Sym)) ++ keep
  words := frameWords ++ [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .ptr 3 0⟩, ⟨0, 32, 8, .lit 3⟩,
    ⟨3, 0, 8, .lit 0⟩, ⟨3, 8, 8, .lit 4⟩, ⟨3, 32, 8, .lit 4⟩]
  dirty := [(0, 0, 64), (3, 0, 512)]
  born := [3]

sym_walk wEntry := run code (jumpTable code) [12] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [12] post.i post.S

sym_walk wBlk := run code (jumpTable code) [12] blk.i blk.S

sym_walk wPost2 := run code (jumpTable code) [12] post2.i post2.S


end

/-! ## The contract -/

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec
open ProverAsm.Statement (SpecOrAlloc AtAllocFailure allocFailureEntries)
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive stackRegion)

/-- `layout_of`'s closure `bytecode_block`. -/
def blockLabel : Label :=
  "_RNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout9layout_ofs0_0B7_"

section
variable [Host]

/-- `bytecode_block(count)`'s entry state, with `S` bytes of stack and the runtime at `σ`: the
`Block`'s 40 bytes at RDI, `log_bytecode` in RSI, the count's 32 bytes `cnt` at RDX (moved in),
neither the runtime's nor on the stack nor holding a byte of the runtime's GOT slots (`Regions`);
the return address not the runtime's. The GOT slot of `malloc` is `RtPre`'s (`GotSlots`,
`GotOffStack`). -/
def BlockPre (rt : Runtime) (S : Nat) (σ : RtState) (lb : Nat) (cnt : List UInt8)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧ (reg m .rsi).toNat = lb ∧ lb < 64 ∧
    cnt.length = 32 ∧ BytesAt m.dmem (reg m .rdx) cnt ∧ Mapped m.dmem (reg m .rdi) 40 ∧
    Mapped m.dmem (reg m .rdx) 32 ∧ Regions σ m S [(reg m .rdi, 40), (reg m .rdx, 32)] ∧
    m.df = false

/-- The coordinates `[Const(SEP_BYTECODE), Index, count, Public(3), .., Public(15)]` from `q`, 32
bytes each: a tag word, then the separator `4`, the count's bytes `cnt`, a public column's slot. -/
def BlockCoordsAt (d : DataMem) (q : BitVec 64) (cnt : List UInt8) : Prop :=
  UsizeAt d q 0 ∧ UsizeAt d (off q 8) 4 ∧ UsizeAt d (off q 32) 4 ∧ BytesAt d (off q 64) cnt ∧
    ∀ s < 13, UsizeAt d (off q (96 + 32 * s)) 5 ∧ UsizeAt d (off q (104 + 32 * s)) (3 + s)

/-- `bytecode_block(count)`'s return: memory changed only in the `Block`, the runtime's memory, the
stack and what was unmapped; the `Block` of 40 bytes at RDI holds its coordinates' `Vec` (capacity
`cap ≥ 16`, the block `q`, length `16`), `kappa = log_bytecode` and `rows = 2^log_bytecode`; the
`Vec`'s block, `32 · cap` bytes handed out during the call, is the one new live block; the hole is left
alone (`HoleKept`, decision 11). -/
def BlockPost (rt : Runtime) (S : Nat) (σ : RtState) (lb : Nat) (cnt : List UInt8)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ (σ' : RtState) (cap : Nat) (q : BitVec 64),
    RtPost rt S σ σ' (InRange a 40) m m' ∧ σ'.live = (q, 32 * cap) :: σ.live ∧
    Handed S σ σ' (fun _ ↦ False) m m' q (32 * cap) ∧
    UsizeAt m'.dmem a cap ∧ UsizeAt m'.dmem (off a 8) q.toNat ∧ UsizeAt m'.dmem (off a 16) 16 ∧
    16 ≤ cap ∧ 32 * cap < 2 ^ 63 ∧ q ≠ 0 ∧ q.toNat % 8 = 0 ∧
    UsizeAt m'.dmem (off a 24) lb ∧ UsizeAt m'.dmem (off a 32) (2 ^ lb) ∧ BlockCoordsAt m'.dmem q cnt ∧
    HoleKept m m'

/-- **`bytecode_block`'s contract**, with `S` bytes of stack: for every runtime state, `log_bytecode` and
count, from `BlockPre` the run returns with `BlockPost` or reaches an allocation failure's entry
(`SpecOrAlloc`: `malloc`'s or `do_reserve_and_handle`'s failure; no other stop, decision 14(c)). -/
def BlockSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ lb cnt, SpecOrAlloc (Kraken.label! blockLabel) (BlockPre rt S σ lb cnt) (BlockPost rt S σ lb cnt)

end

/-! ## The facts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The function's outer memory: the runtime's memory at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- **A leaf keeps the hole**: it writes only bytes of its cut's regions, which are data memory, when
each of its ranges fits in its region. -/
theorem hole_leaf {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 fsz Out H c P g st) (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hfit : lim.all (fun q => decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true) :
    HoleKept st.data st'.data :=
  HoleKept.of_sameOutside (hm.sameOutside_within hA.wf hw) fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    have hs : sizeAt c.toCut q.1 = sz := sizeAt_of (g := g) hb
    have hf := of_decide_eq_true (List.all_eq_true.mp hfit q hq)
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hA.wf.mapped _ _ _ hb i hi

/-- After `malloc` (each cut's fact also keeps the hole since the entry): the runtime at some `σ1`, and RAX (ghost 19) null with the live blocks as they
were, or the new live block of 96 bytes. -/
def Ppost (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ ((g 19 = 0 ∧ σ1.live = σ0.live) ∨
    (g 19 ≠ 0 ∧ σ1.live = (g 19, 96) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 19) 96))

/-- At `blk`: the new block of 96 bytes at ghost 19. -/
def Pblk (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ σ1.live = (g 19, 96) :: σ0.live ∧
    NewBlk σ0 m0 σ1 d (g 19) 96

/-- After `do_reserve_and_handle`: the `Vec`'s block of `32 · cap` bytes at ghost 21 (capacity ghost
20), the one new live block, the count `cnt` at its byte 64. -/
def Ppost2 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (cnt : List UInt8) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ2, RtAt rt σ0 m0 σ2 d ∧ σ2.live = (g 21, (g 20).toNat * 32) :: σ0.live ∧
    NewBlk σ0 m0 σ2 d (g 21) ((g 20).toNat * 32) ∧ 16 ≤ (g 20).toNat ∧
    (g 20).toNat * 32 < 2 ^ 63 ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
    BytesAt d.dmem (g 21 + BitVec.ofNat 64 64) cnt

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 (gotLabs ["malloc"])

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_5 : g0 m0 5 = reg m0 .rdi := by
  rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdi

theorem g0_3 : g0 m0 3 = reg m0 .rdx := by
  rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdx

theorem g0_18 : g0 m0 18 = gotAddr "malloc" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- The entry's regions: the frame, the `Block`, the count, the GOT slot. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 72) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 3 ∧ n = 32) ∨
      (r = 3 ∧ b = g 18 ∧ n = 8) := by
  have hr : (entry.envAt k g d).regions = [(g 17, 72), (g 5, 40), (g 3, 32), (g 18, 8)] := rfl
  rw [hr] at h
  rcases r with _ | _ | _ | _ | r <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- A byte the function owns at the entry: data memory, not the runtime's, not the outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a

/-- The stack's bounds at the entry. -/
theorem stack_facts {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- **The frame's bytes are the function's**: the 64 bytes below RSP and the return address. -/
theorem frame_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    Ent σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlo64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  have hai : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - S + i := by
    rw [toNat_add_ofNat _ _ (by omega), hlo]
  refine ⟨hpre.1.1.2.2 i hi, fun ho => ?_, fun ho => ?_⟩
  · by_cases hlt : i < S
    · exact hpre.1.2.2.2.1 _ (by unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; omega) ho
    · have := hpre.2.1 (i - S) (by omega)
      apply this
      have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i =
          off (rspOf m0) (i - S) := by
        apply BitVec.eq_of_toNat_eq
        rw [hai, off, toNat_add_ofNat _ _ (by omega)]
        omega
      rw [← he]; exact ho
  · rcases ho with ho | ho
    · exact absurd ho (by
        by_cases hlt : i < S
        · exact hpre.1.2.2.2.1 _ (by unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; omega)
        · intro ho'
          apply hpre.2.1 (i - S) (by omega)
          have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i =
              off (rspOf m0) (i - S) := by
            apply BitVec.eq_of_toNat_eq
            rw [hai, off, toNat_add_ofNat _ _ (by omega)]
            omega
          rw [← he]; exact ho')
    · unfold InRange at ho
      rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)] at ho
      omega

/-- **An argument's bytes are the function's**: data memory, none the runtime's, apart from the
stack. -/
theorem arg_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (hmap : Mapped m0.dmem b n)
    (hown : ∀ i < n, ¬σ0.own (off b i)) {i : Nat} (hi : i < n) :
    Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨hmap i hi, hown i hi, fun ho => ho.elim (hown i hi) fun ho => ?_⟩
  unfold InRange at ho
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [hlo] at hap
  have hb := toNat_add_ofNat b i (by omega)
  rw [BitVec.toNat_sub, hb, hlo] at ho
  omega

/-- The entry's regions, as the arguments and the loader give them: each does not wrap, is the
function's at the entry, and they are pairwise apart. -/
theorem entry_facts {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S) :
    let rs : List (BitVec 64 × Nat) := [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .rdi, 40),
      (reg m0 .rdx, 32), (gotAddr "malloc", 8)]
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlo64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨hrs, hpw⟩ := hpre.2.2.2.2.2.2.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons] at hrs hpw
  obtain ⟨⟨⟨hnwo, hapo⟩, hono, hgar⟩, ⟨⟨hnwc, hapc⟩, honc, hgac⟩⟩ := hrs
  obtain ⟨hgot, hgown⟩ := RtPre.gotAt hpre.1 (syms := ["malloc"]) (by decide)
    (areas := [(reg m0 .rdi, 40), (reg m0 .rdx, 32)]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hnwo, by decide, hgar⟩, ⟨hnwc, by decide, hgac⟩⟩)
  have hgm : ∀ j < 8, ¬σ0.own (off (gotAddr "malloc") j) := hgown "malloc" (by simp)
  obtain ⟨hbg, hnwg, hapg, hareas⟩ := hgot.1 "malloc" (by simp)
  have hgo := hareas (reg m0 .rdi, 40) (by simp)
  have hgc := hareas (reg m0 .rdx, 32) (by simp)
  unfold Apart at hapo hapc hapg hgo hgc hpw
  simp only at hgo hgc hpw
  unfold NoWrap at hnwo hnwc hnwg
  rw [hlo] at hapo hapc hapg
  refine ⟨?_, ?_⟩
  · simp only [rs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo64]; omega, fun i hi => frame_ent hpre hS ?_ ?_⟩,
      ⟨hnwo, fun i hi => arg_ent hpre hS hnwo (by unfold Apart; rw [hlo]; exact hapo)
        hpre.2.2.2.2.2.2.1 hono hi⟩,
      ⟨hnwc, fun i hi => arg_ent hpre hS hnwc (by unfold Apart; rw [hlo]; exact hapc)
        hpre.2.2.2.2.2.2.2.1 honc hi⟩,
      ⟨hnwg, fun i hi => arg_ent hpre hS hnwg (by unfold Apart; rw [hlo]; exact hapg)
        (fun j hj => GotAt.mapped hgot (by simp) j hj) hgm hi⟩⟩
    · rw [toNat_add_ofNat _ _ (by omega), hlo64]; omega
    · rw [toNat_add_ofNat _ _ (by omega), hlo64]; omega
  · simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, false_implies, implies_true, List.Pairwise.nil, and_true]
    omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h1, h2⟩ := entry_facts hpre hS
  have hr : (entry.envAt k (g0 m0) m0).regions = [(rspOf m0 - BitVec.ofNat 64 64, 72),
      (reg m0 .rdi, 40), (reg m0 .rdx, 32), (gotAddr "malloc", 8)] := by
    show [(g0 m0 17, 72), (g0 m0 5, 40), (g0 m0 3, 32), (g0 m0 18, 8)] = _
    rw [g0_17, g0_5, g0_3, g0_18]
  refine wfro_of (by rw [hr]; exact fun x hx => (h1 x hx).1)
    (by rw [hr]; exact fun x hx i hi => (h1 x hx).2 i hi |>.1) (by rw [hr]; exact h2)

/-- The entry's regions are the function's bytes at the entry, not wrapping. -/
theorem entry_region_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hS : 64 ≤ S) {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k (g0 m0) d).regions[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, -⟩ := entry_facts hpre hS
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
  rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [g0_17]; exact h1.1
  · rw [g0_5]; exact h1.2.1
  · rw [g0_3]; exact h1.2.2.1
  · rw [g0_18]; exact h1.2.2.2

/-- The scratch stack of a callee entered with RSP `64` bytes below the entry's, `Sr` bytes, is
outer memory. -/
theorem scratch_below {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hS : Sr + 64 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    {a : BitVec 64} (ha : scratch d Sr a) :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratch at ha
  rw [hd] at ha
  have h2 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr :=
    by rw [toNat_sub_ofNat (by omega), h2]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

theorem scratch_out {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hS : Sr + 64 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    {a : BitVec 64} (ha : scratch d Sr a) : Out σ0 S m0 a :=
  .inr (scratch_below hpre hS hd ha)

/-- **The call of `malloc`**: from the entry, through the GOT slot, `malloc`'s contract reaches the
cut after the call. -/
theorem entry_call (hp : Placed code k) (hmal : MallocSpec rt Sr) (hS : Sr + 64 ≤ S) {lb : Nat}
    {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hA : At2 k m0 64 (Out σ0 S m0) NoH entry (fun _ _ => True) (g0 m0) ⟨m0, Host.addrOf k⟩) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 64 (Out σ0 S m0) NoH post (Ppost rt σ0 m0) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := g0 m0 17) (n := 72) rfl, g0_17]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 : SameOutside m0.dmem st1.data.dmem (InLim (entry.envAt k (g0 m0) m0) [(0, 0, 64)]) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  have hlim : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 64)] a → Ent σ0 S m0 a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    obtain ⟨hnw, hent⟩ := entry_region_ent (k := k) hpre (by omega) hb
    have hsz : sz = 72 := by
      rcases entry_regions hb with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp_all
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hent i hi
  have h64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  have hscr : ∀ a, scratchRet st1.data Sr a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hrsp] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - 64 - Sr := by rw [toNat_sub_ofNat (by omega), h64]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  -- the walk writes the frame, on the stack, which holds no byte of the runtime's GOT slots
  have hfr : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 64)] a → scratchRet m0 S a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    rcases entry_regions hb with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try cases h
    rw [g0_17, h64] at h1 h2
    unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  have hPc : RtPre rt Sr σ0 st1.data :=
    ⟨⟨by rw [hrsp, toNat_sub_ofNat (by omega)]; omega, by rw [hrsp, toNat_sub_ofNat (by omega)]; omega,
      fun i hi => by
        have := hk1 _ (hpre.1.1.2.2 (S - 64 - Sr + i) (by omega))
        have he : rspOf m0 - 64#64 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
            rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - Sr + i) := by
          bv_omega
        rw [hrsp, he]
        exact this⟩,
      rt.inv_frame σ0 _ _ hpre.1.2.1 fun a ha => hso1 a fun h => (hlim a h).2.1 ha,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hpre.1.2.2.1 hk1,
      fun a ha ho => hpre.1.2.2.2.1 a (hscr a ha) ho,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.1.2.2.2.2.1 hso1
        fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (hfr _ h),
      fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (hscr _ h)⟩
  have hdf1 : st1.data.df = false := hm.df.trans hpre.2.2.2.2.2.2.2.2.2
  have hpos : 0 < (reg st1.data .rdi).toNat := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 96) rfl]; show 0 < 96; decide
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, hpos, hdf1⟩ rfl (σ := []) (res := [(.rax, 19)])
    (resM := []) (p := 3) (lim := [(0, 0, 64)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  refine ⟨CallEff.of_rtpost hpost hk1 (fun a h => .inl (.inl h))
      (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 3),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 19)] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ?_⟩
  · have he := (entry_region_ent (k := k) hpre (by omega) hr).2 i hi
    rcases h with h | h | h
    · exact he.2.1 h
    · exact he.2.2 (scratch_out hpre hS hrsp h)
    · exact h
  · have h19 : gC [] [(.rax, 19)] [] (entry.envAt k (g0 m0) m0) st2.data 19 = reg st2.data .rax := rfl
    refine ⟨hdf2, (hole_leaf hA hm (lim := [(0, 0, 64)]) (by decide +kernel) (by decide +kernel)).trans
      hal.2.2, σ1, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_⟩
    · rcases hpost.2.2.2.2.1 a h with h | h | h
      · exact .inl h
      · exact .inr (unm_of_kept hk1 h)
      · exact h.elim
    · rw [h19]
      rcases hal.2.1 with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
      · exact .inl ⟨h0, hl⟩
      · have hrdi : (reg st1.data .rdi).toNat = 96 := by
          rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 96) rfl]; rfl
        rw [hrdi] at hl hH
        refine .inr ⟨h0, hl, hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim

/-- **The fixed regions are the function's**: the frame, the `Block` and the count, at the ghosts
the entry fixed. -/
theorem fixed_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {g : Nat → BitVec 64} (hf : Fixed m0 64 g) {b : BitVec 64} {n : Nat}
    (h : (b, n) = (g 17, 72) ∨ (b, n) = (g 5, 40) ∨ (b, n) = (g 3, 32)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, -⟩ := entry_facts hpre hS
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hf.base]; bv_omega
  have h5 : g 5 = reg m0 .rdi := hf.regs .rdi
  have h3 : g 3 = reg m0 .rdx := hf.regs .rdx
  rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · rw [h17]; exact h1.1
  · rw [h5]; exact h1.2.1
  · rw [h3]; exact h1.2.2.1

omit [Host] in
/-- A block of bytes each the runtime's at the entry or not data memory then is apart from a range
of bytes that were data memory at the entry and not the runtime's. -/
theorem apart_of_mine {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hb : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    (hn2 : 0 < n2) (he : ∀ i < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have hE := he j hj
  rw [← hj'] at hE
  rcases hb i hi with h | h
  · exact hE.2 h
  · have := hE.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Host] in
/-- A block of bytes each the runtime's at the entry or not data memory then is apart from a range
of the function's bytes. -/
theorem apart_of_ent {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hb : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    (hn2 : 0 < n2) (he : ∀ i < n2, Ent σ0 S m0 (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 :=
  apart_of_mine hn hb hn2 fun i hi => ⟨(he i hi).1, (he i hi).2.1⟩

/-- **After `malloc`**: a null result ends at `handle_alloc_error`, a stop entry; a block is the cut
`blk`, the block its born region 3. -/
theorem post_step (hp : Placed code k) {lb : Nat} {cnt : List UInt8}
    (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ0 S m0) NoH post (Ppost rt σ0 m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => (∃ g', At2 k m0 64 (Out σ0 S m0) NoH blk (Pblk rt σ0 m0) g' st') ∨ AtAllocFailure st')
      st := by
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (hpc.call_stop fun st h => ⟨_, by simp [allocFailureEntries], h⟩))
  · intro st' ⟨hm, hc, hpc⟩
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hg : gOf [] (post.envAt k g st.data) = g := rfl
    obtain ⟨hdf, hh, σ1, hrt, hcase⟩ := hA.p
    have h19 : g 19 ≠ 0 := by
      intro h0
      have hc1 : (SBool.cmp CmpOp.eq Width.W64 (.bin BinOp.and Width.W64 (.var 19) (.var 19))
        (.lit 0)).eval (post.envAt k g st.data) = false := hc.1
      have hv : (post.envAt k g st.data).vars 19 = g 19 := rfl
      simp only [SBool.eval, Sym.eval, hv, h0, BinOp.apply, CmpOp.apply] at hc1
      revert hc1
      decide
    obtain ⟨-, hl, hnb⟩ := hcase.resolve_left fun h => h19 h.1
    have hnb' := hnb.of_eq hsame
    refine .done _ (.inl ⟨_, hA.next (B := blk) hm hpc (σ := []) (p := 3) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := post.dirty) (fun _ _ => rfl) (by decide +kernel)
        (h.elim (fun h => by rw [List.append_nil] at h; exact h) False.elim))) ?_⟩)
    · rw [hg]
      refine fresh2_new (by decide) (by decide) (b := g 19) (n := 96) rfl hnb'.1 hnb'.2.1
        (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
      · have hr2 : r2 < 3 := by
          have := regions_lt (B := blk.toCut) hb2
          have : blk.rs.length = 4 := rfl
          omega
        have hb2' : (b2, n2) = (g 17, 72) ∨ (b2, n2) = (g 5, 40) ∨ (b2, n2) = (g 3, 32) := by
          rcases r2 with _ | _ | _ | r2
          iterate 3 · simp [blk, Cut.regions] at hb2; simp [hb2]
          omega
        obtain ⟨hnw2, he2⟩ := fixed_ent hpre hS hA.fixed hb2'
        have hn2 : 0 < n2 := by rcases hb2' with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
        exact apart_of_ent (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
      · rcases (hnb'.2.2 i hi).1 with h | h
        · exact .inl (.inl h)
        · exact .inr (Option.isNone_iff_eq_none.mp h)
    · rw [hg]
      exact ⟨hm.df.trans hdf, hh.trans fun p _ hn => by rw [hsame]; exact hn, σ1, hrt.of_eq hsame, hl, hnb'⟩

/-- The runtime owns none of the function's bytes. -/
theorem RtAt.not_own {σ : RtState} {d : MachineData} (h : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (he : Ent σ0 S m0 a) : ¬σ.own a := fun ho => by
  rcases h.2.2 a ho with h | h
  · exact he.2.1 h
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- The stack below the frame is data memory at the entry, not the runtime's. -/
theorem below_ok {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {a : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hpre.1.1.2.2 i hi, hpre.1.2.2.2.1 _ ?_⟩
  unfold scratchRet
  rw [inRange_iff (by omega), hlo]
  rw [toNat_add_ofNat _ _ (by omega), hlo] at h ⊢
  omega

/-- The stack's bytes at the entry, the return address's among them, are data memory and not the
runtime's. -/
theorem stack_mine {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) {a : BitVec 64}
    (h : scratchRet m0 S a) : (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, hpre.1.2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by rw [hlo]; omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [hlo]; omega) (by rw [hlo]; omega)
  exact hpre.1.1.2.2 i hi

/-- The frame's bytes, from 64 below RSP to the return address, are on the stack. -/
theorem frame_scr {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

omit [Host] in
/-- A byte the runtime owned at the entry or that was not data memory then is not one that was data
memory and not the runtime's. -/
theorem not_mine {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) (hm : (m0.dmem.get? a).isSome)
    (ho : ¬σ0.own a) : False := by
  rcases h with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **A callee's runtime precondition**, entered 64 bytes below the entry's RSP with `Sr` bytes. -/
theorem callee_rtPre {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hS : Sr + 64 ≤ S) {σ : RtState} {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    (hk : Kept m0.dmem d.dmem) (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  have hcs : ∀ {a : BitVec 64}, scratchRet d Sr a → scratchRet m0 S a := fun {a} ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - 64 - Sr := by rw [toNat_sub_ofNat (by omega), h64]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  refine ⟨⟨by rw [hd, h64]; omega, by rw [hd, h64]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun a ha ho => ?_, hrt.2.1.2, fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (hcs h)⟩
  · have := hk _ (hpre.1.1.2.2 (S - 64 - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - Sr + i) =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      rw [hd]; bv_omega
    rwa [he] at this
  · obtain ⟨hm, hn⟩ := stack_mine hpre (hcs ha)
    exact not_mine (hrt.2.2 a ho) hm hn

/-- `blk`'s regions: the frame, the `Block`, the count, the block `malloc` handed out. -/
theorem blk_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (blk.envAt k g d).regions[r]? = some (b, n)) :
    (b = g 17 ∧ n = 72) ∨ (b = g 5 ∧ n = 40) ∨ (b = g 3 ∧ n = 32) ∨ (b = g 19 ∧ n = 96) := by
  have hr : (blk.envAt k g d).regions = [(g 17, 72), (g 5, 40), (g 3, 32), (g 19, 96)] := rfl
  rw [hr] at h
  rcases r with _ | _ | _ | _ | r <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- **The count copied to the block**: a leaf that writes bytes `64` to `96` of region 3 with the
words of region 2 (`vmovups`), which hold `cnt`. -/
theorem cnt_copied {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {b b2 : BitVec 64}
    {n : Nat} (hb : E.regions[3]? = some (b, n)) (hn : 96 ≤ n) (hb2 : E.regions[2]? = some (b2, 32))
    (hw : ∀ i < 32, findWrite 3 (64 + i) Sy.mem = some (.load 2 (8 * (i / 8)) 8, i % 8))
    {cnt : List UInt8} (hlen : cnt.length = 32) (hc : BytesAt E.mem0 b2 cnt) :
    BytesAt d.dmem (b + BitVec.ofNat 64 64) cnt := by
  intro i hi
  have hi' : i < 32 := hlen ▸ hi
  rw [addr_add, hm.mem 3 b n hb (64 + i) (by omega)]
  unfold memByte
  rw [hw i hi']
  show some (byteOf (E.load 2 (8 * (i / 8)) 8) (i % 8)) = _
  rw [byteOf_load (Nat.mod_lt _ (by decide)) (Nat.le_refl _), Env.base_eq hb2,
    show 8 * (i / 8) + i % 8 = i by omega, hc i hi]
  rfl

/-- **The call of `do_reserve_and_handle`**: from `blk`, the `Vec` of `3` coordinates in the block grows by
`13` (`ReserveSpecFor`) to the cut `post2`, its new block born, or the run reaches a stop entry. -/
theorem blk_step (hp : Placed code k) (hres : ReserveSpecForAlloc coreReserveSym 32 8 true rt Sr)
    (hS : Sr + 64 ≤ S) {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ0 S m0) NoH blk (Pblk rt σ0 m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => (∃ g', At2 k m0 64 (Out σ0 S m0) NoH post2 (Ppost2 rt σ0 m0 cnt) g' st') ∨
        AtAllocFailure st')
      st := by
  have hS64 : 64 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨hdf, hh, σ1, hrt, hlive1, hnb⟩ := hA.p
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; bv_omega
  have hg17 : (g 17).toNat = (rspOf m0).toNat - 64 := by rw [h17, h64]
  have hnw3 : NoWrap (g 19) 96 := hnb.2.1
  have hblk0 : ∀ i < 96, σ0.own (g 19 + BitVec.ofNat 64 i) ∨ Unm m0 (g 19 + BitVec.ofNat 64 i) :=
    fun i hi => (hnb.2.2 i hi).1
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) wBlk ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _hc, hpc⟩ => ?_, trivial⟩
  have hb0 : (blk.envAt k g st.data).regions[0]? = some (g 17, 72) := rfl
  have hb3 : (blk.envAt k g st.data).regions[3]? = some (g 19, 96) := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hlenc : cnt.length = 32 := hpre.2.2.2.2.1
  -- the count is as at the entry: its region is not dirty
  have hcnt : BytesAt st.data.dmem (g 3) cnt := by
    have hb2 : (blk.envAt k g st.data).regions[2]? = some (g 3, 32) := rfl
    obtain ⟨-, he⟩ := fixed_ent hpre hS64 hA.fixed (b := g 3) (n := 32) (.inr (.inr rfl))
    have hc := hpre.2.2.2.2.2.1
    have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
    rw [← h3] at hc
    intro i hi
    have hi' : i < 32 := hlenc ▸ hi
    rw [← hc i hi]
    refine hA.frame _ fun h => ?_
    have hr := range_of_addr (hA.wf.noWrap 2 _ _ hb2) hi'
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · have hq' : q ∈ [(0, 0, 64), (3, 0, 96)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl <;> dsimp only at hb h1 h2
      · have := hA.wf.disjointOf 2 0 _ _ _ _ (by intro h; cases h) (by decide) hb2 hb
        rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        omega
      · have := hA.wf.disjointOf 2 3 _ _ _ _ (by intro h; cases h) (by decide) hb2 hb
        rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        omega
    · exact h
    · exact (he i hi').2.2 h
    · exact not_mine (.inr h) (he i hi').1 (he i hi').2.1
  have hcopy : BytesAt st1.data.dmem (g 19 + BitVec.ofNat 64 64) cnt :=
    cnt_copied hm hb3 (Nat.le_refl _) rfl (by decide +kernel) hlenc hcnt
  have hso1 : SameOutside st.data.dmem st1.data.dmem
      (InLim (blk.envAt k g st.data) [(0, 0, 64), (3, 0, 96)]) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  -- a byte the leaf writes: the frame's 64 bytes, or the block
  have hlim : ∀ a, InLim (blk.envAt k g st.data) [(0, 0, 64), (3, 0, 96)] a →
      ((rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
        ∃ i < 96, a = g 19 + BitVec.ofNat 64 i := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at hb h1 h2
    · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨by omega, by omega⟩
    · rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (addr_of_range (by omega) (by omega))
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data := by
    refine hrt.frame hso1 hk1 (fun a ha => ?_) fun l hl i hi ha => ?_
    · rcases hlim a ha with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
      · exact RtAt.not_own hrt (frame_ent hpre hS64 (by omega) (by omega))
      · exact (hnb.2.2 i hi).2
    · rcases hlim _ ha with ⟨h1, h2⟩ | ⟨j, hj, he⟩
      · exact hpre.1.2.2.2.2.2 l hl i hi (frame_scr hpre hS64 (by omega) (by omega))
      · have hga := hrt.2.1.2.2.1 (g 19, 96) (by rw [hlive1]; exact List.mem_cons_self)
        exact hga l hl i hi (by rw [he, inRange_iff hnw3]; exact range_of_addr hnw3 hj)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (blk.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, h17]; exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 16 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 16) rfl]; exact eval_ptr hb0 16
  have hrdin : (g 17 + BitVec.ofNat 64 16).toNat = (rspOf m0).toNat - 48 := by
    rw [toNat_add_ofNat _ _ (by omega), hg17]; omega
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 3 := hm.regs .rsi (.lit 3) rfl
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 13 := hm.regs .rdx (.lit 13) rfl
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 8 := hm.regs .rcx (.lit 8) rfl
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 32 := hm.regs .r8 (.lit 32) rfl
  -- the `Vec` in the frame: capacity `3`, the block
  have w16 : UsizeAt st1.data.dmem (g 17 + BitVec.ofNat 64 16) 3 :=
    usizeAt_of_bytes (word_at hm hb0 (off := 16) (v := .lit 3) (by decide) (by decide +kernel))
  have e30 : (Sym.ptr 3 0).eval (blk.envAt k g st.data) = g 19 := by
    show (blk.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb3]; exact BitVec.add_zero _
  have w24 := usizeAt_of_bytes (word_at hm hb0 (off := 24) (v := .ptr 3 0) (by decide) (by decide +kernel))
  rw [e30] at w24
  have hblk : VecHdr.block ⟨BitVec.ofNat 64 3, g 19⟩ 32 = [(g 19, 96)] := rfl
  have hapS : ∀ {q : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, scratchRet m0 S (q + BitVec.ofNat 64 i)) →
      Apart (g 19) 96 q n :=
    fun hn hq => apart_of_mine (by decide) hblk0 hn fun i hi => stack_mine hpre (hq i hi)
  have hPre : ReservePreFor 32 8 true rt Sr σ1 ⟨BitVec.ofNat 64 3, g 19⟩ st1.data := by
    refine ⟨hm.df.trans hdf, callee_rtPre hpre hS hrsp hk0 hrt1, ⟨?_, ?_⟩, ?_, ?_,
      fun _ => ⟨by rw [hrcx]; rfl, by rw [hr8]; rfl⟩, ?_, ?_, ?_⟩
    · show WordAt st1.data.dmem (reg st1.data .rdi) 8 (BitVec.ofNat 64 3).toNat
      rw [hrdi]; exact wordAt_of_usizeAt w16
    · show WordAt st1.data.dmem (reg st1.data .rdi + 8#64) 8 (g 19).toNat
      rw [hrdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact wordAt_of_usizeAt w24
    · show (reg st1.data .rsi).toNat ≤ (BitVec.ofNat 64 3).toNat
      rw [hrsi]
    · show BlocksLive σ1 st1.data.dmem (VecHdr.block ⟨BitVec.ofNat 64 3, g 19⟩ 32)
      rw [hblk]
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨by rw [hlive1]; exact List.mem_cons_self, (hnb.kept hk1).1, hnw3⟩
    · show ProverAsm.Statement.TranscriptTier.Disjoint ((reg st1.data .rdi, 16) ::
        stackRegion st1.data Sr :: VecHdr.block ⟨BitVec.ofNat 64 3, g 19⟩ 32)
      rw [hblk, hrdi]
      unfold stackRegion
      rw [hrsp]
      have e1 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat =
          (rspOf m0).toNat - 64 - Sr := by
        rw [toNat_sub_ofNat (by rw [h64]; omega), h64]
      have aR : Apart (g 19) 96 (g 17 + BitVec.ofNat 64 16) 16 := hapS (by decide) fun i hi =>
        frame_scr hpre hS64 (by rw [toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]; omega)
          (by rw [toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]; omega)
      have aSt : Apart (g 19) 96 (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr) (Sr + 8) :=
        hapS (by omega) fun i hi => by
          unfold scratchRet
          rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
            toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
          omega
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · unfold NoWrap; rw [hrdin]; omega
        · unfold NoWrap; rw [e1]; omega
        · exact hnw3
      · refine List.Pairwise.cons (fun r hr => ?_)
          (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · unfold Apart; dsimp only; rw [hrdin, e1]; omega
          · unfold Apart at aR ⊢; dsimp only at aR ⊢; omega
        · rw [List.mem_singleton] at hr
          subst hr
          unfold Apart at aSt ⊢; dsimp only at aSt ⊢; omega
    · rintro x ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      dsimp only at hin
      rw [hrdi, inRange_iff (by rw [hrdin]; omega), hrdin] at hin
      exact RtAt.not_own hrt1 (frame_ent hpre hS64 (by omega) (by omega))
    · intro l hl i hi hin
      rw [hrdi, inRange_iff (by rw [hrdin]; omega), hrdin] at hin
      exact hpre.1.2.2.2.2.2 l hl i hi (frame_scr hpre hS64 (by omega) (by omega))
  have hPreA : ReservePreForAlloc 32 8 true rt Sr σ1 ⟨BitVec.ofNat 64 3, g 19⟩ st1.data := by
    refine ⟨hPre, ?_⟩
    show max ((reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat)
      (max (2 * (BitVec.ofNat 64 3).toNat) (minCap 32)) * 32 + 8 ≤ 2 ^ 63
    rw [hrsi, hrdx]
    decide +kernel
  refine Eventually.mono (At2.callS hA hm hpc (hres σ1 ⟨BitVec.ofNat 64 3, g 19⟩) hPreA rfl
    (σ := []) (res := []) (resM := [(0, 16, 20), (0, 24, 21)]) (p := 3)
    (lim := [(0, 0, 64), (3, 0, 96)]) (clim := [(0, 16, 32), (3, 0, 96)]) (cp := [(3, 3, 96)])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => h.elim (fun h => .inl ⟨_, h⟩) .inr
  intro st2 ⟨σ', h', hpost, hraw, hroom, hcap', hp8', hbl', hby, hlive, hmv, hno, _, hhole2, hdf2⟩
  rw [hrdi] at hraw hno hpost
  rw [hblk] at hpost hlive hmv
  rw [hrsi, hrdx] at hroom
  rw [hrsi] at hby
  dsimp only at hby
  simp only [show (BitVec.ofNat 64 3).toNat = 3 from rfl, show (BitVec.ofNat 64 13).toNat = 13 from rfl]
    at hroom hby
  have hcap0' : h'.cap ≠ 0 := fun h => by rw [h] at hroom; simp at hroom
  have hblk' : h'.block 32 = [(h'.ptr, 32 * h'.cap.toNat)] := by
    unfold VecHdr.block
    exact ite_eq_right hcap0'
  rw [hblk'] at hbl' hlive hmv
  have hlive' : σ'.live = (h'.ptr, 32 * h'.cap.toNat) :: σ0.live := by
    rw [hlive, hlive1]
    show _ :: ((g 19, 96) :: σ0.live).erase (g 19, 96) = _
    rw [List.erase_cons_head]
  have hmem' : (h'.ptr, 32 * h'.cap.toNat) ∈ σ'.live := (hbl' _ (List.mem_singleton_self _)).1
  have hp0' : h'.ptr ≠ 0 := (hpost.2.2.1.2.2 _ hmem').2.2.1
  have hH : Handed Sr σ1 σ' (ProverAsm.Statement.TranscriptTier.InRegions [(g 19, 96)])
      st1.data st2.data h'.ptr (32 * h'.cap.toNat) := by
    rcases hmv with he | hH
    · have := congrArg (fun l => l.head?.map Prod.snd) he
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at this
      omega
    · exact hH _ (List.mem_singleton_self _)
  -- the new block's bytes: the runtime's or not data memory at the entry, not the runtime's now
  have hnew : ∀ i < 32 * h'.cap.toNat, (σ0.own (h'.ptr + BitVec.ofNat 64 i) ∨
      Unm m0 (h'.ptr + BitVec.ofNat 64 i)) ∧ ¬σ'.own (h'.ptr + BitVec.ofNat 64 i) := fun i hi => by
    refine ⟨?_, (hH.2.2 i hi).2.1⟩
    rcases (hH.2.2 i hi).1 with h | h | ⟨r, hr, h⟩
    · exact hrt.2.2 _ h
    · exact .inr (unm_of_kept hk0 h)
    · rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨j, hj, he⟩ := addr_of_range ((inRange_iff hnw3).mp h).1 ((inRange_iff hnw3).mp h).2
      rw [he]; exact hblk0 j hj
  have hc' : UsizeAt st2.data.dmem (g 17 + BitVec.ofNat 64 16) h'.cap.toNat :=
    usizeAt_of_wordAt hraw.1 h'.cap.isLt
  have hp' : UsizeAt st2.data.dmem (g 17 + BitVec.ofNat 64 24) h'.ptr.toNat := by
    have := usizeAt_of_wordAt hraw.2 h'.ptr.isLt
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at this
  have hw20 : gC [] [] [(0, 16, 20), (0, 24, 21)] (blk.envAt k g st.data) st2.data 20 =
      BitVec.ofNat 64 h'.cap.toNat := by
    show word st2.data.dmem ((blk.envAt k g st.data).base 0 + BitVec.ofNat 64 16) = _
    rw [Env.base_eq hb0]; exact word_of_usizeAt hc'
  have hw21 : gC [] [] [(0, 16, 20), (0, 24, 21)] (blk.envAt k g st.data) st2.data 21 = h'.ptr := by
    show word st2.data.dmem ((blk.envAt k g st.data).base 0 + BitVec.ofNat 64 24) = _
    rw [Env.base_eq hb0, word_of_usizeAt hp']; simp
  have h20n : (BitVec.ofNat 64 h'.cap.toNat).toNat = h'.cap.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h'.cap.isLt]
  have hnwN : NoWrap h'.ptr (32 * h'.cap.toNat) := hH.2.1
  refine ⟨CallEff.of_rtpost_in hpost hk0 (fun a h => (hrt.2.2 a h).imp_left .inl)
      (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => ?_)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    fun c hc j hj => ?_, fresh2_new rfl (by decide) rfl (fun i hi => ?_) ?_ (fun r2 b2 n2 hne hb2 _ => ?_)
      (fun i hi => ?_),
    (fun q hq => by cases hq), (fun q hq => by cases hq), fun a h => ?_, ?_⟩
  · -- the callee's gift: the `Vec` in the frame and the old block
    rcases h with h | ⟨r, hr, h⟩
    · rw [inRange_iff (by rw [hrdin]; omega), hrdin] at h
      exact ⟨(0, 16, 32), by simp, g 17, 72, hb0, by dsimp only; omega, by dsimp only; omega⟩
    · rw [List.mem_singleton] at hr
      subst hr
      dsimp only at h
      rw [inRange_iff hnw3] at h
      exact ⟨(3, 0, 96), by simp, g 19, 96, hb3, by dsimp only; omega, by dsimp only; omega⟩
  · -- the callee's footprint misses `blk`'s regions
    rcases blk_regions hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_right
    · rcases h with h | h
      · exact (hnb.2.2 i hi).2 h
      · obtain ⟨hm', ho⟩ := below_ok hpre hS64 (scratch_below hpre hS hrsp h)
        exact not_mine (hblk0 i hi) hm' ho
    · obtain ⟨-, he⟩ := fixed_ent hpre hS64 hA.fixed (.inl rfl)
      rcases h with h | h
      · exact RtAt.not_own hrt (he i hi) h
      · exact (he i hi).2.2 (scratch_out hpre hS hrsp h)
    · obtain ⟨-, he⟩ := fixed_ent hpre hS64 hA.fixed (.inr (.inl rfl))
      rcases h with h | h
      · exact RtAt.not_own hrt (he i hi) h
      · exact (he i hi).2.2 (scratch_out hpre hS hrsp h)
    · obtain ⟨-, he⟩ := fixed_ent hpre hS64 hA.fixed (.inr (.inr rfl))
      rcases h with h | h
      · exact RtAt.not_own hrt (he i hi) h
      · exact (he i hi).2.2 (scratch_out hpre hS hrsp h)
  · -- the new block holds the old block's 96 bytes
    rw [List.mem_singleton] at hc
    subst hc
    dsimp only at hj ⊢
    rw [Env.base_eq (env := post2.envAt k (gC [] [] [(0, 16, 20), (0, 24, 21)] (blk.envAt k g st.data)
      st2.data) st2.data) (b := gC [] [] [(0, 16, 20), (0, 24, 21)] (blk.envAt k g st.data) st2.data 21)
      (n := 512) rfl, hw21, Env.base_eq hb3]
    rw [hby j (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hnb.kept hk1).1 j hj)
    rw [hy]; rfl
  · rw [hw21]; exact (hbl' _ (List.mem_singleton_self _)).2.1 i (by omega)
  · rw [hw21]; unfold NoWrap at hnwN ⊢; omega
  · -- the new block is apart from the frame, the `Block` and the count
    have hr2 : r2 < 3 := by
      have := regions_lt (B := post2.toCut) hb2
      have : post2.rs.length = 4 := rfl
      omega
    have hb2' : (b2, n2) = (g 17, 72) ∨ (b2, n2) = (g 5, 40) ∨ (b2, n2) = (g 3, 32) := by
      rcases r2 with _ | _ | _ | r2
      iterate 3
        · simp [post2, Cut.regions] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          simp
          rfl
      omega
    obtain ⟨-, he2⟩ := fixed_ent hpre hS64 hA.fixed hb2'
    have hn2 : 0 < n2 := by rcases hb2' with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
    rw [hw21]
    exact apart_of_ent (by decide) (fun i hi => (hnew i (by omega)).1) hn2 he2
  · rw [hw21]
    rcases (hnew i (by omega)).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
  · -- the frame's dirty bytes stay dirty; the old block's are outer memory or were not data memory
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
    · have hq' : q ∈ [(0, 0, 64), (3, 0, 96), (0, 0, 64), (3, 0, 96), (0, 16, 32), (3, 0, 96)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hb h1 h2
      all_goals first
        | (rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
           obtain ⟨rfl, rfl⟩ := hb
           exact .inl ⟨(0, 0, 64), List.mem_cons_self, g 17, 72, rfl, by dsimp only; omega,
             by dsimp only; omega⟩)
        | (rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
           obtain ⟨rfl, rfl⟩ := hb
           obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 19) (n := 96) (by omega) (by omega)
           exact (hblk0 i hi).elim (fun h => .inr (.inr (.inl (.inl h)))) fun h => .inr (.inr (.inr h)))
    · exact h.elim
  · -- after the call
    refine ⟨hdf2, (hh.trans (hole_leaf hA hm (lim := [(0, 0, 64), (3, 0, 96)]) (by decide +kernel)
      (by decide +kernel))).trans hhole2, σ',
      ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hpost.2.2.2.2.1 a h with h' | h' | h' | ⟨r, hr, h'⟩
      · exact hrt.2.2 a h'
      · exact .inr (unm_of_kept hk0 h')
      · exact absurd h (hno a ⟨_, List.mem_singleton_self _, h'⟩)
      · rw [List.mem_singleton] at hr
        subst hr
        obtain ⟨j, hj, rfl⟩ := addr_of_range ((inRange_iff hnw3).mp h').1 ((inRange_iff hnw3).mp h').2
        exact hblk0 j hj
    · rw [hw20, hw21, h20n, hlive', Nat.mul_comm]
    · rw [hw20, hw21, h20n, Nat.mul_comm]
      exact ⟨(hbl' _ (List.mem_singleton_self _)).2.1, hnwN, hnew⟩
    · rw [hw20, h20n]; omega
    · rw [hw20, h20n]; omega
    · rw [hw21]; exact hp0'
    · rw [hw21]; exact hp8'
    · rw [hw21]
      intro i hi
      rw [addr_add, hby (64 + i) (by simp [NativeRustcX64.bytesOf]; omega)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [← addr_add, hcopy i hi]
      rfl

/-! ## The return -/

omit [Host] in
/-- `1 << κ` for each shift below `64`. -/
theorem shl_one_table : ∀ κ : Fin 64,
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 κ.val) = BitVec.ofNat 64 (2 ^ κ.val) := by
  decide +kernel

omit [Host] in
/-- `1 << x` is `2 ^ x` for a shift below `64`. -/
theorem shl_one_toNat {x : BitVec 64} (h : x.toNat < 64) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) x).toNat = 2 ^ x.toNat := by
  obtain ⟨κ, rfl⟩ : ∃ κ : Fin 64, x = BitVec.ofNat 64 κ.val := ⟨⟨x.toNat, h⟩, by simp⟩
  have hκ := κ.isLt
  rw [shl_one_table κ, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := κ.val) (by omega),
    Nat.mod_eq_of_lt (a := 2 ^ κ.val) (Nat.pow_lt_pow_right (by decide) (by omega))]

/-- A `usize` a cut knows and a leaf did not overwrite. -/
theorem usize_kept {env : Env} {Sc Sy : SState} {d m : MachineData}
    (hc : Match env Sc d) (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n) (hw : (⟨r, off, 8, v⟩ : Write) ∈ Sc.known)
    (hn : ∀ t < 8, findWrite r (off + t) Sy.mem = none) :
    UsizeAt m.dmem (b + BitVec.ofNat 64 off) (v.eval env).toNat :=
  usizeAt_of_bytes fun t ht => by
    rw [addr_add, hm.mem r b n hb (off + t) (by omega)]
    unfold memByte
    rw [hn t ht]
    have := hc.known _ hw t ht
    rw [Env.base_eq hb] at this
    exact this

/-- Bytes a leaf did not overwrite: bytes `64` to `96` of region 3. -/
theorem bytes_kept {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {b : BitVec 64}
    {n : Nat} (hb : E.regions[3]? = some (b, n)) (hn : 96 ≤ n)
    (hw : ∀ i < 32, findWrite 3 (64 + i) Sy.mem = none) {cnt : List UInt8} (hlen : cnt.length = 32)
    (hc : BytesAt E.mem0 (b + BitVec.ofNat 64 64) cnt) : BytesAt d.dmem (b + BitVec.ofNat 64 64) cnt := by
  intro i hi
  have hi' : i < 32 := hlen ▸ hi
  rw [addr_add, hm.mem 3 b n hb (64 + i) (by omega)]
  unfold memByte
  rw [hw i hi']
  have := hc i hi
  rw [addr_add] at this
  exact this

/-- The coordinates `Public(3)` to `Public(15)` a leaf writes from byte `96` of region 3. -/
theorem coords_of {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {b : BitVec 64}
    (hb : E.regions[3]? = some (b, 512))
    (hw : ∀ s < 13, ∀ t < 8, findWrite 3 (96 + 32 * s + t) Sy.mem = some (.lit 5, t) ∧
      findWrite 3 (104 + 32 * s + t) Sy.mem = some (.lit (3 + s), t)) :
    ∀ s < 13, UsizeAt d.dmem (off b (96 + 32 * s)) 5 ∧ UsizeAt d.dmem (off b (104 + 32 * s)) (3 + s) := by
  intro s hs
  have h1 := usizeAt_of_bytes
    (word_at hm hb (off := 96 + 32 * s) (v := .lit 5) (by omega) fun t ht => (hw s hs t ht).1)
  have h2 := usizeAt_of_bytes
    (word_at hm hb (off := 104 + 32 * s) (v := .lit (3 + s)) (by omega) fun t ht => (hw s hs t ht).2)
  have e : ((Sym.lit (3 + s)).eval E).toNat = 3 + s := by
    show (BitVec.ofNat 64 (3 + s)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e] at h2
  exact ⟨h1, h2⟩

/-- **The return**: from `post2`, the closure writes the coordinates `Public(3)` to `Public(15)`, the
`Block` (its `Vec`, `kappa`, `rows`), and returns with `BlockPost`. -/
theorem post2_exit (hp : Placed code k) {lb : Nat} {cnt : List UInt8}
    (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ0 S m0) NoH post2 (Ppost2 rt σ0 m0 cnt) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      BlockPost rt S σ0 lb cnt m0 st'.data) st := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  have hsub := toNat_sub_ofNat (x := rspOf m0) hS0
  obtain ⟨hdf, hh, σ2, hrt, hlive, hnb, h16, hcap, h0, h8, hcB⟩ := hA.p
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; bv_omega
  have hg17 : (g 17).toNat = (rspOf m0).toNat - 64 := by rw [h17, h64]
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  obtain ⟨hnwR, heR⟩ := fixed_ent hpre hS hA.fixed (b := g 5) (n := 40) (.inr (.inl rfl))
  rw [h5] at hnwR heR
  have hnbi : ∀ i < 512, (σ0.own (g 21 + BitVec.ofNat 64 i) ∨ Unm m0 (g 21 + BitVec.ofNat 64 i)) ∧
      ¬σ2.own (g 21 + BitVec.ofNat 64 i) := fun i hi => hnb.2.2 i (by omega)
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) wPost2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _hc, hpc⟩ => .done _ ?_, trivial⟩
  have hb1 : (post2.envAt k g st.data).regions[1]? = some (g 5, 40) := rfl
  have hb0 : (post2.envAt k g st.data).regions[0]? = some (g 17, 72) := rfl
  have hb3 : (post2.envAt k g st.data).regions[3]? = some (g 21, 512) := rfl
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 64), (1, 0, 40), (3, 0, 512)])
    (by decide +kernel)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hso : SameOutside st.data.dmem st'.data.dmem
      (InLim (post2.envAt k g st.data) [(0, 0, 64), (1, 0, 40), (3, 0, 512)]) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  -- a byte of the ranges: the frame's 64 bytes, the `Block`, the coordinates' first 512 bytes
  have hlimE : ∀ {l : List (Nat × Nat × Nat)} (a : BitVec 64),
      (∀ q ∈ l, q = (0, 0, 64) ∨ q = (1, 0, 40) ∨ q = (3, 0, 512)) →
      InLim (post2.envAt k g st.data) l a →
      ((rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨ InRange (reg m0 .rdi) 40 a ∨
        ∃ i < 512, a = g 21 + BitVec.ofNat 64 i := by
    rintro l a hl ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases hl q hq with rfl | rfl | rfl <;> dsimp only at hb h1 h2
    · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨by omega, by omega⟩
    · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5] at h1 h2
      exact .inr (.inl ((inRange_iff hnwR).mpr ⟨by omega, by omega⟩))
    · rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr (addr_of_range (by omega) (by omega)))
  have hrt' : RtAt rt σ0 m0 σ2 st'.data := by
    refine hrt.frame hso hk (fun a ha => ?_) fun l hl i hi ha => ?_
    · rcases hlimE a (by simp) ha with ⟨h1, h2⟩ | h | ⟨i, hi, rfl⟩
      · exact RtAt.not_own hrt (frame_ent hpre hS (by omega) (by omega))
      · obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnwR).mp h).1 ((inRange_iff hnwR).mp h).2
        exact RtAt.not_own hrt (heR i hi)
      · exact (hnbi i hi).2
    · rcases hlimE _ (by simp) ha with ⟨h1, h2⟩ | h | ⟨j, hj, he⟩
      · exact hpre.1.2.2.2.2.2 l hl i hi (frame_scr hpre hS (by omega) (by omega))
      · exact (hpre.2.2.2.2.2.2.2.2.1.1 (reg m0 .rdi, 40) (by simp)).2.2 l hl i hi h
      · have hga := hrt.2.1.2.2.1 _ (by rw [hlive]; exact List.mem_cons_self)
        refine hga l hl i hi ?_
        rw [he, inRange_iff hnb.2.1]
        have := range_of_addr hnb.2.1 (i := j) (by omega)
        omega
  -- the `Block`'s words
  have w0 := usizeAt_of_bytes (word_at hm hb1 (off := 0) (v := .var 20) (by decide) (by decide +kernel))
  have w8 := usizeAt_of_bytes (word_at hm hb1 (off := 8) (v := .ptr 3 0) (by decide) (by decide +kernel))
  have w16 := usizeAt_of_bytes (word_at hm hb1 (off := 16) (v := .lit 16) (by decide) (by decide +kernel))
  have w24 := usizeAt_of_bytes (word_at hm hb1 (off := 24) (v := .var 4) (by decide) (by decide +kernel))
  have w32 := usizeAt_of_bytes (word_at hm hb1 (off := 32) (v := .bin .shl .W64 (.lit 1) (.var 4))
    (by decide) (by decide +kernel))
  have e30 : (Sym.ptr 3 0).eval (post2.envAt k g st.data) = g 21 := by
    show (post2.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb3]; exact BitVec.add_zero _
  have hlb : (g 4).toNat = lb := by rw [h4]; exact hpre.2.2.1
  have hshl : ((Sym.bin .shl .W64 (.lit 1) (.var 4)).eval (post2.envAt k g st.data)).toNat = 2 ^ lb := by
    show (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (g 4)).toNat = _
    rw [shl_one_toNat (by rw [hlb]; exact hpre.2.2.2.1), hlb]
  rw [e30] at w8
  rw [hshl] at w32
  rw [BitVec.add_zero] at w0
  rw [h5] at w0 w8 w16 w24 w32
  -- the coordinates' words
  have k0 := usize_kept hA.m hm hb3 (off := 0) (v := .lit 0) (by decide)
    (List.mem_of_getElem? (i := 7) rfl) (by decide +kernel)
  have k8 := usize_kept hA.m hm hb3 (off := 8) (v := .lit 4) (by decide)
    (List.mem_of_getElem? (i := 8) rfl) (by decide +kernel)
  have k32 := usize_kept hA.m hm hb3 (off := 32) (v := .lit 4) (by decide)
    (List.mem_of_getElem? (i := 9) rfl) (by decide +kernel)
  rw [BitVec.add_zero] at k0
  have hcnt' : BytesAt st'.data.dmem (g 21 + BitVec.ofNat 64 64) cnt :=
    bytes_kept hm hb3 (by decide) (by decide +kernel) hpre.2.2.2.2.1 hcB
  have hco := coords_of hm hb3 (by decide +kernel)
  refine ⟨e1, e2, σ2, (g 20).toNat, g 21, ⟨e3, hrt'.1, hrt'.2.1.1, ?_,
    fun a h => (hrt.2.2 a h).imp_right .inl, hrt'.2.1.2⟩, ?_, ?_, w0, w8, w16, h16, ?_, h0, h8,
    hlb ▸ w24, w32, ⟨k0, k8, k32, hcnt', hco⟩,
    hh.trans (hole_leaf hA hm (lim := [(0, 0, 64), (1, 0, 40), (3, 0, 512)]) (by decide +kernel)
      (by decide +kernel))⟩
  · -- the frame: the scratch stack, the `Block`, the runtime's memory or what was not data memory
    refine e4.mono fun a h => ?_
    rcases h with h | h | h | h
    · rcases hlimE a (fun q hq => by
        have hq' : q ∈ [(0, 0, 64), (3, 0, 512), (0, 0, 64), (1, 0, 40), (3, 0, 512)] := hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl <;> simp) h with ⟨h1, h2⟩ | h | ⟨i, hi, rfl⟩
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hsub]; omega), hsub]
        omega
      · exact .inr (.inr (.inl h))
      · exact (hnbi i hi).1.elim .inl fun h => .inr (.inr (.inr h))
    · exact h.elim
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hsub]; omega), hsub] at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rw [hlive, Nat.mul_comm]
  · -- the coordinates' block, handed out during the call
    refine ⟨fun i hi => hk _ (hnb.1 i (by omega)), by have := hnb.2.1; unfold NoWrap at this ⊢; omega,
      fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := hnb.2.2 i (by omega)
    refine ⟨h1.imp_right .inl, h2, fun hs => ?_⟩
    obtain ⟨hm', ho⟩ := stack_mine hpre hs
    exact not_mine h1 hm' ho
  · omega

/-! ## The contract -/

/-- **`bytecode_block` meets `BlockSpec`**, given `malloc`'s and `do_reserve_and_handle`'s contracts with
64 bytes less of stack (the latter's `SpecOrAlloc` form: `RawVecAlloc.reserve_core_spec_alloc`). -/
theorem block_spec (hp : Placed code k) (hmal : MallocSpec rt Sr)
    (hres : ReserveSpecForAlloc coreReserveSym 32 8 true rt Sr) (hS : Sr + 64 ≤ S) : BlockSpec rt S := by
  intro σ0 lb cnt m0 hpre
  have hS64 : 64 ≤ S := by omega
  have hl : Kraken.label! blockLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hA0 : At2 k m0 64 (Out σ0 S m0) NoH entry (fun _ _ => True) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
    At2.entry2 (entry_wf hpre hS64) (entryGot_words fun l hl i hi => by
        have hl' : l ∈ runtimeSyms := by simp at hl; simp [hl, runtimeSyms]
        rw [WordAt.byte (hpre.1.2.2.2.2.1.1 l hl').1 hi, byteOf,
          show 256 ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]])
      (fun r b n hr i hi => ((entry_region_ent (k := k) (d := m0) hpre hS64 hr).2 i hi).2.2) trivial
  refine Eventually.bind (entry_call hp hmal hS hpre hA0) fun st1 ⟨g1, hA1⟩ => ?_
  refine Eventually.bind (post_step hp hpre hS64 hA1) fun st2 h2 => ?_
  rcases h2 with ⟨g2, hA2⟩ | hstop
  · refine Eventually.bind (blk_step hp hres hS hpre hA2) fun st3 h3 => ?_
    rcases h3 with ⟨g3, hA3⟩ | hstop
    · exact Eventually.mono (post2_exit hp hpre hS64 hA3) fun _ h => .inl h
    · exact .done _ (.inr hstop)
  · exact .done _ (.inr hstop)

end

#guard_axioms block_spec

end ProverAsm.Bus.X64.LayoutOf.Bytecode
