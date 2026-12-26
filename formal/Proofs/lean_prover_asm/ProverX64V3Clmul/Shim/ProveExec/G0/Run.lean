module

public import ProverX64V3Clmul.Shim.ProveExec.G0.Tail
public import ProverX64V3Clmul.Shim.ProveExec.TraceFrame
public import ProverX64V3Clmul.Shim.ProveExec.DropTrace
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `cpu::prove_execution`'s drop tail: the run (B2.7, G0 and G1e)

From `.LBB325_2` (25, `keccak_blocks`' buffer to free) or `.LBB325_3` (28) to the return: the run's memory pages and
their buffer, the unconstrained reads' buffer (when none was moved into the result) and the trace go back to the
runtime, then the epilogue. `Plan` is what the tail frees, read off the entry (`PlanAt`); `F` the blocks it frees.
At each cut `TailP` with the blocks still to free (`rem25` … `rem60`) and the ghosts' facts (`Gh0`, `Gh36`, `Gh40`):
the unconstrained reads' length (ghost `20`) is `u` throughout, the loop's ghosts the pages' buffer (`21`), the index
(`22`), the count (`23`) and the page's word (`24`).

`tail_run28` and `tail_run25`: from either start, the machine returns (`TailEnd`): RSP and the callee-saved registers
as at the entry, memory changed only in the frame, the result's first 32 bytes and outer memory, and `TailP` with
nothing left to free.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions Regions OffStack)
open ProverAsm.Contract.Layout (traceBlocks TraceAt DropTracePre dropTraceLabel)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept cZero_spec)

set_option linter.unusedSectionVars false

@[expose] public section

/-! ## The plan -/

/-- **What the drop tail frees**, read off the entry: `keccak_blocks`' buffer (capacity `kcap`, at `kptr`), the run's
`np` memory pages (page `p` at `pages p`, `32·2^16` bytes), the pages' buffer (`pbuf`, capacity `pcap`), the
unconstrained reads' buffer (`ubuf`, capacity `ucap`) and their count `ulen`. -/
structure Plan where
  kcap : Nat
  kptr : BitVec 64
  np : Nat
  pages : Nat → BitVec 64
  pcap : Nat
  pbuf : BitVec 64
  ucap : Nat
  ubuf : BitVec 64
  ulen : Nat

namespace Plan

/-- `keccak_blocks`' buffer, none at capacity `0`. -/
def kbl (pl : Plan) : List (BitVec 64 × Nat) := if pl.kcap = 0 then [] else [(pl.kptr, 200 * pl.kcap)]

/-- The pages from `i` on. -/
def pageL (pl : Plan) (i : Nat) : List (BitVec 64 × Nat) :=
  (List.range' i (pl.np - i)).map fun p ↦ (pl.pages p, 32 * 2 ^ 16)

/-- The pages' buffer, none at capacity `0`. -/
def bufL (pl : Plan) : List (BitVec 64 × Nat) := if pl.pcap = 0 then [] else [(pl.pbuf, 8 * pl.pcap)]

/-- The unconstrained reads' buffer, when none was read (`u = 0`: none moved into the result) and its capacity is not
`0`. -/
def urL (pl : Plan) (u : BitVec 64) : List (BitVec 64 × Nat) :=
  if u = 0 ∧ pl.ucap ≠ 0 then [(pl.ubuf, 4 * pl.ucap)] else []

end Plan

/-- **The plan holds at the entry `m0`**: `keccak_blocks`' `Vec` at RCX, the run at RDX (its pages' `Vec` at `0`, the
unconstrained reads' at `32`), the trace at `56` and its blocks `tr`. -/
structure PlanAt (m0 : MachineData) (pl : Plan) (tr : List (BitVec 64 × Nat)) : Prop where
  kcap : UsizeAt m0.dmem (off (reg m0 .rcx) 0) pl.kcap
  kptr : UsizeAt m0.dmem (off (reg m0 .rcx) 8) pl.kptr.toNat
  pcap : UsizeAt m0.dmem (off (reg m0 .rdx) 0) pl.pcap
  pbuf : UsizeAt m0.dmem (off (reg m0 .rdx) 8) pl.pbuf.toNat
  np : UsizeAt m0.dmem (off (reg m0 .rdx) 16) pl.np
  np_le : pl.np ≤ pl.pcap
  page : ∀ p < pl.np, UsizeAt m0.dmem (off pl.pbuf (8 * p)) (pl.pages p).toNat
  ucap : UsizeAt m0.dmem (off (reg m0 .rdx) 32) pl.ucap
  ubuf : UsizeAt m0.dmem (off (reg m0 .rdx) 40) pl.ubuf.toNat
  ulen : UsizeAt m0.dmem (off (reg m0 .rdx) 48) pl.ulen
  trace : ∃ t bc n, TraceAt m0.dmem (off (reg m0 .rdx) 56) t bc n
  tr : tr = traceBlocks m0.dmem (off (reg m0 .rdx) 56)

/-- The blocks the tail frees, in order. -/
def Fof (pl : Plan) (u : BitVec 64) (tr : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  pl.kbl ++ pl.pageL 0 ++ pl.bufL ++ pl.urL u ++ tr

/-- Still to free at `.LBB325_3` (28). -/
def rem28 (pl : Plan) (u : BitVec 64) (tr : List (BitVec 64 × Nat)) (_ : Nat → BitVec 64) :
    List (BitVec 64 × Nat) :=
  pl.pageL 0 ++ pl.bufL ++ pl.urL u ++ tr

/-- Still to free at `.LBB325_2` (25). -/
def rem25 (pl : Plan) (u : BitVec 64) (tr : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) :
    List (BitVec 64 × Nat) :=
  pl.kbl ++ rem28 pl u tr g

/-- Still to free in the pages' loop (36, 40): the pages from the index (ghost `22`). -/
def remL (pl : Plan) (u : BitVec 64) (tr : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) :
    List (BitVec 64 × Nat) :=
  pl.pageL (g 22).toNat ++ pl.bufL ++ pl.urL u ++ tr

/-- Still to free at `.LBB325_8` (48). -/
def rem48 (pl : Plan) (u : BitVec 64) (tr : List (BitVec 64 × Nat)) (_ : Nat → BitVec 64) :
    List (BitVec 64 × Nat) :=
  pl.urL u ++ tr

/-- The ghosts at 25, 28 and 48: the unconstrained reads' length. -/
def Gh0 (u : BitVec 64) (g : Nat → BitVec 64) : Prop := g 20 = u

/-- The loop's ghosts at 40: the buffer, the count, the index `i`, at most the count. -/
def Gh40 (pl : Plan) (u : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 20 = u ∧ g 21 = pl.pbuf ∧ g 23 = BitVec.ofNat 64 pl.np ∧ (g 22).toNat = i ∧ i ≤ pl.np

/-- The loop's ghosts at 36: page `i` left, its word's address (ghost `24`). -/
def Gh36 (pl : Plan) (u : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 20 = u ∧ g 21 = pl.pbuf ∧ g 23 = BitVec.ofNat 64 pl.np ∧ (g 22).toNat = i ∧ i < pl.np ∧
    g 24 = off pl.pbuf (8 * i)

/-- **The return**: as `Spec` asks, memory changed only in the frame, the result's tag and `Vec` and outer memory,
and `TailP` with nothing left to free. -/
def TailEnd [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (fr F : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem (fun q ↦ InRange (base m0) frameSize q ∨ InRange (reg m0 .rdi) 32 q ∨
      Out σ0 S m0 fr q ∨ Unm m0 q) ∧
    ∃ g, TailP rt σ0 m0 fr F R (fun _ ↦ True) (fun _ ↦ []) g st.data

/-! ## Lists -/

theorem pageL_cons (pl : Plan) {i : Nat} (hi : i < pl.np) :
    pl.pageL i = (pl.pages i, 32 * 2 ^ 16) :: pl.pageL (i + 1) := by
  unfold Plan.pageL
  rw [show pl.np - i = (pl.np - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]

theorem pageL_end (pl : Plan) {i : Nat} (hi : pl.np ≤ i) : pl.pageL i = [] := by
  unfold Plan.pageL
  rw [show pl.np - i = 0 by omega]
  rfl

theorem pageL_sub (pl : Plan) {i : Nat} : ∀ b ∈ pl.pageL i, b ∈ pl.pageL 0 := by
  intro b hb
  unfold Plan.pageL at hb ⊢
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  rw [List.mem_range'_1] at hp
  exact List.mem_map.mpr ⟨p, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩

theorem pageL_sublist (pl : Plan) (i : Nat) : (pl.pageL i).Sublist (pl.pageL 0) := by
  unfold Plan.pageL
  rcases Nat.lt_or_ge i pl.np with h | h
  · rw [show pl.np - 0 = i + (pl.np - i) by omega, ← List.range'_append, List.map_append]
    simp only [Nat.zero_add, Nat.one_mul]
    exact List.sublist_append_right _ _
  · rw [show pl.np - i = 0 by omega]
    exact List.nil_sublist _

/-! ## Conditions and loads -/

theorem cmpEq_spec [Kraken.Labels] {env : Env} {x y : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 x y).eval env = b) : b = decide (x.eval env = y.eval env) := by
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64]
  by_cases hxy : x.eval env = y.eval env <;> simp [hxy]

theorem cmpNe_spec [Kraken.Labels] {env : Env} {x y : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 x y).not.eval env = b) : b = !decide (x.eval env = y.eval env) := by
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64]
  by_cases hxy : x.eval env = y.eval env <;> simp [hxy]

/-- A cut's load of a `usize` in region `r`. -/
theorem load_usize [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n o v : Nat}
    (hb : env.regions[r]? = some (b, n))
    (h : UsizeAt env.mem0 (off b o) v) : (Sym.load r o 8).eval env = BitVec.ofNat 64 v := by
  have hm : Mapped env.mem0 (env.base r + BitVec.ofNat 64 o) 8 := fun i hi ↦ by
    rw [Env.base_eq hb, ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
    rfl
  show env.load r o 8 = _
  rw [ProverAsm.Bus.X64.LayoutTables.load_word hm, Env.base_eq hb]
  exact ProverAsm.Bus.X64.word_of_usizeAt h

/-- A `usize`'s value from a load that is `0` or not. -/
theorem usize_eq_zero {v : Nat} (hv : v < 2 ^ 64) : BitVec.ofNat 64 v = 0#64 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    exact this
  · rintro rfl
    rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-! ## The regions -/

omit [Host] in
theorem eq_add_of_inRange {b a : BitVec 64} {n : Nat} (h : InRange b n a) : ∃ i < n, a = b + BitVec.ofNat 64 i :=
  ⟨(a - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

/-- A cut of G0 without extra regions has `frameRs`. -/
theorem envAt_regions {i ret : Nat} {regs : List (Reg64 × Sym)} {dirty : List (Nat × Nat × Nat)}
    {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize O H (mk i regs dirty ret) P g st) :
    ((mk i regs dirty ret).envAt k g st.data).regions = frameRs m0 := by
  have := mk_regions hA
  rw [List.map_nil, List.append_nil] at this
  exact this

theorem frameRs_get0 : (frameRs m0)[0]? = some (base m0, frameSize + 8) := rfl
theorem frameRs_get1 : (frameRs m0)[1]? = some (reg m0 .rdi, 296) := rfl
theorem frameRs_get2 : (frameRs m0)[2]? = some (reg m0 .rdx, 296) := rfl
theorem frameRs_get3 : (frameRs m0)[3]? = some (reg m0 .rcx, 24) := rfl

/-- A byte of the frame's or the result's dirty ranges. -/
theorem inLim_dRes {env : Env} {ex : List (BitVec 64 × Nat)} (he : env.regions = frameRs m0 ++ ex)
    (hnw : NoWrap (base m0) (frameSize + 8))
    (hnw1 : NoWrap (reg m0 .rdi) 296) {a : BitVec 64} (ha : InLim env dRes a) :
    InRange (base m0) frameSize a ∨ InRange (reg m0 .rdi) 32 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [dRes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rw [he] at hb
  unfold NoWrap at hnw hnw1
  rcases hq with rfl | rfl
  · rw [List.getElem?_append_left (by simp [frameRs]), frameRs_get0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl ((inRange_iff (by omega)).mpr ⟨by simpa using h1, h2⟩)
  · rw [List.getElem?_append_left (by simp [frameRs]), frameRs_get1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr ((inRange_iff (by omega)).mpr ⟨by simpa using h1, h2⟩)

/-- A cut of G0's dirty ranges are `dRes`'s. -/
theorem inLim_sub {env : Env} {L : List (Nat × Nat × Nat)} (hL : ∀ q ∈ L, q ∈ dRes) {a : BitVec 64}
    (ha : InLim env L a) : InLim env dRes a := by
  obtain ⟨q, hq, rest⟩ := ha
  exact ⟨q, hL q hq, rest⟩

/-- **The run's and `keccak_blocks`' bytes are as at the entry** at a cut whose dirty ranges are within `dRes`. -/
theorem obj_same (h : Hyp rt S Sc σ0 m0 fr) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {ex : List (BitVec 64 × Nat)}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c P g st) (he : (c.envAt k g st.data).regions = frameRs m0 ++ ex)
    (hL : ∀ q ∈ c.dirty, q ∈ dRes) {q : BitVec 64 × Nat} (hq : q = (reg m0 .rdx, 296) ∨ q = (reg m0 .rcx, 24))
    {i : Nat} (hi : i < q.2) :
    st.data.dmem.get? (q.1 + BitVec.ofNat 64 i) = m0.dmem.get? (q.1 + BitVec.ofNat 64 i) := by
  have hqo : q ∈ objs m0 := by rcases hq with rfl | rfl <;> simp [objs]
  have hff := h.frame_facts.1
  have hnw0 := (hff _ (List.mem_cons_self ..)).1
  have hnw1 := (hff (reg m0 .rdi, 296) (by simp [frameRs])).1
  have hent := (h.obj_ent hqo).2 i hi
  have hnwq := (h.obj_ent hqo).1
  have hap : Apart (reg m0 .rdi) 296 q.1 q.2 := by
    have hp := h.pair
    simp only [objs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    rcases hq with rfl | rfl
    · exact hp.1.1
    · exact hp.1.2
  refine hA.frame _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · rcases inLim_dRes he hnw0 hnw1 (inLim_sub hL hx) with hx | hx
    · have hs : scratchRet m0 S (q.1 + BitVec.ofNat 64 i) := by
        obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hx
        rw [hje]
        exact scratchRet_frame h.rt h.hS0 (by omega)
      exact ((h.callerObjs q hqo).2.2 i hi).2 hs
    · have hx' : InRange (reg m0 .rdi) 296 (q.1 + BitVec.ofNat 64 i) := by
        unfold InRange at hx ⊢
        omega
      exact not_both_of_apart hap hnw1 hnwq hx' (inRange_add hi)
  · exact hx
  · exact hent.2 hx
  · exact not_ent (.inr (.inl hx)) hent


/-- RSP at a call leaf: the frame's base. -/
theorem rsp_base {c : Cut2} {g : Nat → BitVec 64} {st : MachineState} {d : MachineData} {S' : SState}
    (he0 : (c.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8))
    (hm : Match (c.envAt k g st.data) S' d) (hr : S'.reg .rsp = some (.ptr 0 0)) : rspOf d = base m0 := by
  rw [show rspOf d = _ from hm.regs .rsp (.ptr 0 0) hr]
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq he0]
  exact BitVec.add_zero _

/-- A word of the run (region `2`) at a cut whose dirty ranges are within `dRes`: the entry's. -/
theorem run_load (h : Hyp rt S Sc σ0 m0 fr) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {ex : List (BitVec 64 × Nat)}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c P g st) (he : (c.envAt k g st.data).regions = frameRs m0 ++ ex)
    (hL : ∀ q ∈ c.dirty, q ∈ dRes) {o v : Nat} (ho : o + 8 ≤ 296) (hu : UsizeAt m0.dmem (off (reg m0 .rdx) o) v) :
    (Sym.load 2 o 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 v :=
  load_usize (b := reg m0 .rdx) (n := 296)
    (by rw [he, List.getElem?_append_left (by simp [frameRs])]; rfl)
    (ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ by
      rw [addr_add]
      exact obj_same h hA he hL (.inl rfl) (show o + i < 296 by omega))

/-- A word of `keccak_blocks`' `Vec` (region `3`). -/
theorem vec_load (h : Hyp rt S Sc σ0 m0 fr) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {ex : List (BitVec 64 × Nat)}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c P g st) (he : (c.envAt k g st.data).regions = frameRs m0 ++ ex)
    (hL : ∀ q ∈ c.dirty, q ∈ dRes) {o v : Nat} (ho : o + 8 ≤ 24) (hu : UsizeAt m0.dmem (off (reg m0 .rcx) o) v) :
    (Sym.load 3 o 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 v :=
  load_usize (b := reg m0 .rcx) (n := 24)
    (by rw [he, List.getElem?_append_left (by simp [frameRs])]; rfl)
    (ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ by
      rw [addr_add]
      exact obj_same h hA he hL (.inr rfl) (show o + i < 24 by omega))

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- Two ranges whose bytes differ are apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (hd : ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b m := by
  refine Classical.byContradiction fun h ↦ ?_
  obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hm h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact hd i hi j hj hj'

theorem frameRs_pos : ∀ q ∈ frameRs m0, 0 < q.2 := by
  simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide

/-- **The edges**: a leaf at a cut that writes nothing keeps `TailP`, given the next cut's ghosts' facts and blocks
still to free among the cut's. -/
theorem edge_keep {A B : Cut2} {F : List (BitVec 64 × Nat)} {R : DataMem → Prop}
    {GhA GhB : (Nat → BitVec 64) → Prop} {remA remB : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState} {σ : List (Nat × Sym)} {p : Nat}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (TailP rt σ0 m0 fr F R GhA remA) g st)
    (hR : Framed σ0 S m0 fr R)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B p S' [] = true)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 fr) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hcov : (A.dirty ++ []).all (covered σ [] A B) = true)
    (hGh : GhA g → GhB (gOf σ (A.envAt k g st.data)))
    (hrem : ∀ b ∈ remB (gOf σ (A.envAt k g st.data)), b ∈ remA g) :
    At2 k m0 frameSize (Out σ0 S m0 fr) NoH B (TailP rt σ0 m0 fr F R GhB remB) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hgh, hdf, hhole, hRd, σ1, hrt, hkl, hsub, hremf⟩ := hA.p
  have hso : SameOutside st.data.dmem st'.data.dmem _ :=
    hm.sameOutside_within hA.wf (ProverAsm.Bus.X64.LayoutTables.edgeOk2_within hok)
  have heq : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦ hso a fun ⟨q, hq, _⟩ ↦ by cases hq
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine hA.next hm hpc hok hfr hal (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a h' ↦ h'.elim (fun h'' ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov h'')) .inr)
    ⟨hGh hgh, hm.df.trans hdf,
      hhole.trans (HoleKept.of_sameOutside (m := st.data) (m' := st'.data) hso fun a ⟨q, hq, _⟩ ↦ by cases hq),
      hR _ _ hRd fun a _ _ ↦ heq a, σ1,
      hrt.frame hso hk (fun a ⟨q, hq, _⟩ ↦ by cases hq) (fun l _ i _ ⟨q, hq, _⟩ ↦ by cases hq), hkl, hsub,
      fun b hb ↦ ⟨(hremf b (hrem b hb)).1, fun i hi ↦ (heq _).trans ((hremf b (hrem b hb)).2 i hi)⟩⟩

/-- The blocks of `Fof` the tail starts from at 28. -/
theorem rem28_sub {pl : Plan} {u : BitVec 64} {tr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} :
    ∀ b ∈ rem28 pl u tr g, b ∈ Fof pl u tr := fun b hb ↦ by
  unfold rem28 at hb
  unfold Fof
  simp only [List.mem_append] at hb ⊢
  tauto

theorem rem25_sub {pl : Plan} {u : BitVec 64} {tr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} :
    ∀ b ∈ rem25 pl u tr g, b ∈ Fof pl u tr := fun b hb ↦ by
  unfold rem25 rem28 at hb
  unfold Fof
  simp only [List.mem_append] at hb ⊢
  tauto

theorem remL_sub {pl : Plan} {u : BitVec 64} {tr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} :
    ∀ b ∈ remL pl u tr g, b ∈ Fof pl u tr := fun b hb ↦ by
  unfold remL at hb
  unfold Fof
  simp only [List.mem_append] at hb ⊢
  rcases hb with ((hb | hb) | hb) | hb
  · exact .inl (.inl (.inl (.inr (pageL_sub pl b hb))))
  · exact .inl (.inl (.inr hb))
  · exact .inl (.inr hb)
  · exact .inr hb

theorem Fof_nodup_rem28 {pl : Plan} {u : BitVec 64} {tr : List (BitVec 64 × Nat)} (hnd : (Fof pl u tr).Nodup)
    (g : Nat → BitVec 64) : (rem28 pl u tr g).Nodup := by
  unfold Fof at hnd
  unfold rem28
  simp only [List.append_assoc] at hnd ⊢
  exact (List.nodup_append.mp hnd).2.1

theorem Fof_nodup_remL {pl : Plan} {u : BitVec 64} {tr : List (BitVec 64 × Nat)} (hnd : (Fof pl u tr).Nodup)
    (g : Nat → BitVec 64) : (remL pl u tr g).Nodup := by
  have h28 := Fof_nodup_rem28 hnd g
  unfold rem28 at h28
  unfold remL
  simp only [List.append_assoc] at h28 ⊢
  exact (List.Sublist.append_right (pageL_sublist pl _) _).nodup h28



/-- **Region `5` of the loop's cut is fresh**: the page's word, inside the pages' buffer (a block the function frees),
mapped and not wrapping. -/
theorem fresh5 (h : Hyp rt S Sc σ0 m0 fr) {d : MachineData} {g' : Nat → BitVec 64}
    (hreg : c36.regions g' = frameRs m0 ++ [(g' 24, 8)])
    (hin : ∀ t < 8, InRegions fr (g' 24 + BitVec.ofNat 64 t))
    (hnw : NoWrap (g' 24) 8) (hmap : Mapped d.dmem (g' 24) 8) : Fresh2 m0 d (Out σ0 S m0 fr) c36 g' 5 := by
  have hlen : (frameRs m0).length = 5 := rfl
  intro r hr b n hb
  rw [hreg] at hb
  have hr5 : r = 5 := by
    by_contra hne
    rw [List.getElem?_eq_none (by rw [List.length_append, hlen]; simp; omega)] at hb
    cases hb
  subst hr5
  rw [List.getElem?_append_right (by rw [hlen]), hlen] at hb
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h5 ↦ absurd (by decide : 5 ∈ c36.born) h5,
    fun _ t ht ↦ .inl (.inr (.inr (hin t ht)))⟩
  rw [hreg] at hb2
  have hr2 : r2 < 5 := by
    by_contra hge
    rw [List.getElem?_append_right (by rw [hlen]; omega), List.getElem?_eq_none (by rw [hlen]; simp; omega)] at hb2
    cases hb2
  rw [List.getElem?_append_left (by rw [hlen]; exact hr2)] at hb2
  have hq := h.regions_ent (rs := frameRs m0) rfl hb2
  have hpos := frameRs_pos (m0 := m0) _ (List.mem_of_getElem? hb2)
  exact apart_of_bytes (by decide) hpos fun t ht j hj heq ↦ (hq.2 j hj).2 (.inr (.inr (heq ▸ hin t ht)))

/-- The loop's cut's alias: the page's word at the buffer plus `8` times the index. -/
theorem alias36 {g' : Nat → BitVec 64} {d : MachineData} (e : g' 24 = g' 21 + g' 22 * BitVec.ofNat 64 8) :
    ∀ q ∈ c36.aliases, q.1.eval (c36.envAt k g' d) = (c36.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [c36, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  rw [Env.base_eq (b := g' 24) (n := 8) rfl]
  show BinOp.apply .add .W64 (g' 21) (BinOp.apply .mul .W64 (g' 22) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e]
  simp

/-- A sub-range of a live block of `fr`: in `fr`, not wrapping, mapped. -/
theorem sub_block {σ1 : RtState} {d : MachineData} (hla : LiveApart σ1 d.dmem) {b : BitVec 64 × Nat}
    (hb : b ∈ σ1.live) (hbf : b ∈ fr) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ b.2) :
    (∀ t < n, InRegions fr (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 t)) ∧ NoWrap (b.1 + BitVec.ofNat 64 o) n ∧
      Mapped d.dmem (b.1 + BitVec.ofNat 64 o) n := by
  obtain ⟨hmap, hnw, -⟩ := hla.2.2 b hb
  unfold NoWrap at hnw
  refine ⟨fun t ht ↦ ⟨b, hbf, by rw [addr_add]; exact inRange_add (by omega)⟩, ?_, fun t ht ↦ ?_⟩
  · unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [addr_add]
    exact hmap _ (by omega)

/-! ## The walks -/

/-- The cuts' dirty ranges. -/
theorem dRes_sub : ∀ q ∈ dRes, q ∈ dRes := fun _ h ↦ h

variable {pl : Plan} {u : BitVec 64} {tr : List (BitVec 64 × Nat)} {R : DataMem → Prop}

/-- **`.LBB325_2`** (25): `free` on `keccak_blocks`' buffer, then 28. -/
theorem step25 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) (hpl : PlanAt m0 pl tr)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) (hk0 : pl.kcap ≠ 0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c25
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem25 pl u tr)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c28
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem28 pl u tr)) g' st2) st := by
  have he : (c25.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : (c25.envAt k g st.data).regions = frameRs m0 ++ [] := by rw [he, List.append_nil]
  have he0 : (c25.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  have hkbl : pl.kbl = [(pl.kptr, 200 * pl.kcap)] := by simp [Plan.kbl, hk0]
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w25 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine free_leaf (σ := []) (p := 5) (lim := [(0, 0, 8)]) (blk := (pl.kptr, 200 * pl.kcap)) (rest := rem28 pl u tr g)
    (remB := rem28 pl u tr) h hfree hA hR hF
    (by unfold Fof; rw [hkbl]; simp) (fun c hc ↦ rem28_sub c hc)
    (by unfold rem25; rw [hkbl]; rfl)
    (by
      have := hnd
      unfold Fof at this
      rw [hkbl] at this
      simpa only [rem28, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using this)
    (fun _ ↦ rfl) (fun _ hg ↦ hg) he0 (fun r b n hr i hi ↦ .inl ((h.regions_ent he hr).2 i hi)) hm hpc
    (rsp_base he0 hm w25_rdi.2) ?_ calls_wl.1 (by decide) w25_ok (by decide) rfl rfl calls_cov.1
  refine (hm.regs .rdi _ w25_rdi.1).trans ?_
  rw [vec_load h hA he' (fun q hq ↦ hq) (by decide) hpl.kptr, ofNat_toNat']


/-- **`.LBB325_3`** (28): no page: to 48, after `free` on the pages' buffer when its capacity is not `0`; else the
pages' loop (36), at index `0`. -/
theorem step28 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) (hpl : PlanAt m0 pl tr)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c28
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem28 pl u tr)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c48
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem48 pl u tr)) g'
        st2) ∨
      ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c36 (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh36 pl u 0) (remL pl u tr))
        g' st2) st := by
  have he : (c28.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : (c28.envAt k g st.data).regions = frameRs m0 ++ [] := by rw [he, List.append_nil]
  have he0 : (c28.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  have hL : ∀ q ∈ c28.dirty, q ∈ dRes := fun q hq ↦ hq
  have hpcap := run_load h hA he' hL (by decide) hpl.pcap
  have hnp := run_load h hA he' hL (by decide) hpl.np
  have hpbuf := run_load h hA he' hL (by decide) hpl.pbuf
  have h48 : ∀ g', ∀ b ∈ rem48 pl u tr g', b ∈ rem28 pl u tr g := fun g' b hb ↦ by
    unfold rem48 at hb
    unfold rem28
    simp only [List.mem_append] at hb ⊢
    tauto
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w28 ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inl ⟨_, edge_keep (σ := []) (p := 5) hA hR hm hpc w28_48
      (fresh2_none (by decide)) (fun q hq ↦ by simp [c48, mk] at hq) rfl edges_cov.1 (fun hg ↦ hg) (h48 _)⟩),
     fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no page, the pages' buffer freed
    have hc1 := cmpEq_spec hc.1
    have hc2 := cZero_spec hc.2.1
    rw [hpcap] at hc1
    rw [hnp] at hc2
    have hcap : pl.pcap ≠ 0 := fun h0 ↦ by rw [h0] at hc1; simp [Sym.eval] at hc1
    have hnp0 : pl.np = 0 := (usize_eq_zero hpl.np.1).mp (of_decide_eq_true hc2.symm)
    have hbuf : pl.bufL = [(pl.pbuf, 8 * pl.pcap)] := by simp [Plan.bufL, hcap]
    have hrem : rem28 pl u tr g = (pl.pbuf, 8 * pl.pcap) :: rem48 pl u tr g := by
      unfold rem28 rem48
      rw [pageL_end pl (by omega), hbuf]
      rfl
    refine Eventually.mono (free_leaf (A := c28) (B := c48) (S' := w28.S1) (σ := []) (p := 5) (lim := [(0, 0, 8)])
      (blk := (pl.pbuf, 8 * pl.pcap))
      (rest := rem48 pl u tr g) (remB := rem48 pl u tr) h hfree hA hR hF
      (rem28_sub (g := g) _ (by rw [hrem]; exact List.mem_cons_self ..))
      (fun c hc ↦ rem28_sub (g := g) c (by rw [hrem]; exact List.mem_cons_of_mem _ hc)) hrem
      (by rw [← hrem]; exact Fof_nodup_rem28 hnd g) (fun _ ↦ rfl) (fun _ hg ↦ hg) he0
      (fun r b n hr i hi ↦ .inl ((h.regions_ent he hr).2 i hi)) hm hpc
      (rsp_base he0 hm w28_rdi.2) ?_ calls_wl.2.1 (by decide) w28_free (by decide) rfl rfl
      calls_cov.2.1) fun _ h' ↦ .inl h'
    refine (hm.regs .rdi _ w28_rdi.1).trans ?_
    rw [hpbuf, ofNat_toNat']
  · -- the pages' loop
    have hc1 := cZero_spec hc.1
    rw [hnp] at hc1
    have hnp0 : pl.np ≠ 0 := fun h0 ↦ by rw [h0] at hc1; simp at hc1
    obtain ⟨-, -, -, -, σ1, hrt, -, -, hremf⟩ := hA.p
    have hbuf : pl.bufL = [(pl.pbuf, 8 * pl.pcap)] := by simp [Plan.bufL, show pl.pcap ≠ 0 by have := hpl.np_le; omega]
    have hbin : (pl.pbuf, 8 * pl.pcap) ∈ rem28 pl u tr g := by
      unfold rem28; rw [hbuf]; simp
    obtain ⟨hin, hnw, hmap⟩ := sub_block (o := 0) (n := 8) hrt.2.1 (hremf _ hbin).1
      (hF _ (rem28_sub _ hbin)) (by decide)
      (show 0 + 8 ≤ 8 * pl.pcap by have := hpl.np_le; omega)
    have e21 : gOf loopIn (c28.envAt k g st.data) 21 = pl.pbuf := by
      show (Sym.load 2 8 8).eval (c28.envAt k g st.data) = _
      rw [hpbuf, ofNat_toNat']
    have e24 : gOf loopIn (c28.envAt k g st.data) 24 = pl.pbuf := e21
    have e22 : gOf loopIn (c28.envAt k g st.data) 22 = 0#64 := rfl
    have hreg : c36.regions (gOf loopIn (c28.envAt k g st.data)) =
        frameRs m0 ++ [(gOf loopIn (c28.envAt k g st.data) 24, 8)] := by
      rw [← he]
      rfl
    have hmap' : Mapped st'.data.dmem (gOf loopIn (c28.envAt k g st.data) 24) 8 := fun t ht ↦ by
      have := hmap t ht
      rw [BitVec.add_zero] at this
      rw [e24]
      exact hm.kept_ro hA.wf _ this
    refine .done _ (.inr ⟨_, edge_keep (σ := loopIn) (p := 5) hA hR hm hpc w28_36
      (fresh5 h hreg (fun t ht ↦ by rw [e24]; simpa only [BitVec.add_zero] using hin t ht)
        (by rw [e24]; simpa only [BitVec.add_zero] using hnw) hmap')
      (alias36 (by rw [e22, e24, e21]; simp)) rfl edges_cov.2.1
      (fun hg ↦ ⟨hg, e21, by
        show (Sym.load 2 16 8).eval (c28.envAt k g st.data) = _
        exact hnp, by rw [e22]; rfl, by omega, by rw [e24]; simp [off]⟩)
      (fun b hb ↦ by
        unfold remL at hb
        rw [e22] at hb
        exact hb)⟩)

omit [Host] in
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The loop's `free` on page `i`: to 40, the index one more. -/
theorem step36 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) (hpl : PlanAt m0 pl tr)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c36 (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh36 pl u i) (remL pl u tr))
      g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c40
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh40 pl u (i + 1)) (remL pl u tr)) g' st2) st := by
  obtain ⟨⟨hg20, hg21, hg23, hg22, hi, hg24⟩, -, -, -, σ1, hrt, -, -, hremf⟩ := hA.p
  have he : (c36.envAt k g st.data).regions = frameRs m0 ++ [(g 24, 8)] := by
    have := mk_regions hA
    rw [List.map_cons, List.map_nil] at this
    exact this
  have he0 : (c36.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  have hlen : (frameRs m0).length = 5 := rfl
  have hcap : pl.pcap ≠ 0 := by have := hpl.np_le; omega
  have hbuf : pl.bufL = [(pl.pbuf, 8 * pl.pcap)] := by simp [Plan.bufL, hcap]
  have hrem : remL pl u tr g = (pl.pages i, 32 * 2 ^ 16) :: (pl.pageL (i + 1) ++ pl.bufL ++ pl.urL u ++ tr) := by
    unfold remL
    rw [hg22, pageL_cons pl hi]
    rfl
  have hbin : (pl.pbuf, 8 * pl.pcap) ∈ remL pl u tr g := by
    rw [hrem, hbuf]
    simp
  have hnp64 : pl.np < 2 ^ 64 := hpl.np.1
  have hg22' : g 22 = BitVec.ofNat 64 i := by rw [← hg22, ofNat_toNat']
  -- page `i`'s word, as at the entry
  have hU : UsizeAt st.data.dmem (off pl.pbuf (8 * i)) (pl.pages i).toNat :=
    ProverAsm.Bus.X64.UsizeAt.of_eq (hpl.page i hi) fun t ht ↦ by
      rw [addr_add]
      exact (hremf _ hbin).2 (8 * i + t) (by have := hpl.np_le; omega)
  let σ36 : List (Nat × Sym) := [(22, .bin .add .W64 (.var 22) (.lit 1))]
  have h22 : ∀ d2, (gC σ36 [] [] (c36.envAt k g st.data) d2 22).toNat = i + 1 := fun d2 ↦ by
    show (BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hg22', ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w36 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine free_leaf (A := c36) (B := c40) (S' := w36.S0) (σ := σ36) (p := 5) (lim := [(0, 0, 8)])
    (blk := (pl.pages i, 32 * 2 ^ 16)) (rest := pl.pageL (i + 1) ++ pl.bufL ++ pl.urL u ++ tr)
    (remB := remL pl u tr) (GhB := Gh40 pl u (i + 1)) h hfree hA hR hF
    (remL_sub (g := g) _ (by rw [hrem]; exact List.mem_cons_self ..))
    (fun c hc ↦ remL_sub (g := g) c (by rw [hrem]; exact List.mem_cons_of_mem _ hc)) hrem
    (by rw [← hrem]; exact Fof_nodup_remL hnd g)
    (fun d2 ↦ by unfold remL; rw [h22 d2]) (fun d2 _ ↦ ⟨hg20, hg21, hg23, h22 d2, by omega⟩) he0 ?_ hm hpc
    (rsp_base he0 hm w36_rdi.2) ?_ calls_wl.2.2.1 (by decide) w36_ok (by decide) rfl rfl calls_cov.2.2.1
  · -- the cut's regions: the function's, and the page's word inside the pages' buffer
    intro r b n hr t ht
    rw [he] at hr
    rcases Nat.lt_or_ge r 5 with h5 | h5
    · rw [List.getElem?_append_left (by rw [hlen]; exact h5)] at hr
      exact .inl ((h.regions_ent rfl hr).2 t ht)
    · rw [List.getElem?_append_right (by rw [hlen]; exact h5), hlen] at hr
      have hr5 : r - 5 = 0 := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hr
        cases hr
      rw [hr5, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine .inr ⟨(pl.pbuf, 8 * pl.pcap), by rw [hbuf]; simp, 8 * i + t, by have := hpl.np_le; omega, ?_⟩
      rw [hg24, addr_add]
  · refine (hm.regs .rdi _ w36_rdi.1).trans ?_
    rw [load_usize (b := g 24) (n := 8) (by rw [he]; rfl)
      (by rw [hg24, show off (off pl.pbuf (8 * i)) 0 = off pl.pbuf (8 * i) from BitVec.add_zero _]; exact hU),
      ofNat_toNat']

/-- **After a page's `free`** (40): the next page (36), or the pages' buffer's `free` and 48. -/
theorem step40 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) (hpl : PlanAt m0 pl tr)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c40 (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh40 pl u i) (remL pl u tr))
      g st) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c48
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem48 pl u tr)) g'
        st2) ∨
      (i < pl.np ∧ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c36
        (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh36 pl u i) (remL pl u tr)) g' st2)) st := by
  obtain ⟨⟨hg20, hg21, hg23, hg22, hi⟩, -, -, -, σ1, hrt, -, -, hremf⟩ := id hA.p
  have he : (c40.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : (c40.envAt k g st.data).regions = frameRs m0 ++ [] := by rw [he, List.append_nil]
  have he0 : (c40.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  have hL : ∀ q ∈ c40.dirty, q ∈ dRes := fun q hq ↦ hq
  have hpcap := run_load h hA he' hL (by decide) hpl.pcap
  have hnp64 : pl.np < 2 ^ 64 := hpl.np.1
  have hg22' : g 22 = BitVec.ofNat 64 i := by rw [← hg22, ofNat_toNat']
  have hend : g 23 = g 22 → i = pl.np := fun e ↦ by
    rw [hg23, hg22'] at e
    exact (ofNat_inj hnp64 (by omega) e).symm
  have h48 : ∀ g', ∀ b ∈ rem48 pl u tr g', b ∈ remL pl u tr g := fun g' b hb ↦ by
    unfold rem48 at hb
    unfold remL
    simp only [List.mem_append] at hb ⊢
    tauto
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w40 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
     fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inl ⟨_, edge_keep (σ := []) (p := 5) hA hR hm hpc w40_48
      (fresh2_none (by decide)) (fun q hq ↦ by simp [c48, mk] at hq) rfl edges_cov.2.2.2.1 (fun hg ↦ hg20) (h48 _)⟩),
     fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next page
    have hc1 := cmpNe_spec hc.1
    have hne : g 23 ≠ g 22 := fun e ↦ by
      have : (Sym.var 23).eval (c40.envAt k g st.data) = (Sym.var 22).eval (c40.envAt k g st.data) := e
      rw [this] at hc1
      simp at hc1
    have hlt : i < pl.np := by
      rcases Nat.lt_or_ge i pl.np with h' | h'
      · exact h'
      · exact absurd (by rw [hg23, hg22', show i = pl.np by omega]) hne
    obtain ⟨hin, hnw, hmap⟩ := sub_block (o := 8 * i) (n := 8) hrt.2.1
      (hremf (pl.pbuf, 8 * pl.pcap) (by
        unfold remL
        simp [Plan.bufL, show pl.pcap ≠ 0 by have := hpl.np_le; omega])).1
      (hF _ (remL_sub (g := g) _ (by
        unfold remL
        simp [Plan.bufL, show pl.pcap ≠ 0 by have := hpl.np_le; omega]))) (by decide)
      (by have := hpl.np_le; omega)
    let σ40 : List (Nat × Sym) := [(24, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)))]
    have e24 : gOf σ40 (c40.envAt k g st.data) 24 = off pl.pbuf (8 * i) := by
      show BinOp.apply .add .W64 (g 21) (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 8)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hg21, hg22', ← BitVec.ofNat_mul, Nat.mul_comm]
    have hreg : c36.regions (gOf σ40 (c40.envAt k g st.data)) =
        frameRs m0 ++ [(gOf σ40 (c40.envAt k g st.data) 24, 8)] := by
      rw [← he]
      rfl
    refine .done _ (.inr ⟨hlt, _, edge_keep (σ := σ40) (p := 5) hA hR hm hpc w40_36
      (fresh5 h hreg (fun t ht ↦ by rw [e24]; exact hin t ht) (by rw [e24]; exact hnw)
        (fun t ht ↦ by rw [e24]; exact hm.kept_ro hA.wf _ (hmap t ht)))
      (alias36 (by
        show BinOp.apply .add .W64 (g 21) (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 8)) = g 21 + g 22 * _
        simp only [BinOp.apply, low_W64, ext_W64]))
      rfl edges_cov.2.2.1 (fun _ ↦ ⟨hg20, hg21, hg23, hg22, hlt, e24⟩) (fun b hb ↦ hb)⟩)
  · -- the last page: the pages' buffer freed
    have hc1 := cmpEq_spec hc.1
    have hc2 := cmpNe_spec hc.2.1
    rw [hpcap] at hc1
    have hcap : pl.pcap ≠ 0 := fun h0 ↦ by rw [h0] at hc1; simp [Sym.eval] at hc1
    have heq : g 23 = g 22 := by
      have : ¬((Sym.var 23).eval (c40.envAt k g st.data) ≠ (Sym.var 22).eval (c40.envAt k g st.data)) := by
        intro hne
        simp [hne] at hc2
      exact Classical.not_not.mp this
    have hinp := hend heq
    have hbuf : pl.bufL = [(pl.pbuf, 8 * pl.pcap)] := by simp [Plan.bufL, hcap]
    have hrem : remL pl u tr g = (pl.pbuf, 8 * pl.pcap) :: rem48 pl u tr g := by
      unfold remL rem48
      rw [hg22, pageL_end pl (by omega), hbuf]
      rfl
    refine Eventually.mono (free_leaf (A := c40) (B := c48) (S' := w40.S2) (σ := []) (p := 5) (lim := [(0, 0, 8)])
      (blk := (pl.pbuf, 8 * pl.pcap)) (rest := rem48 pl u tr g) (remB := rem48 pl u tr) (GhB := Gh0 u) h hfree hA hR hF
      (remL_sub (g := g) _ (by rw [hrem]; exact List.mem_cons_self ..))
      (fun c hc ↦ remL_sub (g := g) c (by rw [hrem]; exact List.mem_cons_of_mem _ hc)) hrem
      (by rw [← hrem]; exact Fof_nodup_remL hnd g) (fun _ ↦ rfl) (fun _ _ ↦ hg20) he0
      (fun r b n hr i hi ↦ .inl ((h.regions_ent he hr).2 i hi)) hm hpc
      (rsp_base he0 hm w40_rdi.2) ?_ calls_wl.2.2.2.1 (by decide) w40_free (by decide) rfl rfl calls_cov.2.2.2.1)
      fun _ h' ↦ .inl h'
    exact (hm.regs .rdi _ w40_rdi.1).trans hg21

omit [Host] in
theorem notZero_spec [Kraken.Labels] {env : Env} {x : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).not.eval env = b) : b = !decide (x.eval env = 0#64) := by
  subst h
  have := cZero_spec (x := x) (env := env) rfl
  show (!(ProverAsm.Runtime.X64.FinishGrow.cZero x).eval env) = _
  rw [← this]

theorem tr_sub : ∀ b ∈ tr, b ∈ Fof pl u tr := fun _ hb ↦ List.mem_append_right _ hb

theorem tr_nodup (hnd : (Fof pl u tr).Nodup) : tr.Nodup := (List.nodup_append.mp hnd).2.1

theorem rem48_sub {g : Nat → BitVec 64} : ∀ b ∈ rem48 pl u tr g, b ∈ Fof pl u tr := fun b hb ↦ by
  unfold rem48 at hb
  unfold Fof
  simp only [List.mem_append] at hb ⊢
  tauto

theorem Fof_nodup_rem48 (hnd : (Fof pl u tr).Nodup) (g : Nat → BitVec 64) : (rem48 pl u tr g).Nodup := by
  have h28 := Fof_nodup_rem28 hnd g
  unfold rem28 at h28
  unfold rem48
  simp only [List.append_assoc] at h28 ⊢
  exact (List.nodup_append.mp (List.nodup_append.mp h28).2.1).2.1

/-- **`.LBB325_8`** (48): the unconstrained reads' buffer freed when none was read and its capacity is not `0`; to
56. -/
theorem step48 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) (hpl : PlanAt m0 pl tr)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c48
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem48 pl u tr)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c56
      (TailP rt σ0 m0 fr (Fof pl u tr) R (fun _ ↦ True) (fun _ ↦ tr)) g' st2) st := by
  have hg20 : g 20 = u := hA.p.1
  have he : (c48.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : (c48.envAt k g st.data).regions = frameRs m0 ++ [] := by rw [he, List.append_nil]
  have he0 : (c48.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  have hL : ∀ q ∈ c48.dirty, q ∈ dRes := fun q hq ↦ hq
  have htr : ∀ b ∈ tr, b ∈ rem48 pl u tr g := fun b hb ↦ List.mem_append_right _ hb
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w48 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, edge_keep (σ := []) (p := 5) hA hR hm hpc w48_56.1
      (fresh2_none (by decide)) (fun q hq ↦ by simp [c56, mk] at hq) rfl edges_cov.2.2.2.2 (fun _ ↦ trivial)
      htr⟩,
     fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, edge_keep (σ := []) (p := 5) hA hR hm hpc w48_56.2
      (fresh2_none (by decide)) (fun q hq ↦ by simp [c56, mk] at hq) rfl edges_cov.2.2.2.2 (fun _ ↦ trivial)
      htr⟩,
     fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hc1 := cmpEq_spec hc.1
  have hc2 := notZero_spec hc.2.1
  rw [run_load h hA he' hL (by decide) hpl.ucap] at hc1
  have hucap : pl.ucap ≠ 0 := fun h0 ↦ by rw [h0] at hc1; simp [Sym.eval] at hc1
  have hu0 : u = 0 := by
    rw [← hg20]
    have : (Sym.var 20).eval (c48.envAt k g st.data) = 0#64 := by
      by_contra hne
      simp [hne] at hc2
    exact this
  have hur : pl.urL u = [(pl.ubuf, 4 * pl.ucap)] := by simp [Plan.urL, hu0, hucap]
  have hrem : rem48 pl u tr g = (pl.ubuf, 4 * pl.ucap) :: tr := by
    unfold rem48
    rw [hur]
    rfl
  refine free_leaf (A := c48) (B := c56) (S' := w48.S2) (σ := []) (p := 5) (lim := [(0, 0, 8)])
    (blk := (pl.ubuf, 4 * pl.ucap)) (rest := tr) (remB := fun _ ↦ tr) (GhB := fun _ ↦ True) h hfree hA hR hF
    (rem48_sub (g := g) _ (by rw [hrem]; exact List.mem_cons_self ..)) (fun c hc ↦ tr_sub c hc) hrem
    (by rw [← hrem]; exact Fof_nodup_rem48 hnd g) (fun _ ↦ rfl) (fun _ _ ↦ trivial) he0
    (fun r b n hr i hi ↦ .inl ((h.regions_ent he hr).2 i hi)) hm hpc
    (rsp_base he0 hm w48_rdi.2) ?_ calls_wl.2.2.2.2.1 (by decide) w48_free (by decide) rfl rfl calls_cov.2.2.2.2.1
  refine (hm.regs .rdi _ w48_rdi.1).trans ?_
  rw [run_load h hA he' hL (by decide) hpl.ubuf, ofNat_toNat']

/-- **The return** (60): `TailEnd`. -/
theorem step60 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) {F : List (BitVec 64 × Nat)}
    (hR : Framed σ0 S m0 fr R) {Gh : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c60 (TailP rt σ0 m0 fr F R Gh (fun _ ↦ [])) g st) :
    Eventually (step1 Host.exe) (TailEnd rt S σ0 m0 fr F R) st := by
  obtain ⟨-, hdf, hhole, hRd, σ1, hrt, hkl, hsub, -⟩ := hA.p
  have he : (c60.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : (c60.envAt k g st.data).regions = frameRs m0 ++ [] := by rw [he, List.append_nil]
  have hff := h.frame_facts.1
  have hnw0 := (hff _ (List.mem_cons_self ..)).1
  have hnw1 := (hff (reg m0 .rdi, 296) (by simp [frameRs])).1
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w60 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, hso⟩ := hA.exit hm hpc w60_exit
  have hwl : writesWithin w60.S0 [] = true := by
    have hok := w60_exit
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso1 : SameOutside st.data.dmem st'.data.dmem _ := hm.sameOutside_within hA.wf hwl
  have heq : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦ hso1 a fun ⟨q, hq, _⟩ ↦ by cases hq
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine ⟨h1, h2, h3, hso.mono fun q hq ↦ ?_, g, trivial, hm.df.trans hdf,
    hhole.trans (HoleKept.of_sameOutside (m := st.data) (m' := st'.data) hso1 fun a ⟨q, hq, _⟩ ↦ by cases hq),
    hR _ _ hRd fun a _ _ ↦ heq a, σ1,
    hrt.frame hso1 hk (fun a ⟨q, hq, _⟩ ↦ by cases hq) (fun l _ i _ ⟨q, hq, _⟩ ↦ by cases hq), hkl, hsub,
    fun b hb ↦ by cases hb⟩
  rcases hq with hq | hq | hq | hq
  · rw [List.append_nil] at hq
    exact (inLim_dRes he' hnw0 hnw1 (inLim_sub (fun q hq ↦ hq) hq)).elim .inl (fun h' ↦ .inr (.inl h'))
  · exact hq.elim
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

/-- **The pages' loop** from page `i` to 48. -/
theorem loop_run (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) (hpl : PlanAt m0 pl tr)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) :
    ∀ n i (g : Nat → BitVec 64) (st : MachineState), pl.np - i = n →
    At2 k m0 frameSize (Out σ0 S m0 fr) NoH c36 (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh36 pl u i) (remL pl u tr)) g st →
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c48
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem48 pl u tr)) g' st2) st := by
  intro n
  induction n with
  | zero =>
    intro i g st hn hA
    have := hA.p.1.2.2.2.2.1
    omega
  | succ n ih =>
    intro i g st hn hA
    refine Eventually.bind (step36 hp h hfree hpl hR hF hnd hA) fun st2 ⟨g', hA'⟩ ↦ ?_
    refine Eventually.bind (step40 hp h hfree hpl hR hF hnd hA') fun st3 h3 ↦ ?_
    rcases h3 with h48 | ⟨-, g'', hA''⟩
    · exact .done _ h48
    · exact ih (i + 1) g'' st3 (by omega) hA''

omit [Host] in
theorem mem_of_foldl_erase {x : BitVec 64 × Nat} :
    ∀ {F L : List (BitVec 64 × Nat)}, x ∈ F.foldl List.erase L → x ∈ L
  | [], _, h => h
  | _ :: F, _, h => List.mem_of_mem_erase (mem_of_foldl_erase (F := F) h)

omit [Host] in
theorem mem_foldl_erase' {x : BitVec 64 × Nat} :
    ∀ {F L : List (BitVec 64 × Nat)}, x ∈ L → x ∉ F → x ∈ F.foldl List.erase L
  | [], _, hx, _ => hx
  | f :: F, L, hx, hxF => by
    rw [List.foldl_cons]
    exact mem_foldl_erase' (List.mem_erase_of_ne (fun h ↦ hxF (by rw [h]; exact List.mem_cons_self ..)) |>.mpr hx)
      fun h ↦ hxF (List.mem_cons_of_mem _ h)

omit [Host] in
theorem pairwise_of_nodup {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b) → l.Pairwise R
  | [], _, _ => .nil
  | x :: xs, hnd, h => by
    rw [List.nodup_cons] at hnd
    refine List.Pairwise.cons (fun b hb ↦ h x (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)
      fun e ↦ hnd.1 (e ▸ hb)) (pairwise_of_nodup hnd.2 fun a ha b hb ↦ h a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb))

/-- **`.LBB325_11`** (56): `drop_glue::<Trace>` on the run's trace (`exec + 56`); to 60. -/
theorem step56 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hdt : DropTraceSpecH rt Sc) (hpl : PlanAt m0 pl tr)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c56
      (TailP rt σ0 m0 fr (Fof pl u tr) R (fun _ ↦ True) (fun _ ↦ tr)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c60
      (TailP rt σ0 m0 fr (Fof pl u tr) R (fun _ ↦ True) (fun _ ↦ [])) g' st2) st := by
  have he : (c56.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : (c56.envAt k g st.data).regions = frameRs m0 ++ [] := by rw [he, List.append_nil]
  have he0 : (c56.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  have hrun : (reg m0 .rdx, 296) ∈ objs m0 := by simp [objs]
  obtain ⟨hnwr, hentr⟩ := h.obj_ent hrun
  have htrd := tr_nodup hnd
  have htrF : ∀ b ∈ tr, b ∈ fr := fun b hb ↦ hF b (tr_sub b hb)
  obtain ⟨t, bc, n, hT⟩ := hpl.trace
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w56 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp := rsp_base he0 hm w56_rdi.2
  have hrdi : reg st1.data .rdi = off (reg m0 .rdx) 56 := by
    refine (hm.regs .rdi _ w56_rdi.1).trans ?_
    show (c56.envAt k g st.data).base 2 + BitVec.ofInt 64 56 = _
    rw [Env.base_eq (b := reg m0 .rdx) (n := 296) (by rw [he]; rfl)]
    rfl
  -- the run's bytes at the call: as at the entry
  have hso1 := hm.sameOutside_within hA.wf calls_wl.2.2.2.2.2
  have hrunb : ∀ j < 296, st1.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 j) =
      m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hso1 _ fun hin ↦ ?_]
    · exact obj_same h hA he' (fun q hq ↦ hq) (.inl rfl) hj
    obtain ⟨i, hi, hie⟩ := inLim_frame0 h he0 (by decide) hin
    exact ((h.callerObjs _ hrun).2.2 j hj).2 (hie ▸ scratchRet_frame h.rt h.hS0 hi)
  refine drop_leaf (A := c56) (B := c60) (S' := w56.S0) (σ := []) (p := 5) (lim := [(0, 0, 8)]) (bs := tr) (rest := [])
    (remB := fun _ ↦ []) (GhB := fun _ ↦ True) (l := dropTraceLabel)
    (Pc := fun σ1 m ↦ DropTracePre rt Sc σ1 m ∧ traceBlocks m.dmem (reg m .rdi) = tr)
    (Qc := fun σ1 m m' ↦ DropTracePostH rt Sc σ1 m m') h hA hR (fun b hb ↦ hF b hb) (fun b hb ↦ tr_sub b hb)
    (fun c hc ↦ by cases hc) (List.append_nil _).symm (by rw [List.append_nil]; exact htrd) (fun _ ↦ rfl)
    (fun _ _ ↦ trivial) he0 (fun r b n hr i hi ↦ .inl ((h.regions_ent he hr).2 i hi)) hm hpc hrsp
    (fun σ1 m hm' ↦ hdt σ1 m hm'.1) ?_ ?_ calls_wl.2.2.2.2.2 (by decide) w56_ok (by decide) rfl rfl
    calls_cov.2.2.2.2.2
  · -- `drop_glue::<Trace>`'s precondition
    intro σ1 hrt hdf hrem hown
    rw [List.append_nil] at hrem
    have hla := hrt.2.2.1
    -- the trace and its blocks as at the entry
    have hT1 := TraceAt.congr hT (d' := st1.data.dmem) fun q hq ↦ by
      rcases hq with hq | ⟨b, hb, hq⟩
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        rw [addr_add]
        exact hrunb (56 + j) (by omega)
      · rw [← hpl.tr] at hb
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact (hrem b hb).2 j hj
    have hbs : traceBlocks st1.data.dmem (reg st1.data .rdi) = tr := by rw [hrdi, hT1.2, hpl.tr]
    -- a byte of the trace's 224 is the function's
    have hent : ∀ j < 224, Ent σ0 S m0 fr (off (reg m0 .rdx) 56 + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [addr_add]
      exact hentr (56 + j) (by omega)
    have hnw224 : NoWrap (off (reg m0 .rdx) 56) 224 := by
      have hnwr' : (reg m0 .rdx).toNat + 296 ≤ 2 ^ 64 := hnwr
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    -- a callee's stack byte is on the function's
    have hstk : ∀ x, InRange (rspOf st1.data - BitVec.ofNat 64 Sc) (Sc + 8) x → scratchRet m0 S x :=
      fun x hx ↦ scratchRet_callee h.rt h.hS hrsp hx
    have hoffB : ∀ b ∈ tr, OffStack st1.data Sc b.1 b.2 := fun b hb ↦ by
      obtain ⟨-, hnwb, -, -, hpos, -⟩ := hla.2.2 b (hrem b hb).1
      refine ⟨hnwb, apart_of_bytes hpos (by omega) fun i hi j hj e ↦ h.frStack _ (hstk _ ?_) ⟨b, htrF b hb,
        inRange_add hi⟩⟩
      rw [e]
      exact inRange_add hj
    have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hmap224 : Mapped st1.data.dmem (reg st1.data .rdi) 224 := by
      rw [hrdi]
      exact fun j hj ↦ hk01 _ (hent j hj).1
    refine ⟨⟨hrt, hdf, ⟨t, bc, n, by rw [hrdi]; exact hT1.1⟩, hmap224, ?_, fun b hb ↦ ?_⟩, hbs⟩
    · rw [hbs, hrdi]
      refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun b hb ↦ ?_) (pairwise_of_nodup htrd fun a ha b hb hne ↦ ?_)⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨⟨hnw224, apart_of_bytes (by show 0 < 224; decide) (by omega) fun i hi j hj e ↦
            ((h.callerObjs _ hrun).2.2 (56 + i) (by omega)).2 ?_⟩, fun i hi ho ↦ ?_, fun l hl i hi hin ↦ ?_⟩
          · rw [← addr_add, e]
            exact hstk _ (inRange_add hj)
          · rcases hown _ ho with h' | h' | h'
            · exact not_ent (.inl h') (hent i hi)
            · exact not_ent (.inr (.inl h')) (hent i hi)
            · exact not_ent (.inr (.inr h')) (hent i hi)
          · exact h.got _ hrun l hl i hi (InRange.of_off hnwr (by omega) hin)
        · obtain ⟨-, hnwb, -, -, hpos, -⟩ := hla.2.2 r (hrem r hr).1
          exact ⟨hoffB r hr, fun i hi ↦ hla.1 r (hrem r hr).1 i hi, hrt.2.2.2.2.1.2.1 r (hrem r hr).1⟩
      · obtain ⟨-, -, -, -, hpos, -⟩ := hla.2.2 b (hrem b hb).1
        exact apart_of_bytes (by show 0 < 224; decide) hpos fun i hi j hj e ↦
          h.frObjs _ ⟨b, htrF b hb, inRange_add hj⟩ ⟨_, hrun,
            by rw [← e, addr_add]; exact inRange_add (show 56 + i < 296 by omega)⟩
      · exact pairwise_of_mem (fun _ _ h' ↦ by unfold Apart at *; omega) hla.2.1 (hrem a ha).1 (hrem b hb).1 hne
    · rw [hbs] at hb
      obtain ⟨hmap, hnwb, -⟩ := hla.2.2 b (hrem b hb).1
      exact ⟨(hrem b hb).1, hmap, hnwb⟩
  · -- its return
    intro σ1 d2 ⟨_, hbs⟩ ⟨σ', hpost, hlv, hhk, hdf2⟩
    rw [hbs] at hpost hlv
    exact ⟨σ', hpost, hhk, hdf2, fun b hb ↦ mem_of_foldl_erase (by rw [← hlv]; exact hb),
      fun b hb hbn ↦ by rw [hlv]; exact mem_foldl_erase' hb hbn⟩

/-- **The drop tail from `.LBB325_3`** (28) to the return. -/
theorem tail_run28 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc)
    (hdt : DropTraceSpecH rt Sc) (hpl : PlanAt m0 pl tr) (hR : Framed σ0 S m0 fr R)
    (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c28
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem28 pl u tr)) g st) :
    Eventually (step1 Host.exe) (TailEnd rt S σ0 m0 fr (Fof pl u tr) R) st := by
  have from48 : ∀ st2, (∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c48
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem48 pl u tr)) g' st2) →
      Eventually (step1 Host.exe) (TailEnd rt S σ0 m0 fr (Fof pl u tr) R) st2 := fun st2 ⟨g2, h2⟩ ↦
    Eventually.bind (step48 hp h hfree hpl hR hF hnd h2) fun st3 ⟨g3, h3⟩ ↦
      Eventually.bind (step56 hp h hdt hpl hR hF hnd h3) fun st4 ⟨g4, h4⟩ ↦ step60 hp h hR h4
  refine Eventually.bind (step28 hp h hfree hpl hR hF hnd hA) fun st2 h2 ↦ ?_
  rcases h2 with h48 | ⟨g2, h36⟩
  · exact from48 st2 h48
  · exact Eventually.bind (loop_run hp h hfree hpl hR hF hnd _ 0 g2 st2 rfl h36) from48

/-- **The drop tail from `.LBB325_2`** (25) to the return. -/
theorem tail_run25 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc)
    (hdt : DropTraceSpecH rt Sc) (hpl : PlanAt m0 pl tr) (hR : Framed σ0 S m0 fr R)
    (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) (hk0 : pl.kcap ≠ 0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c25
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem25 pl u tr)) g st) :
    Eventually (step1 Host.exe) (TailEnd rt S σ0 m0 fr (Fof pl u tr) R) st :=
  Eventually.bind (step25 hp h hfree hpl hR hF hnd hk0 hA) fun _ ⟨_, h2⟩ ↦
    tail_run28 hp h hfree hdt hpl hR hF hnd h2

end

end

#guard_axioms tail_run25

end ProverX64V3Clmul.Shim.ProveExec.G0
