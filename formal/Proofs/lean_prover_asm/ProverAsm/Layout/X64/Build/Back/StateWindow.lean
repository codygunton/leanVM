module

public import ProverAsm.Layout.X64.Build.Back.Tables
public import ProverAsm.Layout.X64.Build.Back.Free
public import ProverAsm.Layout.X64.Build.Back.BcFacts
public import ProverAsm.Model.Witness.Columns.Order
public import ProverAsm.Layout.X64.Build.D3.From3
public import ProverAsm.Contract.Prove.ReadyState
public import ProverAsm.Contract.Prove.ColdRun
import ProverAsm.Heavy

/-!
# The window of the KECCAK states at 1856 (x86-64)

At directive 1856 the build has allocated the committed stack and split it into the columns' windows, and the writer of
the KECCAK states has not run. `StateWindow` lists what holds there: the frame's words, the runtime and the pool, the
lanes of the steps, and the window of `q_keccak` in the stack, apart from the window of each other column.

- `split_placed`, `split_unplaced`: the window of a column is its placement's part of the stack, or empty.
- `state_window`: the cut at 1856 has a `StateWindow`; `cold_window`: with no pool, a `ColdWindow`.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage (PoolPlaced PoolPlaces gPowBlocks_same ColdAt ImageLink ImageOffFrame
    proveImage Obj setupObj_in setup_sub_prove
  coldScratch shared_one)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier

set_option Elab.async false

/-! ## The windows of `split_stack` -/

public section

/-- The window that `carve` gives column `c`, when `Q` is its only placement in the list. -/
theorem carve_at {n c : Nat} {Q : Placement} : ∀ {l : List (Nat × Placement)} {wins wins' : Array Win} {p p' : Nat},
    carve n l wins p = some (wins', p') → c < wins.size → (∀ q, (c, q) ∈ l → q = Q) →
    ((c, Q) ∈ l ∨ wins.getD c Win.empty = ⟨.stack, Q.index, 2 ^ Q.variableCount⟩) →
    wins'.getD c Win.empty = ⟨.stack, Q.index, 2 ^ Q.variableCount⟩
  | [], _, _, _, _, h, _, _, hm => by
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact hm.resolve_left List.not_mem_nil
  | (i, q) :: l, wins, wins', p, p', h, hc, hq, hm => by
    unfold carve at h
    split at h
    · rename_i hp
      refine carve_at h (by rwa [Array.size_set!]) (fun q hx ↦ hq q (List.mem_cons_of_mem _ hx)) ?_
      by_cases hi : c = i
      · subst hi
        obtain rfl := hq q List.mem_cons_self
        exact .inr (by rw [getD_set hc, ite_eq_left rfl, ← hp.1])
      · rcases hm with hm | hm
        · rcases List.mem_cons.1 hm with hm | hm
          · exact absurd (Prod.mk.inj hm).1 hi
          · exact .inl hm
        · refine .inr ?_
          by_cases his : i < wins.size
          · rwa [getD_set his, ite_eq_right hi]
          · rwa [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
    · cases h

/-- `carve` leaves the window of a column that is not in the list. -/
theorem carve_out {n c : Nat} : ∀ {l : List (Nat × Placement)} {wins wins' : Array Win} {p p' : Nat},
    carve n l wins p = some (wins', p') → (∀ q, (c, q) ∉ l) → wins'.getD c Win.empty = wins.getD c Win.empty
  | [], _, _, _, _, h, _ => by
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | (i, q) :: l, wins, wins', p, p', h, hq => by
    unfold carve at h
    split at h
    · rw [carve_out h fun q hx ↦ hq q (List.mem_cons_of_mem _ hx)]
      have hi : c ≠ i := fun hi ↦ hq q (hi ▸ List.mem_cons_self)
      by_cases his : i < wins.size
      · rw [getD_set his, ite_eq_right hi]
      · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
    · cases h

variable {b b' : Bufs} {pl : List (Option Placement)} {wins : Array Win} {c : Nat}

theorem empty_getD (n c : Nat) : (Array.replicate n Win.empty).getD c Win.empty = Win.empty := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- **The window of a placed column** is its placement's part of the stack. -/
theorem split_placed (h : splitStack b pl = some (b', wins)) {Q : Placement} (hc : pl.getD c none = some Q) :
    wins.getD c Win.empty = ⟨.stack, Q.index, 2 ^ Q.variableCount⟩ := by
  unfold splitStack at h
  split at h
  · rename_i w p hw
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hlt : c < pl.length := Classical.byContradiction fun hn ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hc
      cases hc
    refine carve_at hw (by rwa [Array.size_replicate]) (fun q hq ↦ ?_) (.inl ?_)
    · have := mem_placed hq
      rw [hc] at this
      exact (Option.some.inj this).symm
    · refine (placedOrder_perm pl).mem_iff.2 (List.mem_filterMap.2 ⟨(some Q, c), List.mem_zipIdx_iff_getElem?.2 ?_,
        rfl⟩)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hc
      rw [List.getElem?_eq_getElem hlt, hc]
  · cases h

/-- The window of a column with no placement is empty. -/
theorem split_unplaced (h : splitStack b pl = some (b', wins)) (hc : pl.getD c none = none) :
    wins.getD c Win.empty = Win.empty := by
  unfold splitStack at h
  split at h
  · rename_i w p hw
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [carve_out hw fun q hq ↦ ?_, empty_getD]
    have := mem_placed hq
    rw [hc] at this
    cases this
  · cases h

/-- Two parts of the stack that share no slot. -/
theorem off_cases {i n j k : Nat} (hn : 0 < n) (hk : 0 < k) (h : Off ⟨.stack, i, n⟩ ⟨.stack, j, k⟩) :
    i + n ≤ j ∨ j + k ≤ i := by
  by_contra hx
  exact h .stack (max i j) ⟨rfl, by simp only; omega, by simp only; omega⟩ ⟨rfl, by simp only; omega, by
      simp only; omega⟩

/-- Two parts of a buffer of `N` words that share no word. -/
theorem slots_apart {q : BitVec 64} {N i n j k : Nat} (hN : q.toNat + 8 * N ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (hi : i + n ≤ N) (hj : j + k ≤ N) (h : i + n ≤ j ∨ j + k ≤ i) :
    Apart (off q (8 * i)) (8 * n) (off q (8 * j)) (8 * k) := by
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

end

/-! ## The state -/

@[expose] public section

/-- The log of the rounded number of KECCAK steps. -/
abbrev rowsLog (a : BuildArgs) : Nat := nStepsLog a.blocks.size

/-- The words of the committed states: 50 a step. -/
def windowWords (a : BuildArgs) : Nat := 50 * 2 ^ rowsLog a

/-- The window's address, from its slot. -/
def windowBase (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 1680)

/-- The committed stack's address, from its slot. -/
def stackBuf (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 448)

/-- What the writer uses: the window, and the buffer of the steps' lanes if it has one. -/
def windowRegions (a : BuildArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  (windowBase m, 8 * windowWords a) :: (if a.blocksCap = 0 then [] else [(a.blocksBuf, 200 * a.blocksCap)])

/-- All that the code at 1856 uses: the stack and the frame, and the writer's regions. -/
def windowAll (S : Nat) (a : BuildArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  (rspOf m - BitVec.ofNat 64 S, S + 2888) :: windowRegions a m

/-- **The part of the window that names no pool**: the frame's words, the runtime, the lanes and the column's window. -/
structure WindowCore [Host] (rt : Runtime) (S : Nat) (σ0 σ : RtState) (a : BuildArgs) (m0 m : MachineData) : Prop where
  height : a.layout.taus.toList.getD opKeccak 0 = rowsLog a
  nine : 9 ≤ rowsLog a
  rowsLe : a.blocks.size ≤ 2 ^ rowsLog a
  tasksLe : (a.blocks.size + 511) / 512 ≤ 2 ^ rowsLog a / 512
  rsp : rspOf m = rspOf m0
  runtime : RtPre rt S σ m
  frame : OwnFrame σ 2888 m
  apart : ∀ r ∈ windowRegions a m, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 (rspOf m) 2888
  threads : SameThreads σ0 σ
  buf : frameWord m 912 = a.blocksBuf.toNat
  cap : frameWord m 1256 = a.blocksCap
  len : frameWord m 1336 = a.blocks.size
  lenLe : a.blocks.size ≤ a.blocksCap
  lanes : ∀ i (hi : i < a.blocks.size) l (hl : l < 25),
    WordAt m.dmem (off a.blocksBuf (200 * i + 8 * l)) 8 (a.blocks[i][l]).toNat
  lanesLive : 0 < a.blocksCap → (a.blocksBuf, 200 * a.blocksCap) ∈ σ.live
  stackLen : committedLen a.layout.shape.mu a.layout.shape.nLanes = some (frameWord m 904)
  stackLive : (stackBuf m, 8 * frameWord m 904) ∈ σ.live
  stackNew : (stackBuf m, 8 * frameWord m 904) ∉ σ0.live
  stackLe : 8 * frameWord m 904 ≤ 2 ^ 63 - 8
  words : frameWord m 232 = windowWords a
  depth : frameWord m 304 = 12
  log : frameWord m 296 = rowsLog a
  rbp : (reg m .rbp).toNat = 2 ^ rowsLog a
  rbx : (reg m .rbx).toNat = 2 ^ rowsLog a / 512
  r15 : (reg m .r15).toNat = (a.blocks.size + 511) / 512
  noWrap : NoWrap (windowBase m) (8 * windowWords a)
  mapped : Mapped m.dmem (windowBase m) (8 * windowWords a)
  aligned : (windowBase m).toNat % 8 = 0
  offLanes : 0 < a.blocks.size → Apart (windowBase m) (8 * windowWords a) a.blocksBuf (200 * a.blocks.size)
  column : ∃ Q : Placement, a.layout.placements.getD qkeccak none = some Q ∧
    windowBase m = off (stackBuf m) (8 * Q.index) ∧ windowWords a ≤ 2 ^ Q.variableCount ∧
    Q.index + 2 ^ Q.variableCount ≤ frameWord m 904 ∧
    (windowWords a < 2 ^ Q.variableCount → Apart (windowBase m) (8 * windowWords a)
      (off (windowBase m) (8 * windowWords a)) (8 * (2 ^ Q.variableCount - windowWords a))) ∧
    ∀ c (Q' : Placement), c ≠ qkeccak → a.layout.placements.getD c none = some Q' →
      Apart (windowBase m) (8 * windowWords a) (off (stackBuf m) (8 * Q'.index)) (8 * 2 ^ Q'.variableCount)

/-- **The state at 1856**, the runtime at `σ`, since 118 with the runtime at `σ0` and memory `m0`. -/
structure StateWindow [Host] (rt : Runtime) (S : Nat) (σ0 σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (m0 m : MachineData) : Prop extends WindowCore rt S σ0 σ a m0 m where
  ready : PoolReady σ T pool wp cell sc m.dmem
  places : 2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem
  placed : PoolPlaced σ T pool wp cell sc m.dmem
  scratch : ScratchPre T sc (windowAll S a m)
  offPool : BlocksOffPool σ pool wp T sc.tbs m.dmem (windowAll S a m)

/-- **The window at 1856 when no pool is set up**, `n` threads detected: std's part is as at the start (`ColdAt`), and
the dispatcher's scratch is off the stack, the frame, the window and the lanes. -/
structure ColdWindow [Host] (rt : Runtime) (S : Nat) (σ0 σ : RtState) (n : Nat) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat)
    (a : BuildArgs) (m0 m : MachineData) : Prop extends WindowCore rt S σ0 σ a m0 m where
  topology : TopologyAt n m.dmem
  cold : ColdAt proveImage rt σ tb off line m
  scratch : ScratchPre 1 (coldScratch tb off line) (windowAll S a m)

end

public section

section
variable [Host] {cold : Option Nat} {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec
    64} {sc : Scratches}
  {a : BuildArgs} {cd : Nat} {m0 d : MachineData} {l : Nat → BitVec 64 × Nat} {freed : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {st : MachineState} {q : BitVec 64}

omit [Host] in
/-- A byte of the frame, from the frame's base on. -/
theorem rsp_frag {m : MachineData} (hq : InRange (rspOf m) 2888 q) : Fragment.InFrag m 2888 q := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  have := inR (n := 2888 + 8) (Fragment.fragBase m) (show i + 8 < 2888 + 8 by omega)
  rwa [Fragment.fragBase_add m (Nat.le_add_left 8 i), Nat.add_sub_cancel] at this

omit [Host] in
/-- **What the pool's threads may write after a dispatch** they could write, or the pool used, before it. -/
theorem late_back [Kraken.Labels] (hD : DispatchRt rt σ0 σ pool wp cell T sc freed l m0 d)
    (hq : PoolLate σ pool wp T sc.tbs d.dmem q) : PoolLate σ0 pool wp T sc.tbs m0.dmem q := by
  obtain ⟨-, -, -, hpm, -, -, -, hth⟩ := hD
  rcases hq with hq | ⟨hT, hq⟩
  · rcases hpm q hq with hx | ⟨i, h0, hi, hx⟩
    · exact .inl hx
    · exact .inr ⟨hq.1, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩
  · refine .inr ⟨hT, ?_⟩
    unfold LateMem StartMem at hq ⊢
    rwa [hth.2] at hq

/-- A byte that the build's code may use for a caller's block or a new one: off the stack, the frame, the pool and the
scratches of the start. -/
structure FreeByte (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (q : BitVec 64) : Prop where
  stack : ¬ scratchRet m0 S q
  frame : ¬ Fragment.InFrag m0 2888 q
  pool : ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q
  regions : ¬ InRegions (sc.regions T) q

/-- A byte of a block that the build gives back. -/
theorem free_taken (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {b : BitVec 64 × Nat} (hb : b ∈ a.taken) (hq : InRange b.1 b.2 q) : FreeByte S σ0 T pool wp cell sc m0 q := by
  obtain ⟨t1, t2, t3, -, -⟩ := taken_byte h hS8 ⟨b, hb, hq⟩
  exact ⟨t2, t3, t1, fun hx ↦ h.scratchPre q hx
    ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)), hq⟩⟩

/-- A byte of a block that was handed out since the start and is no worker's line. -/
theorem free_new (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ d)
    {b : BitVec 64 × Nat} (hf : ProverAsm.Commit.X64.Keep.FreshK σ0 σ m0 b d) (h0 : 0 < b.2)
    (hsome : ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → (m0.dmem.get? q).isSome)
    (hq : InRange b.1 b.2 q) : FreeByte S σ0 T pool wp cell sc m0 q := by
  have hl : LooseA σ0 T sc a m0 q := by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact loose_mono P.sub (looseF_own (fr := []) (hf.2.2.2.2 i hi))
  refine ⟨fun hx ↦ (stack_firm h hx).2 hl, fun hx ↦ (frame_firm h hS8 (.inl hx)).2 hl,
    fun hx ↦ (pool_firm h hx (hsome _ hx)).1 hl, fun ⟨r, hr, hx⟩ ↦ ?_⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hi := List.mem_range.1 hi
  rcases List.mem_cons.1 hr with rfl | hr
  · exact (word_firm h hi (.inl hx)).2 hl
  · obtain rfl := List.mem_singleton.1 hr
    have hlv := (P.tls i hi).2.1 (line_pos hx)
    exact fresh_ne h hf h0 hi (ProverAsm.Contract.Prove.EntryImage.live_eq P.rt.1.2.1 hf.1 hlv hq hx)

/-- A byte of the stack or the frame is off the pool and the scratches of the start. -/
theorem free_stack (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hq : InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 2888) q) :
    ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧ ¬ InRegions (sc.regions T) q := by
  have hs : scratchRet m0 S q ∨ Fragment.InFrag m0 2888 q := by
    by_cases hx : scratchRet m0 S q
    · exact .inl hx
    · refine .inr (rsp_frag ?_)
      have h1 := h.rtPre.1.1
      have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
      have e := Fragment.sub_toNat (x := rspOf m0) (n := S) h1
      have hn : (rspOf m0).toNat - S + (S + 2888) = (rspOf m0).toNat + 2888 := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel h1]
      rw [Sym.inRange_iff (by rw [e, hn]; exact h2), e, hn] at hq
      unfold scratchRet at hx
      rw [Sym.inRange_iff (by rw [e]; omega), e] at hx
      rw [frame_iff h]
      omega
  rcases hs with hs | hs
  · exact ⟨fun hb ↦ (pool_byte h hb).2.1 hs, h.frame.stackScratch hs⟩
  · exact ⟨fun hb ↦ (pool_byte h hb).2.2.1 hs, (h.frame.byte hs).2⟩

/-- **The runtime's precondition** at the function's own RSP. -/
theorem past_pre (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ d)
    (hrsp : rspOf d = rspOf m0) : RtPre rt S σ d := by
  have hst := h.rtPre.1
  have e : ∀ {q}, scratchRet d S q → scratchRet m0 S q := fun hx ↦ by
    unfold scratchRet at hx ⊢
    rwa [hrsp] at hx
  have nl : ∀ {q}, scratchRet m0 S q → ¬ LooseF σ0 T sc [] m0 q := fun hx hl ↦
    (stack_firm h hx).2 (loose_mono P.sub hl)
  refine ⟨⟨by rw [hrsp]; exact hst.1, by rw [hrsp]; exact hst.2.1, fun i hi ↦ ?_⟩, P.rt.1.1, P.rt.1.2.1,
    fun q hq ho ↦ nl (e hq) (P.own q ho), P.rt.1.2.2, fun s hs i hi hx ↦ h.rtPre.2.2.2.2.2 s hs i hi (e hx)⟩
  rw [hrsp]
  exact P.kept _ (nl (inR _ hi)) (hst.2.2 i hi)

/-- **The frame** at a later point. -/
theorem past_frame (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ d)
    (hrsp : rspOf d = rspOf m0) : OwnFrame σ 2888 d := by
  have fb : ∀ {q}, Fragment.InFrag d 2888 q → Fragment.InFrag m0 2888 q := fun hx ↦ by
    unfold Fragment.InFrag Fragment.fragBase at hx ⊢
    rwa [hrsp] at hx
  refine ⟨by rw [hrsp]; exact h.frame.1, by rw [hrsp]; exact h.frame.2.1,
    fun i hi ↦ (P.inFrag h hS8 (fb (rsp_frag (inR _ hi)))).2.2, fun i hi ↦ (P.inFrag h hS8 (fb (inR _ hi))).1,
    GotApart.of_bytes fun q hq ↦ (P.inFrag h hS8 (fb hq)).2.1, ?_⟩
  have : StackOffLive σ (Fragment.fragBase m0) (2888 + 8) := fun b hb ↦ by
    by_cases h0 : b ∈ σ0.live
    · exact h.frame.stackOffLive b h0
    · obtain ⟨-, hn, -, -, hp, -⟩ := P.rt.1.2.1.2.2 b hb
      exact Fragment.apart_of_disjoint hp (Nat.succ_pos _) hn h.frame.noWrap fun q hq hx ↦
        (frame_firm h hS8 (.inl hx)).2 (loose_mono P.sub (P.new b hb h0 q hq))
  unfold Fragment.fragBase at this
  rwa [← hrsp] at this

/-- **The part of the window that names no pool**, for a pool that is ready or not set up. `hsome`: what the pool and
its threads use is data memory. -/
theorem window_core (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hS8 : 8 ≤ S)
    (hsome : ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → (m0.dmem.get? q).isSome)
    (hA : AtT cd m0 c1856 (S3.PD cold rt S σ0 T pool wp cell sc a cd tb m0) g st) :
    ∃ σ, WindowCore rt S σ0 σ a m0 st.data ∧
      PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ st.data
          ∧
      ∀ r ∈ windowAll S a st.data, ∀ q, InRange r.1 r.2 q → ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧
          ¬ InRegions (sc.regions T) q := by
  obtain ⟨L, hR, hx⟩ := hA.p
  have hV : PV cold rt S σ0 T pool wp cell sc a cd tb m0 noX g st.data := by
    rcases hx with ⟨-, -, hV⟩ | ⟨-, -, hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, -⟩
    · exact hV
    · exact ⟨hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, trivial⟩
  obtain ⟨hB, b, wins, w1, -, w3, w4, σ, ba, P, hb, -⟩ := hV
  obtain rfl := hR.log
  have hs2 := (blocks_len h hB.base).2
  have p57 : 2 ^ rowsLog a ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) hR.small
  have p0 : 0 < 2 ^ rowsLog a := Nat.two_pow_pos _
  have hrsp : rspOf st.data = rspOf m0 := rsp_cut hA rfl rfl
  have tau : a.layout.taus.toList.getD opKeccak 0 = rowsLog a := Nat.pow_right_injective (Nat.le_refl 2) hR.steps
  -- the frame's words
  have r0 : (c1856.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
  have wd : ∀ {c : Nat} {v : Sym} {x : BitVec 64}, 8 ≤ c → (⟨0, c, 8, v⟩ : Write) ∈ c1856.words →
      v.eval (c1856.envAt cd g st.data) = x → frameWord st.data (c - 8) = x.toNat := fun {c v x} hc hw hv ↦ by
    have := D1.word_at hA hw r0 hv
    rw [Fragment.fragBase_add m0 hc, ← hrsp] at this
    exact this.2
  obtain ⟨-, -, ⟨-, -, -, hbl⟩, hcap, -⟩ := id h.args
  obtain ⟨⟨cap, c1, c2, c3, c4, -⟩, hln⟩ := hbl hL
  have hcap := hcap hL
  have ecap : cap = a.blocksCap := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1).2.symm.trans
    (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
  subst ecap
  have hσ := hB.base.2.2.2.2.1
  have h28 : g 28 = a.blocksBuf := by
    rw [hσ 28 (by omega) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 28 = .load 2 8 8 from rfl]
    have : (Sym.load 2 8 8).eval (c0.envAt cd (startG (tb + addrOf inTaskDtpoffLabel) m0) m0) = _ :=
      ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c2)
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h27 : g 27 = BitVec.ofNat 64 a.blocksCap := by
    rw [hσ 27 (by omega) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 27 = .load 2 0 8 from rfl]
    refine ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' ?_
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1
    rwa [← off_zero (proveBuildLoc.blocks m0)] at this
  have f904 : frameWord st.data 904 = (g 94).toNat :=
    wd (c := 912) (v := .var 94) (by decide) (by decide +kernel) rfl
  have f448 : stackBuf st.data = g 95 := by
    unfold stackBuf
    rw [show frameWord st.data 448 = (g 95).toNat from
      wd (c := 456) (v := .var 95) (by decide) (by decide +kernel) rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have f1680 : windowBase st.data = g 204 := by
    unfold windowBase
    rw [show frameWord st.data 1680 = (g 204).toNat from
      wd (c := 1688) (v := .var 204) (by decide) (by decide +kernel) rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the committed stack's block
  have hw3 : windowWords a ≤ (wins.getD qkeccak Win.empty).len := by
    have := w3
    rwa [hR.steps, qkeccakSlots_eq] at this
  have hw0 : 0 < windowWords a := Nat.mul_pos (by decide) p0
  obtain ⟨Q, hQ⟩ : ∃ Q, a.layout.placements.getD qkeccak none = some Q := by
    cases hc : a.layout.placements.getD qkeccak none with
    | some Q => exact ⟨Q, rfl⟩
    | none =>
      rw [split_unplaced w1 hc] at hw3
      exact absurd hw3 (Nat.not_le.2 hw0)
  have hWin := split_placed w1 hQ
  have hwin := (split_win w1 qkeccak).2
  rw [hWin, show (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat by simp [bufs0]] at hwin
  rw [hWin] at hw3
  replace w4 : g 204 = off (g 95) (8 * Q.index) := by
    have := w4
    rwa [show (5 : Nat) = qkeccak from rfl, hWin] at this
  simp only at hwin hw3
  have hqm : (g 95, 8 * (g 94).toNat) ∈ blocksE g ba b := by
    unfold blocksE BufAddrs.blocks
    rw [← hb.q, ← split_size w1]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ List.mem_cons_self))))
  have h94 : 0 < 8 * (g 94).toNat := by omega
  have hqf := hb.fresh _ hqm h94
  have hqn : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := hqf.2.2.2.1
  have hcolq : ∀ q, InRange (g 204) (8 * windowWords a) q → InRange (g 95) (8 * (g 94).toNat) q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [w4, add_ofNat_add]
    exact inR _ (by omega)
  have h204 : (g 204).toNat = (g 95).toNat + 8 * Q.index := by
    rw [w4]
    exact toNat_add_ofNat _ _ (by omega)
  have hcn : NoWrap (g 204) (8 * windowWords a) := by
    unfold NoWrap
    rw [h204]
    omega
  -- the lanes' block
  have htk : 0 < a.blocksCap → (a.blocksBuf, 200 * a.blocksCap) ∈ a.taken := fun h0 ↦ by
    simp [BuildArgs.taken, Nat.pos_iff_ne_zero.1 h0]
  have hlv : 0 < a.blocksCap → (a.blocksBuf, 200 * a.blocksCap) ∈ σ.live := fun h0 ↦ by
    rcases P.live_or (taken_live h (htk h0)) with hx | hx | hx
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
      exact absurd he.symm (taken_line h (htk h0) (List.mem_range.1 hi))
    · exact absurd hx List.not_mem_nil
    · exact hx
  have hsame : ∀ q, 0 < a.blocksCap → InRange a.blocksBuf (200 * a.blocksCap) q →
      st.data.dmem.get? q = m0.dmem.get? q := fun q h0 hq ↦ by
    have hf := free_taken h hS8 (htk h0) hq
    have hla := h.rtPre.2.2.1
    refine byte_same h hS8 P (BarFix.mapped (hla.2.2 _ (taken_live h (htk h0))).1 hq) (fun ho ↦ ?_) hf.stack
      (fun hx ↦ hf.pool (late_bytes hx)) hf.regions (fun hx ↦ hf.frame (rsp_frag hx))
      (taken_byte h hS8 ⟨_, htk h0, hq⟩).2.2.2.1 fun ⟨r, hr, _⟩ ↦ List.not_mem_nil hr
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact hla.1 _ (taken_live h (htk h0)) i hi ho
  -- the writer's regions
  have hreg : ∀ r ∈ windowRegions a st.data, 0 < r.2 ∧ NoWrap r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → FreeByte S σ0 T pool wp cell sc m0 q := fun r hr ↦ by
    unfold windowRegions at hr
    rw [f1680] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨by simp only; omega, hcn, fun q hq ↦ free_new h hS8 P hqf h94 hsome (hcolq q hq)⟩
    · split at hr
      · exact absurd hr List.not_mem_nil
      · rename_i h0
        have h0 := Nat.pos_iff_ne_zero.2 h0
        obtain rfl := List.mem_singleton.1 hr
        obtain ⟨-, hn, -, -, hp, -⟩ := h.rtPre.2.2.1.2.2 _ (taken_live h (htk h0))
        exact ⟨hp, hn, fun q hq ↦ free_taken h hS8 (htk h0) hq⟩
  have hall : ∀ r ∈ windowAll S a st.data, ∀ q, InRange r.1 r.2 q →
      ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧ ¬ InRegions (sc.regions T) q := fun r hr q hq ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · rw [hrsp] at hq
      exact free_stack h hq
    · have := (hreg r hr).2.2 q hq
      exact ⟨this.pool, this.regions⟩
  have hpre := past_pre h P hrsp
  have hfr := past_frame h hS8 P hrsp
  have hnum := rows_eval (E := c1856.envAt cd g st.data) hR.n hs2 rfl
  refine ⟨σ, {
    height := tau
    nine := hR.nine
    rowsLe := hR.le
    tasksLe := ?_
    rsp := hrsp
    runtime := hpre
    frame := hfr
    apart := fun r hr ↦ ?_
    threads := P.threads
    buf := wd (c := 920) (v := .var 28) (by decide) (by decide +kernel) h28
    cap := (wd (c := 1264) (v := .var 27) (by decide) (by decide +kernel) h27).trans
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c1.1])
    len := (wd (c := 1344) (v := .var 29) (by decide) (by decide +kernel) rfl).trans (S3.ofNat_inj hR.n (by omega))
    lenLe := c4
    lanes := fun i hi l hl ↦ ?_
    lanesLive := hlv
    stackLen := by rw [f904]; exact hB.qlen
    stackLive := by rw [f904, f448]; exact hqf.1
    stackNew := by rw [f904, f448]; exact hqf.2.1
    stackLe := ?_
    words := (wd (c := 240) (v := .bin .shl .W64 (.lit 50) (.var 93)) (by decide) (by decide +kernel)
      (fifty_eval (l := rowsLog a) (hB.log.trans (by rw [← tau]; rfl)) (Nat.le_succ_of_le hR.small))).trans ?_
    depth := (wd (c := 312) (v := .lit 12) (by decide) (by decide +kernel) rfl).trans rfl
    log := (wd (c := 304) (v := .var 214) (by decide) (by decide +kernel) rfl).trans (S3.ofNat_inj hR.lg ?_)
    rbp := (congrArg BitVec.toNat (hA.m.regs .rbp (.var 212) rfl)).trans (S3.ofNat_inj hR.rows (by omega))
    rbx := (congrArg BitVec.toNat (hA.m.regs .rbx (.var 213) rfl)).trans (S3.ofNat_inj hR.blks (by omega))
    r15 := (congrArg BitVec.toNat (hA.m.regs .r15 nBlk rfl)).trans (S3.ofNat_inj hnum.2.2.2.2.1 (by omega))
    noWrap := by rw [f1680]; exact hcn
    mapped := fun i hi ↦ ?_
    aligned := ?_
    offLanes := fun h0 ↦ ?_
    column := ⟨Q, hQ, by rw [f1680, f448]; exact w4, hw3, by rw [f904]; exact hwin, fun hlt ↦ ?_, fun c Q' hc hQ' ↦
        ?_⟩ }, P, hall⟩
  · obtain ⟨k, hk⟩ : 512 ∣ 2 ^ rowsLog a := Nat.pow_dvd_pow 2 hR.nine
    have hle : a.blocks.size ≤ 2 ^ rowsLog a := hR.le
    rw [hk] at hle ⊢
    omega
  · obtain ⟨h0, hn, hfb⟩ := hreg r hr
    have hst := hpre.1
    refine ⟨⟨hn, Fragment.apart_of_disjoint h0 (Nat.succ_pos _) hn ?_ fun q hq hx ↦ (hfb q hq).stack ?_⟩,
      Fragment.apart_of_disjoint h0 (by decide) hn hfr.top fun q hq hx ↦ (hfb q hq).frame (rsp_frag (hrsp ▸ hx))⟩
    · unfold NoWrap
      rw [Fragment.sub_toNat hst.1]
      have := hst.1
      have := hst.2.1
      omega
    · unfold scratchRet
      rwa [hrsp] at hx
  · refine (hln i hi l hl).of_agree fun j hj ↦ hsame _ (by omega) ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · have := (P.rt.1.2.1.2.2 _ hqf.1).2.2.2.1
    rw [f904]
    simp only at this
    omega
  · rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.lt_of_le_of_lt hR.small (by decide)
  · rw [f1680]
    exact BarFix.mapped hqf.2.2.1 (hcolq _ (inR _ hi))
  · rw [f1680, h204]
    have := (hB.addrs 95 (by decide)).2
    omega
  · rw [f1680]
    have hc : 0 < a.blocksCap := Nat.lt_of_lt_of_le h0 c4
    have hnb := (h.rtPre.2.2.1.2.2 _ (taken_live h (htk hc))).2.1
    unfold NoWrap at hnb
    refine Fragment.apart_of_disjoint (by omega) (by omega) hcn (by unfold NoWrap; simp only at hnb; omega) fun q hq
        hx ↦ ?_
    have hin : InRange a.blocksBuf (200 * a.blocksCap) q := Nat.lt_of_lt_of_le hx (by omega)
    have hbl := ProverAsm.Contract.Prove.EntryImage.live_eq P.rt.1.2.1 hqf.1 (hlv hc) (hcolq q hq) hin
    exact hqf.2.1 (hbl ▸ taken_live h (htk hc))
  · rw [f1680, w4, off, off, add_ofNat_add, ← Nat.mul_add]
    exact slots_apart hqn hw0 (by omega) (by omega) (by omega) (.inl (Nat.le_refl _))
  · rw [f1680, f448, w4]
    have hO := (split_clear w1).1 qkeccak c (Ne.symm hc)
    have hwin' := (split_win w1 c).2
    rw [hWin, split_placed w1 hQ'] at hO
    rw [split_placed w1 hQ', show (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat by simp [bufs0]] at hwin'
    simp only at hwin'
    have hp' := Nat.two_pow_pos Q'.variableCount
    have := off_cases (Nat.two_pow_pos _) hp' hO
    exact slots_apart hqn hw0 hp' (by omega) hwin' (by omega)

/-- **The window at 1856**, before the KECCAK states' writer runs. `hP`, `hpl`: the pool's places at the start. -/
theorem state_window (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hS8 : 8 ≤ S)
    (hP : PoolPlaced σ0 T pool wp cell sc m0.dmem) (hpl : 2 ≤ T → PoolPlaces σ0 T pool wp cell sc m0.dmem)
    (hA : AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g st) :
    ∃ σ, StateWindow rt S σ0 σ T pool wp cell tb sc a m0 st.data := by
  obtain ⟨σ, W, P, hall⟩ := window_core h hL hS8 (fun _ hx ↦ (use_quiet h (.inl hx)).1) hA
  refine ⟨σ, { W with
    ready := P.rt.2.2.1
    places := fun hT ↦ (hpl hT).of_dispatchRt hT h.rtPre.2.2.1 h.2.2.2.2.1 P.rt fun q ⟨r, hr, hq⟩ ↦ ?_
    placed := hP.dispatch P.rt (fun _ hq ↦ use_quiet h hq)
      (gPowBlocks_same fun _ hi ↦ gpow_same h hS8 (fun _ hx ↦ absurd hx List.not_mem_nil) P hi)
    scratch := fun q hq ⟨r, hr, hx⟩ ↦ (hall r hr q hx).2 hq
    offPool := fun r hr q hq hx ↦ (hall r hr q hq).1 (late_bytes (late_back P.rt hx)) }⟩
  have ht := (taken_byte h hS8 ⟨r, hr, hq⟩).1
  exact ⟨fun hx ↦ ht (late_bytes (.inl hx)), fun j j0 hj hx ↦
    ht (late_bytes (.inr ⟨hT, .inl (.inl ⟨j, j0, hj, .inl hx⟩)⟩))⟩

/-- **The window at 1856 with no pool.** -/
theorem cold_window {n off : Nat} {line : BitVec 64 × Nat} (hl : ImageLink proveImage tb) (hi : ImageOffFrame S tb m0)
    (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line)
    proveBuildLoc a m0) (hL : a.LanesHeld)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c1856 (S3.PD (some n) rt S σ0 1 pool wp (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line)
    a cd tb m0) g st) :
    ∃ σ, ColdWindow rt S σ0 σ n tb off line a m0 st.data := by
  obtain ⟨σ, W, P, hall⟩ := window_core h hL hS8 (fun q hx ↦ by
    obtain ⟨o, ho, -, hin⟩ := shared_one hx
    exact BarFix.mapped (hc.image _ (Obj.region (setupObj_in setup_sub_prove ho))).1 hin) hA
  exact ⟨σ, { W with
    topology := P.rt.2.2.1.topo
    cold := hc.past hl hi hS8 h (P.toPast h)
    scratch := fun q hq ⟨r, hr, hx⟩ ↦ (hall r hr q hx).2 hq }⟩

end

end

#guard_axioms state_window
#guard_axioms cold_window

end ProverAsm.Layout.X64.Build.Back
