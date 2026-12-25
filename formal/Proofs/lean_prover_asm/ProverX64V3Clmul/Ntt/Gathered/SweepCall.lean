module

public import ProverX64V3Clmul.Ntt.Gathered.Groups
public import ProverX64V3Clmul.Ntt.Gathered.SweepSite
public import ProverAsm.Commit.X64.RunLayers.Sweep
public import ProverAsm.Commit.X64.Keep.Post
public import ProverX64V3Clmul.Pool.Basic

/-!
# `GatheredPass::run`'s closure: a call of a sweep's closure

The stage is a buffer of `2^g` rows of `64` words, a sub-block of index `b` at layer `gp.layer`. A sweep from layer
`L` of radix `2^r` calls its closure on each block of `2^(layer + g - L)` rows (`rlY` words, at `rlBlk`), its captures
in the frame (`slotV`).

- `Ok.callF`: what every closure's precondition needs at a call, whatever its radix (`CallF`);
- `Ok.sweep_call`: **the call**: the block swept (the model's `sweep`), no other byte changed but the closure's stack,
  the callee-saved registers kept, or the run stops.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt ProverAsm.Commit.X64.RunLayers
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one)

@[expose] public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

namespace GCtx

variable (x : GCtx)

/-- One past the last layer. -/
def rlTop : Nat := x.gp.layer + x.gp.g

/-- The words of a block of layer `L`. -/
def rlY (L : Nat) : Nat := 64 * 2 ^ (x.rlTop - L)

/-- Block `j` of layer `L`. -/
def rlBlk (a : BitVec 64) (L j : Nat) : BitVec 64 := a + w64 (8 * (j * x.rlY L))

/-- The captures' values, in the closures' orders. -/
def capV (r : Nat) (a : BitVec 64) : List (BitVec 64) :=
  let layer := x.F + w64 136; let global := x.F + w64 352; let be := x.F + w64 256; let len := w64 (2 ^ x.gp.g * 64)
  let src := x.F + w64 336; let slab := x.F + w64 200; let n := x.F + w64 224
  if r = 1 then [x.ntt, layer, global, be, src, a, len, slab, n]
  else if r = 2 then [global, x.ntt, layer, be, a, len, src, slab, n]
  else [x.ntt, layer, global, be, a, len, src, slab, n]

/-- The words the layer's head writes, in `slotR`'s order. -/
def slotV (r : Nat) (a : BitVec 64) (L : Nat) : List (BitVec 64) :=
  [w64 (2 ^ (L - x.gp.layer)), w64 (x.rlY L), x.F + w64 440, x.F + w64 448, w64 (2 ^ (x.rlTop - L - r))] ++ x.capV r a

/-- The words the sweeps leave alone but at a layer's end: the layer, no source, the stage and its length, the
words a row, the sub-block. -/
def baseV (a : BitVec 64) (b L : Nat) : List (Nat × BitVec 64) :=
  [(136, w64 L), (336, 0), (48, a), (72, w64 (2 ^ x.gp.g * 64)), (224, w64 64), (440, w64 b)]

/-- **The frame's words during a sweep.** -/
def RlWords (r : Nat) (a : BitVec 64) (b L : Nat) (d : DataMem) : Prop :=
  ∀ p ∈ x.baseV a b L ++ slotR.zip (x.slotV r a L), Wd d (x.F + w64 p.1) p.2

/-- **What every closure's precondition needs** at block `j` of layer `L`, its captures' words and arguments aside,
with the shuffle table `tab`. -/
structure CallF [Kraken.Labels] (a : BitVec 64) (L j : Nat) (tab : Label) (d : MachineData) : Prop where
  df : d.df = false
  rsp : (rspOf d).toNat % 16 = 8
  stk : StackOk d x.Sc
  top : ∀ {o n : Nat}, 0 < n → o + n ≤ 456 → Mapped d.dmem (x.F + w64 o) n ∧ OffStack d x.Sc (x.F + w64 o) n ∧
    Apart (x.F + w64 o) n (x.rlBlk a L j) (8 * x.rlY L)
  ntt : ∃ ev tb, NttAt d.dmem x.ntt ev tb x.gp.D ∧ ∀ r ∈ nttRegions x.ntt ev tb x.gp.D,
    OffStack d x.Sc r.1 r.2 ∧ Apart r.1 r.2 (x.rlBlk a L j) (8 * x.rlY L)
  tabs : TablesAt d x.Sc (twiddleTables ++ [(tab, layersShuffleBytes)])
  tabsA : TablesApart (x.rlBlk a L j) (8 * x.rlY L) (twiddleTables ++ [(tab, layersShuffleBytes)])
  got : GotAt d x.Sc [(x.rlBlk a L j, 8 * x.rlY L)] ["memcpy"]
  fits : (j + 1) * x.rlY L ≤ 2 ^ x.gp.g * 64
  len : 8 * (2 ^ x.gp.g * 64) < 2 ^ 64
  mapped : Mapped d.dmem (x.rlBlk a L j) (8 * x.rlY L)
  off : OffStack d x.Sc (x.rlBlk a L j) (8 * x.rlY L)

/-- What a call leaves: the block swept as the model does, no other byte changed but the closure's stack. -/
def SweepDone (a : BitVec 64) (b L j : Nat) (m m' : MachineData) :
    Prop :=
  SameOutside m.dmem m'.dmem (fun p ↦ InRange (x.rlBlk a L j) (8 * x.rlY L) p ∨ scratch m x.Sc p) ∧ Saved m m' ∧
    m'.df = false ∧ ∀ q, ∀ u < 64, q / 2 ^ (x.rlTop - L) = j → bufAt m'.dmem a 64 q u =
      sweep (AdditiveNtt.standard x.gp.D) x.rlTop x.gp.layer b L (bufAt m.dmem a 64) q u

end GCtx

end

public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

/-- A word's number. -/
theorem wordOf_of_wd [Kraken.Labels] {m : MachineData} {a v : BitVec 64} (h : Wd m.dmem a v) :
    wordOf m.dmem a 8 = v.toNat := by
  have hb : (Env.ofMachine m [(a, 8)]).base 0 = a := Env.base_eq (n := 8) rfl
  have h1 := load_of_wd (env := Env.ofMachine m [(a, 8)]) (r := 0) (o := 0) (v := v) (by
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h)
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
  have h2 : wordOf m.dmem a 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  rw [← h1, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt h2).symm

namespace GCtx

section
variable [Host] {x : GCtx} (hx : x.Ok) {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
include hx

/-- **A region off the claim's stack** is off a call's. -/
theorem Ok.offStack (hd : rspOf d = x.F - 8#64) {p : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap p n)
    (h : ∀ i < n, ¬ scratchRet x.m0 x.S (p + BitVec.ofNat 64 i)) : OffStack d x.Sc p n := by
  refine ⟨hnw, ?_⟩
  rw [hd]
  refine apart_of_ne hn (Nat.succ_pos _) fun a ha b hb e ↦ h a ha ?_
  rw [e]
  exact hx.scratch_ret (hx.stkB nil_slots (.inl (inRange_add' hb)))

/-- A region of the job but the window is off a call's stack and apart from a buffer in the lines. -/
theorem Ok.rsI_call (hd : rspOf d = x.F - 8#64) (h : RtIn x.scr d l len f) {r : BitVec 64 × Nat} (hr : r ∈ x.rsI)
    (hn : 0 < r.2) {a : BitVec 64} {N : Nat} (hb : Bf l d.dmem a N) (hN : 0 < N) :
    OffStack d x.Sc r.1 r.2 ∧ Apart r.1 r.2 a (8 * N) := by
  have hin : ∀ i < r.2, InRegions x.rsI (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ ⟨r, hr, inRange_add' hi⟩
  refine ⟨hx.offStack hd hn (hx.rsI_nw hr) fun i hi ↦ hx.rsI_stack (hin i hi),
    apart_of_ne hn (by omega) fun i hi j hj e ↦ hx.rsI_rtMem (hin i hi) ?_⟩
  rw [e]
  exact (hx.line_rt h (hb.line j hj)).1

omit [Host] hx in
/-- A block of the stage. -/
theorem _root_.ProverX64V3Clmul.Ntt.Gathered.Bf.sub {m : DataMem} {a : BitVec 64} {N o n : Nat} (hb : Bf l m a N)
    (hn : 0 < n) (ho : o + n ≤ N) : Bf l m (a + BitVec.ofNat 64 (8 * o)) n := by
  have hnw := hb.nw
  unfold NoWrap at hnw
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [NativeRustcX64.Sym.addr_add]; exact hb.line _ (by omega)
  · unfold NoWrap; rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega
  · rw [NativeRustcX64.Sym.addr_add]; exact hb.map _ (by omega)

omit [Host] hx in
/-- The blocks of a layer fill the stage. -/
theorem rl_blocks {L : Nat} (h1 : x.gp.layer ≤ L) (h2 : L ≤ x.rlTop) :
    2 ^ (L - x.gp.layer) * 2 ^ (x.rlTop - L) = 2 ^ x.gp.g ∧
      2 ^ (L - x.gp.layer) * x.rlY L = 2 ^ x.gp.g * 64 := by
  have e : 2 ^ (L - x.gp.layer) * 2 ^ (x.rlTop - L) = 2 ^ x.gp.g := by
    rw [← Nat.pow_add]; congr 1; unfold rlTop at h2 ⊢; omega
  refine ⟨e, ?_⟩
  unfold rlY
  rw [← e, Nat.mul_assoc, Nat.mul_comm 64]

/-- **A closure's call's facts.** -/
theorem Ok.callF (hrun : x.RunG D l len f d) (hd : rspOf d = x.F - 8#64) {a : BitVec 64}
    (hb : Bf l d.dmem a (2 ^ x.gp.g * 64)) {L j : Nat} (h1 : x.gp.layer ≤ L) (h2 : L ≤ x.rlTop)
    (hj : j < 2 ^ (L - x.gp.layer)) {tab : Label} (ht : (tab, layersShuffleBytes) ∈ runLayersTables) :
    x.CallF a L j tab d := by
  have hlt := hx.bf_lt hrun.rtIn hb
  have hY : 0 < x.rlY L := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hfit : (j + 1) * x.rlY L ≤ 2 ^ x.gp.g * 64 := by
    rw [← (rl_blocks h1 h2).2]; exact Nat.mul_le_mul_right _ hj
  have hbk : Bf l d.dmem (x.rlBlk a L j) (x.rlY L) := hb.sub hY (by rw [Nat.succ_mul] at hfit; exact hfit)
  have hS := hx.S_le; have hr := hx.rsp_lt; have hsc := hx.sc; have hFn := hx.F_toNat; have h16 := hx.rsp16
  have e8 : (x.F - 8#64).toNat = x.F.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hstm : ∀ p, scratchRet x.m0 x.S p → (d.dmem.get? p).isSome := fun p h ↦ hrun.kept _ (hx.stack_mapped h)
  obtain ⟨-, htn, htab, -⟩ := hx.runG_inv hrun
  have hdim := hx.geo.dim
  have hR := fun {r} (h : r ∈ x.rsI) (hn : 0 < r.2) ↦ hx.rsI_call hd hrun.rtIn h hn hbk hY
  have hmem : ∀ t ∈ twiddleTables ++ [(tab, layersShuffleBytes)], t ∈ runLayersTables := fun t hm ↦ by
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ hm
    · rw [List.mem_singleton] at hm; exact hm ▸ ht
  have htI : ∀ t ∈ runLayersTables, (addrOf t.1, t.2.length) ∈ x.rsI := fun t hm ↦ by
    unfold GArgs.rsI ProverX64V3Clmul.Ntt.Transform.gaInvR
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    unfold tableRegions gatheredTables transformTables
    exact List.mem_map.mpr ⟨t, List.mem_append_left _ (List.mem_append_left _ hm), rfl⟩
  have hlen : ∀ t ∈ runLayersTables, 0 < t.2.length := by decide +kernel
  have hgot := hx.got.1 "memcpy" memcpy_mem
  have hso : ∀ q ∈ [(x.rlBlk a L j, 8 * x.rlY L)], Apart (gotAddr "memcpy") 8 q.1 q.2 := fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    refine apart_of_ne (by decide) (by omega) fun i hi u hu e ↦ hx.line_got hrun.rtIn hi ?_
    rw [e]; exact hbk.line u hu
  refine ⟨hrun.df, by rw [hd, e8]; omega, ⟨by rw [hd, e8]; omega, by rw [hd, e8]; omega, fun i hi ↦ ?_⟩,
    fun {o n} hn ho ↦ ⟨fun i hi ↦ ?_, ?_, ?_⟩, ⟨x.ev, x.tb, htn, fun r hr ↦ ?_⟩, fun t hm ↦ ?_, fun t hm ↦ ?_,
    ⟨fun s hs ↦ ?_, by simp⟩, hfit, hlt, hbk.map, hx.offStack hd (by omega) hbk.nw fun i hi ↦
      hx.line_scratch hrun.rtIn (hbk.line i hi)⟩
  · rw [hd]
    exact hstm _ (hx.scratch_ret (hx.stkB nil_slots (.inl (inRange_add' hi))))
  · rw [NativeRustcX64.Sym.addr_add, (hx.F_add (i := o + i) (by omega)).1]
    exact hstm _ (hx.frameByte (by omega)).2
  · have := (hx.F_add (i := o) (by omega)).2
    refine ⟨by unfold NoWrap; omega, .inr ?_⟩
    have hSc : x.Sc % 2 ^ 64 = x.Sc := Nat.mod_eq_of_lt (by omega)
    have eS : (x.F - 8#64 - BitVec.ofNat 64 x.Sc).toNat = x.F.toNat - 8 - x.Sc := by
      rw [BitVec.toNat_sub, e8, BitVec.toNat_ofNat, hSc]; omega
    rw [hd, eS]; omega
  · refine apart_of_ne hn (by omega) fun i hi u hu e ↦ hx.line_scratch hrun.rtIn (hbk.line u hu) ?_
    rw [← e, NativeRustcX64.Sym.addr_add, (hx.F_add (i := o + i) (by omega)).1]
    exact (hx.frameByte (by omega)).2
  · refine hR ?_ ?_
    · unfold GArgs.rsI ProverX64V3Clmul.Ntt.Transform.gaInvR
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
    · simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact Nat.succ_pos _
      · exact Nat.mul_pos (by decide) (ProverAsm.Commit.X64.Keep.nttEvals_pos hdim.1)
      · exact Nat.mul_pos (by decide) hdim.1
  · have hm := hmem t hm
    obtain ⟨h1, -⟩ := hR (htI t hm) (hlen t hm)
    have hby := htab t (List.mem_append_left _ (List.mem_append_left _ hm))
    exact .of_parts hby (fun i hi ↦ by
      show (d.dmem.get? (addrOf t.1 + w64 i)).isSome
      rw [hby i hi]; rfl) h1 (hx.geo.align t hm)
  · have hm := hmem t hm
    exact (hR (htI t hm) (hlen t hm)).2
  · obtain rfl := List.mem_singleton.mp hs
    obtain ⟨_, hrt, -⟩ := hrun.rtIn
    refine ⟨bytesAt_of_word (hrt.2.2.1 "memcpy" memcpy_mem).1, hgot.2.1,
      (hx.offStack hd (by decide) hgot.2.1 fun i hi h ↦ hx.stack_got h memcpy_mem hi rfl).2, hso⟩

omit [Host] hx in
/-- The word at position `i` of the sweep's. -/
theorem RlWords.at {r b L : Nat} {a : BitVec 64} {m : DataMem} (h : x.RlWords r a b L m) (i : Nat)
    (hi : i < 20) : Wd m
      (x.F + BitVec.ofNat 64 ((x.baseV a b L ++ slotR.zip (x.slotV r a L)).getD i (0, 0)).1)
      ((x.baseV a b L ++ slotR.zip (x.slotV r a L)).getD i (0, 0)).2 := by
  have hl : (x.baseV a b L ++ slotR.zip (x.slotV r a L)).length = 20 := by
    unfold slotV capV
    split_ifs <;> rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hi), Option.getD_some]
  exact h _ (List.getElem_mem _)

variable (hrun : x.RunG D l len f d) (hd : rspOf d = x.F - 8#64) {a : BitVec 64}
  (hb : Bf l d.dmem a (2 ^ x.gp.g * 64)) {b L j : Nat} (h1 : x.gp.layer ≤ L) (hj : j < 2 ^ (L - x.gp.layer))
  (hbl : b < 2 ^ x.gp.layer) (hrdi : reg d .rdi = x.F + BitVec.ofNat 64 264)
  (hrsi : reg d .rsi = BitVec.ofNat 64 j)
include hrun hd hb h1 hj hbl hrdi hrsi

omit hrun hd hb hrdi in
/-- The numbers every radix's precondition needs. -/
theorem Ok.call_nums (hL : L < x.rlTop) : x.rlTop ≤ x.gp.D ∧ x.gp.D ≤ 63 ∧
    b * 2 ^ (L - x.gp.layer) + j < 2 ^ L ∧ b < 2 ^ 64 ∧ (reg d .rsi).toNat = j ∧ ∀ s ≤ 63, 2 ^ s < 2 ^ 64 := by
  have hdim := hx.geo.dim.2
  have htop : x.rlTop ≤ x.gp.D := hx.gpOk.layer_g
  have hp : ∀ s ≤ 63, 2 ^ s < 2 ^ 64 := fun s hs ↦ Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨htop, hdim, ?_, Nat.lt_trans hbl (hp _ (by omega)), ?_, hp⟩
  · have h1 : (b + 1) * 2 ^ (L - x.gp.layer) ≤ 2 ^ x.gp.layer * 2 ^ (L - x.gp.layer) := Nat.mul_le_mul_right _ hbl
    rw [← Nat.pow_add, show x.gp.layer + (L - x.gp.layer) = L by omega, Nat.succ_mul] at h1
    omega
  · rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj (hp _ (by omega)))]

/-- **The radix-8 closure's call.** -/
theorem Ok.oct_call (hoct : OctSpec (rlLbl 3) x.Sc) (h3 : radixLayers (x.rlTop - L) = 3)
    (hw : x.RlWords 3 a b L d.dmem) : Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf d ∧ rspOf s.data = rspOf d + 8#64 ∧ x.SweepDone a b L j d s.data) ∨ AtStop s)
        ⟨d, Kraken.Labels.label! (rlLbl 3)⟩ := by
  have hle : 3 ≤ x.rlTop - L := h3 ▸ radixLayers_le _
  obtain ⟨htop, hdim, hgb, hb64, hsi, hp⟩ := hx.call_nums h1 hj hbl hrsi (by omega)
  have c := hx.callF hrun hd hb h1 (by omega) hj (tab := ".LCPI635_0") (by decide)
  have W := fun i hi ↦ wordOf_of_wd (RlWords.at hw i hi)
  let y : OctArgs := {
    N := x.gp.D, self := x.ntt, env := x.F + w64 264, pLayer := x.F + w64 136, pGlobal := x.F + w64 352
    pSub := x.F + w64 440, pNb := x.F + w64 448, pBe := x.F + w64 256, pSrc := x.F + w64 336, pE := x.F + w64 200
    pN := x.F + w64 224, layer := L, sub := b, nb := 2 ^ (L - x.gp.layer), e := 2 ^ (x.rlTop - L - 3), n := 64
    bufPtr := a, bufLen := 2 ^ x.gp.g * 64, src := none, b := j }
  have hbe : y.be = x.rlY L := by
    show 8 * 2 ^ (x.rlTop - L - 3) * 64 = 64 * 2 ^ (x.rlTop - L)
    rw [show x.rlTop - L = x.rlTop - L - 3 + 3 by omega, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.add_sub_cancel]
    omega
  have hblk : y.blk = x.rlBlk a L j := by
    show a + BitVec.ofNat 64 (8 * (j * y.be)) = _; rw [hbe]; rfl
  have ev : ∀ u v, x.F + BitVec.ofNat 64 u + BitVec.ofNat 64 v = x.F + BitVec.ofNat 64 (u + v) :=
    fun u v ↦ NativeRustcX64.Sym.addr_add _ _ _
  have hpre : OctPre x.Sc y d := by
    unfold OctPre
    rw [hblk, hbe]
    refine ⟨c.df, c.rsp, c.stk, hrdi, hsi, fun q hq ↦ ?_, fun r hr ↦ ?_, c.ntt, c.tabs, c.tabsA, c.got, hdim,
      by show L + 2 < x.gp.D; omega, hgb, hb64, hp _ (by omega), hp _ (by omega), by show 64 < 2 ^ 64; decide, c.fits,
      c.len, c.mapped, c.off, trivial⟩
    · simp only [OctArgs.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl) | hopt
      · exact W 11 (by decide)
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 8)).trans (W 12 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 16)).trans (W 13 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 24)).trans (W 14 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 32)).trans (W 15 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 40)).trans (W 16 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 48)).trans (W 17 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 56)).trans (W 18 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 64)).trans (W 19 (by decide))
      · exact W 0 (by decide)
      · exact W 8 (by decide)
      · exact (congrArg (wordOf d.dmem · 8) (ev 352 8)).trans (W 9 (by decide))
      · exact W 5 (by decide)
      · exact W 6 (by decide)
      · rw [hbe]; exact W 7 (by decide)
      · exact W 1 (by decide)
      · exact W 10 (by decide)
      · exact W 4 (by decide)
      · simp [y] at hopt
    · simp only [OctArgs.cellRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact c.top (by simp) (by simp)
  refine (hoct y d hpre).mono fun s h ↦ h.imp_left fun ⟨hpc, hsp, hq⟩ ↦ ⟨hpc, hsp, ?_⟩
  refine ⟨by have := hq.2.1; rwa [hblk, hbe] at this, hq.2.2.1, hq.2.2.2, fun q u hu hqj ↦ ?_⟩
  refine hq.toSweep (logD := x.rlTop) (outer := x.gp.layer) hdim htop h1 h3 rfl rfl hgb ?_ hu
  show q / (8 * 2 ^ (x.rlTop - L - 3)) = j
  rw [← hqj, show x.rlTop - L = x.rlTop - L - 3 + 3 by omega, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
    Nat.add_sub_cancel,
    show 2 ^ (x.rlTop - L - 3) * 2 * 2 * 2 = 8 * 2 ^ (x.rlTop - L - 3) by omega]

/-- **The radix-4 closure's call.** -/
theorem Ok.quad_call (hquad : QuadSpec (rlLbl 2) x.Sc) (h3 : radixLayers (x.rlTop - L) = 2)
    (hw : x.RlWords 2 a b L d.dmem) : Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf d ∧ rspOf s.data = rspOf d + 8#64 ∧ x.SweepDone a b L j d s.data) ∨ AtStop s)
        ⟨d, Kraken.Labels.label! (rlLbl 2)⟩ := by
  have hle : 2 ≤ x.rlTop - L := h3 ▸ radixLayers_le _
  obtain ⟨htop, hdim, hgb, hb64, hsi, hp⟩ := hx.call_nums h1 hj hbl hrsi (by omega)
  have c := hx.callF hrun hd hb h1 (by omega) hj (tab := ".LCPI636_0") (by decide)
  have W := fun i hi ↦ wordOf_of_wd (RlWords.at hw i hi)
  let y : QuadArgs := {
    N := x.gp.D, self := x.ntt, env := x.F + w64 264, pLayer := x.F + w64 136, pGlobal := x.F + w64 352
    pSub := x.F + w64 440, pNb := x.F + w64 448, pBe := x.F + w64 256, pSrc := x.F + w64 336, pQ := x.F + w64 200
    pN := x.F + w64 224, layer := L, sub := b, nb := 2 ^ (L - x.gp.layer), q := 2 ^ (x.rlTop - L - 2), n := 64
    bufPtr := a, bufLen := 2 ^ x.gp.g * 64, src := none, b := j }
  have hbe : y.be = x.rlY L := by
    show 4 * 2 ^ (x.rlTop - L - 2) * 64 = 64 * 2 ^ (x.rlTop - L)
    rw [show x.rlTop - L = x.rlTop - L - 2 + 2 by omega, Nat.pow_succ, Nat.pow_succ, Nat.add_sub_cancel]
    omega
  have hblk : y.blk = x.rlBlk a L j := by
    show a + BitVec.ofNat 64 (8 * (j * y.be)) = _; rw [hbe]; rfl
  have ev : ∀ u v, x.F + BitVec.ofNat 64 u + BitVec.ofNat 64 v = x.F + BitVec.ofNat 64 (u + v) :=
    fun u v ↦ NativeRustcX64.Sym.addr_add _ _ _
  have hpre : QuadPre x.Sc y d := by
    unfold QuadPre
    rw [hblk, hbe]
    refine ⟨c.df, c.rsp, c.stk, hrdi, hsi, fun q hq ↦ ?_, fun r hr ↦ ?_, c.ntt, c.tabs, c.tabsA, c.got, hdim,
      by show L + 1 < x.gp.D; omega, hgb, hb64, hp _ (by omega), hp _ (by omega), by show 64 < 2 ^ 64; decide, c.fits,
      c.len, c.mapped, c.off, trivial⟩
    · simp only [QuadArgs.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl) | hopt
      · exact W 11 (by decide)
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 8)).trans (W 12 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 16)).trans (W 13 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 24)).trans (W 14 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 32)).trans (W 15 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 40)).trans (W 16 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 48)).trans (W 17 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 56)).trans (W 18 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 64)).trans (W 19 (by decide))
      · exact W 8 (by decide)
      · exact (congrArg (wordOf d.dmem · 8) (ev 352 8)).trans (W 9 (by decide))
      · exact W 5 (by decide)
      · exact W 6 (by decide)
      · exact W 0 (by decide)
      · rw [hbe]; exact W 7 (by decide)
      · exact W 1 (by decide)
      · exact W 10 (by decide)
      · exact W 4 (by decide)
      · simp [y] at hopt
    · simp only [QuadArgs.cellRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact c.top (by simp) (by simp)
  refine (hquad y d hpre).mono fun s h ↦ h.imp_left fun ⟨hpc, hsp, hq⟩ ↦ ⟨hpc, hsp, ?_⟩
  refine ⟨by have := hq.2.1; rwa [hblk, hbe] at this, hq.2.2.1, hq.2.2.2, fun q u hu hqj ↦ ?_⟩
  refine hq.toSweep (logD := x.rlTop) (outer := x.gp.layer) hdim htop h1 h3 rfl rfl hgb ?_ hu
  show q / (4 * 2 ^ (x.rlTop - L - 2)) = j
  rw [← hqj, show x.rlTop - L = x.rlTop - L - 2 + 2 by omega, Nat.pow_succ, Nat.pow_succ, Nat.add_sub_cancel,
    show 2 ^ (x.rlTop - L - 2) * 2 * 2 = 4 * 2 ^ (x.rlTop - L - 2) by omega]

/-- **The lone-layer closure's call.** -/
theorem Ok.lone_call (hlone : LoneSpec (rlLbl 1) x.Sc) (h3 : radixLayers (x.rlTop - L) = 1)
    (hw : x.RlWords 1 a b L d.dmem) : Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf d ∧ rspOf s.data = rspOf d + 8#64 ∧ x.SweepDone a b L j d s.data) ∨ AtStop s)
        ⟨d, Kraken.Labels.label! (rlLbl 1)⟩ := by
  have hle : 1 ≤ x.rlTop - L := h3 ▸ radixLayers_le _
  obtain ⟨htop, hdim, hgb, hb64, hsi, hp⟩ := hx.call_nums h1 hj hbl hrsi (by omega)
  have c := hx.callF hrun hd hb h1 (by omega) hj (tab := ".LCPI637_0") (by decide)
  have W := fun i hi ↦ wordOf_of_wd (RlWords.at hw i hi)
  let y : LoneArgs := {
    N := x.gp.D, self := x.ntt, env := x.F + w64 264, pLayer := x.F + w64 136, pGlobal := x.F + w64 352
    pSub := x.F + w64 440, pNb := x.F + w64 448, pBe := x.F + w64 256, pSrc := x.F + w64 336, pHalf := x.F + w64 200
    pN := x.F + w64 224, layer := L, sub := b, nb := 2 ^ (L - x.gp.layer), half := 2 ^ (x.rlTop - L - 1), n := 64
    bufPtr := a, bufLen := 2 ^ x.gp.g * 64, src := none, b := j }
  have hbe : y.be = x.rlY L := by
    show 2 * 2 ^ (x.rlTop - L - 1) * 64 = 64 * 2 ^ (x.rlTop - L)
    rw [show x.rlTop - L = x.rlTop - L - 1 + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]
    omega
  have hblk : y.blk = x.rlBlk a L j := by
    show a + BitVec.ofNat 64 (8 * (j * y.be)) = _; rw [hbe]; rfl
  have ev : ∀ u v, x.F + BitVec.ofNat 64 u + BitVec.ofNat 64 v = x.F + BitVec.ofNat 64 (u + v) :=
    fun u v ↦ NativeRustcX64.Sym.addr_add _ _ _
  have hpre : LonePre x.Sc y d := by
    unfold LonePre
    rw [hblk, hbe]
    refine ⟨c.df, c.rsp, c.stk, hrdi, hsi, fun q hq ↦ ?_, fun r hr ↦ ?_, c.ntt, c.tabs, c.tabsA, c.got, hdim,
      by show L < x.gp.D; omega, hgb, hb64, hp _ (by omega), hp _ (by omega), by show 64 < 2 ^ 64; decide, c.fits,
      c.len, c.mapped, c.off, trivial⟩
    · simp only [LoneArgs.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl) | hopt
      · exact W 11 (by decide)
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 8)).trans (W 12 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 16)).trans (W 13 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 24)).trans (W 14 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 32)).trans (W 15 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 40)).trans (W 16 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 48)).trans (W 17 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 56)).trans (W 18 (by decide))
      · exact (congrArg (wordOf d.dmem · 8) (ev 264 64)).trans (W 19 (by decide))
      · exact W 0 (by decide)
      · exact W 8 (by decide)
      · exact (congrArg (wordOf d.dmem · 8) (ev 352 8)).trans (W 9 (by decide))
      · exact W 5 (by decide)
      · exact W 6 (by decide)
      · rw [hbe]; exact W 7 (by decide)
      · exact W 1 (by decide)
      · exact W 10 (by decide)
      · exact W 4 (by decide)
      · simp [y] at hopt
    · simp only [LoneArgs.cellRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact c.top (by simp) (by simp)
  refine (hlone y d hpre).mono fun s h ↦ h.imp_left fun ⟨hpc, hsp, hq⟩ ↦ ⟨hpc, hsp, ?_⟩
  refine ⟨by have := hq.2.1; rwa [hblk, hbe] at this, hq.2.2.1, hq.2.2.2, fun q u hu hqj ↦ ?_⟩
  refine hq.toSweep (logD := x.rlTop) (outer := x.gp.layer) hdim htop h1 (by show L < x.rlTop; omega)
    h3 rfl rfl hgb ?_ hu
  show q / (2 * 2 ^ (x.rlTop - L - 1)) = j
  rw [← hqj, show x.rlTop - L = x.rlTop - L - 1 + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel,
    show 2 ^ (x.rlTop - L - 1) * 2 = 2 * 2 ^ (x.rlTop - L - 1) by omega]

/-- **A closure's call**, whatever the radix: the block swept, or a stop. -/
theorem Ok.sweep_call (hoct : OctSpec (rlLbl 3) x.Sc) (hquad : QuadSpec (rlLbl 2) x.Sc)
    (hlone : LoneSpec (rlLbl 1) x.Sc)
    {r : Nat} (hr : r ∈ [1, 2, 3]) (hrad : radixLayers (x.rlTop - L) = r) (hw : x.RlWords r a b L d.dmem) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf d ∧ rspOf s.data = rspOf d + 8#64 ∧ x.SweepDone a b L j d s.data) ∨ AtStop s)
        ⟨d, Kraken.Labels.label! (rlLbl r)⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hx.lone_call hrun hd hb h1 hj hbl hrdi hrsi hlone hrad hw
  · exact hx.quad_call hrun hd hb h1 hj hbl hrdi hrsi hquad hrad hw
  · exact hx.oct_call hrun hd hb h1 hj hbl hrdi hrsi hoct hrad hw

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
