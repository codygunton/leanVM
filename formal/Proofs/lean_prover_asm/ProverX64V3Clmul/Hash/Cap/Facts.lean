module

public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.HashTable
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.X64.GotSlots
public import ProverAsm.Commit.X64.Arith
public import ProverX64V3Clmul.Hash.CapArith
public import ProverX64V3Clmul.Hash.Cap.Cuts
public import ProverX64V3Clmul.Shim.Callees.Frame
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverX64V3Clmul.Shim.Spec
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `fallible_with_capacity`, x86v3clmul: the cuts' facts

The facts of `Cap.lean`'s steps in the frame's terms (`Shim/Callees/Frame.lean`: `FPre`, `Out`, `Ent`,
`RtAt`), the header the one object and the GOT slots of `malloc` and `memset` regions 2 and 3
(`rsAll`):

- `FalliblePre`, `Done`: the contract's precondition and its end; `Pov`, `Pb`, `Ppm`, `Ppz`: the cuts' facts;
- the precondition's facts (`pre_fpre`, `pre_got`, `all_facts`), the entry (`entry_at`), the cuts'
  regions (`mid_regions`);
- the walks' writes (`inLim_ent`, `inLim_out`, `exit_gen`, `next_mid`);
- the branch conditions and the values (`gt_false`, `layout`, `x_val`, `ctrl_val`, `big_ok`, `small_ok`).
-/

namespace ProverX64V3Clmul.HashCap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent RtAt OldOk oldOk_nil frameRs objAddrs NoH
  wordAt_leaf handed_kept inRange_exists' apart_of_disj)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub toNat_off unm_of_kept
  wfro_of cZero cZero_spec rtpost_mono)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ProverX64V3Clmul.Std.AllocGlobal (code)

open ProverX64V3Clmul.Hash (add64 and64 sub64 toNat_add_of toNat_sub_ofNat toNat_sub_le toNat_lt64 ofNat_self
  eq_ofNat and_high shr_nat le_eval BkOk M7 quot7 pow_ok ones_clz FalliblePre FalliblePost inRange_add)

set_option Elab.async false

@[expose] public section

/-! ## The precondition and the cuts' facts -/

/-- **The sizes of a capacity below `2^34` do not overflow**: the capacity and the entry's size. -/
def Small (m : MachineData) : Prop := (reg m .rdx).toNat ≤ 2 ^ 34 ∧ (reg m .rsi).toNat ≤ 64

/-- The header, the one object. -/
abbrev objs : List (Reg64 × Nat) := [(.rdi, 32)]

/-- The regions of every cut: the frame, the header, the GOT slots. -/
def rsAll [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  frameRs 64 objs m0 ++ [(gotAddr "malloc", 8), (gotAddr "memset", 8)]

/-- The function's return, a failed allocation's stop, or, the sizes not small, a stop. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FalliblePost rt S σ0 m0 st.data) ∨
    AllocStop st ∨ (¬Small m0 ∧ AtStop st)

/-- The runtime at `σ0`, the hole left alone and all data memory kept since the entry `m0`. -/
def Pov [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (_g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ0 d.dmem ∧ GotSlots σ0 d.dmem ∧ HoleKept m0 d ∧ Kept m0.dmem d.dmem

/-- **What the run gives the call**: its stack and the header; nothing it may write is frozen. -/
def Use [Kraken.Labels] (E : RunCfg) (σ : RtState) (S : Nat) (m0 : MachineData) : Prop :=
  E.OnStk S m0 ∧ (∀ d q, InRange (reg m0 .rdi) 32 q → E.Rd d q ∧ E.Wr d q) ∧ Thaw E σ S m0 (InRange (reg m0 .rdi) 32)

/-- At `bk`: and the buckets (ghost `20`) hold the capacity. -/
def Pb [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Pov rt σ0 m0 g d ∧ BkOk (reg m0 .rdx).toNat (g 20).toNat

/-- The block's size. -/
def nbN (s n : Nat) : Nat := ctrlOff s n + n + 16

/-- The size's bounds, the code's checks. -/
def SzOk (s n : Nat) : Prop := s * n ≤ 2 ^ 64 - 16 ∧ nbN s n ≤ 2 ^ 63 - 16

/-- After `malloc`: its result (ghost `21`) null, or a block of `nbN` bytes. -/
def Ppm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ BkOk (reg m0 .rdx).toNat (g 20).toNat ∧
    SzOk (reg m0 .rsi).toNat (g 20).toNat ∧ ∃ σ1, RtAt rt σ0 m0 [] σ1 d ∧
    ((g 21 = 0 ∧ σ1.live = σ0.live) ∨
      (g 21 ≠ 0 ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) (nbN (reg m0 .rsi).toNat (g 20).toNat) ∧
        MallocAligned (nbN (reg m0 .rsi).toNat (g 20).toNat) (g 21) ∧
        σ1.live = (g 21, nbN (reg m0 .rsi).toNat (g 20).toNat) :: σ0.live))

/-- The new control bytes. -/
def ctrlOf (s : Nat) (g : Nat → BitVec 64) : BitVec 64 := g 21 + BitVec.ofNat 64 (ctrlOff s (g 20).toNat)

/-- `capS`'s value. -/
def capB (b : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 b (BitVec.ofNat 64 9) then
    BinOp.apply .add .W64 b (BitVec.ofNat 64 18446744073709551615)
  else BinOp.apply .sub .W64 (BinOp.apply .and .W64 b (BitVec.ofNat 64 18446744073709551608))
    (BinOp.apply .shr .W64 b (BitVec.ofNat 64 3))

/-- `smallS`'s value. -/
def smallB (x : BitVec 64) : BitVec 64 :=
  if (!CmpOp.apply .ult .W64 x (BitVec.ofNat 64 4)) then
    BinOp.apply .add .W64 (BitVec.ofNat 64 8)
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 8))
  else BitVec.ofNat 64 4

/-- After `memset`: the block, its control bytes `EMPTY`; the capacity (ghost `22`). -/
def Ppz [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ BkOk (reg m0 .rdx).toNat (g 20).toNat ∧
    SzOk (reg m0 .rsi).toNat (g 20).toNat ∧ g 21 ≠ 0 ∧ ∃ σ1, RtAt rt σ0 m0 [] σ1 d ∧
    Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) (nbN (reg m0 .rsi).toNat (g 20).toNat) ∧
    MallocAligned (nbN (reg m0 .rsi).toNat (g 20).toNat) (g 21) ∧
    σ1.live = (g 21, nbN (reg m0 .rsi).toNat (g 20).toNat) :: σ0.live ∧
    BytesAt d.dmem (ctrlOf (reg m0 .rsi).toNat g) (List.replicate ((g 20).toNat + 16) 0xFF) ∧
    g 22 = capB (g 20)

/-- The ranges a walk writes: the frame, the header. -/
def okq (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ 72)) || (q.1 == 1 && decide (q.2.2 ≤ 32))

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 (gotLabs syms)

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The precondition's facts -/

/-- The stack with the return address does not wrap. -/
theorem stack_nw (h : FalliblePre rt S σ0 m0) : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  unfold NoWrap
  rw [rsp_sub hS0]; omega

/-- The frame's precondition, the header the one object. -/
theorem pre_fpre (h : FalliblePre rt S σ0 m0) : FPre rt S σ0 objs m0 := by
  obtain ⟨hdf, hrt, hmap, hnw, hno, hgot, -⟩ := id h
  refine ⟨(by call_rule hdf), hrt, fun o ho ↦ ?_, List.pairwise_singleton _ _⟩
  simp only [objAddrs, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  have hin : ∀ i < 32, InRange (reg m0 .rdi) 32 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi
  exact ⟨hmap, hnw, apart_of_disj (stack_nw h) (Nat.succ_pos 31) (Nat.succ_pos _) fun i hi ↦ (hno _ (hin i hi)).2,
    fun i hi ↦ (hno _ (hin i hi)).1, hgot⟩

omit [Host] in
theorem syms_sub : syms.Sublist runtimeSyms := by decide

/-- **The GOT slots of `malloc` and `memset`**: they hold their functions, do not wrap, are apart
from each other, from the stack and from the header, and are not the runtime's. -/
theorem pre_got (h : FalliblePre rt S σ0 m0) :
    GotAt m0 S [(reg m0 .rdi, 32)] syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) :=
  h.2.1.gotAt syms_sub fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨h.2.2.2.1, Nat.succ_pos _, h.2.2.2.2.2.1⟩

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem all_facts (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) :
    (∀ x ∈ rsAll m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S 64 m0 [] (x.1 + BitVec.ofNat 64 i)) ∧
      (rsAll m0).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  have hF := pre_fpre h
  obtain ⟨hf1, hf2⟩ := ProverX64V3Clmul.Shim.Callees.frame_facts hF (oldOk_nil S objs m0) hS
  obtain ⟨hgot, hgown⟩ := pre_got h
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo' := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨-, hnwm, hapm, harm⟩ := hgot.1 "malloc" (by decide)
  obtain ⟨-, hnwr, hapr, harr⟩ := hgot.1 "memset" (by decide)
  have hmr := hgot.2
  simp only [syms, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true] at hmr
  have hmr0 : Apart (gotAddr "malloc") 8 (gotAddr "memset") 8 := hmr.1
  have hom := harm (reg m0 .rdi, 32) (List.mem_singleton_self _)
  have hor := harr (reg m0 .rdi, 32) (List.mem_singleton_self _)
  unfold Apart at hapm hapr hom hor hmr
  unfold NoWrap at hnwm hnwr
  rw [hlo] at hapm hapr
  simp only at hom hor
  have hslot : ∀ l ∈ syms, ∀ i < 8, Ent σ0 S 64 m0 [] (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi
    obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
    have ht := toNat_off hnw hi
    unfold Apart at hap
    rw [hlo] at hap
    exact ProverX64V3Clmul.Shim.Callees.ent_of hF (hgot.mapped hl i hi) (hgown l hl i hi)
      (by omega) fun r hr ↦ by cases hr
  refine ⟨fun x hx ↦ ?_, List.pairwise_append.mpr ⟨hf2, ?_, ?_⟩⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hf1 x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hnwm, hslot "malloc" (by decide)⟩
      · exact ⟨hnwr, hslot "memset" (by decide)⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true]
    exact ⟨hmr0, fun _ h ↦ h.elim⟩
  · intro x hx y hy
    simp only [frameRs, objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    unfold Apart
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp only <;> omega

/-- The regions of an environment that are `rsAll` are the function's bytes. -/
theorem regions_ent (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S)
    {rs : List (BitVec 64 × Nat)} (he : rs = rsAll m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S 64 m0 [] (b + BitVec.ofNat 64 i) := by
  rw [he] at hr
  exact (all_facts h hS).1 _ (List.mem_of_getElem? hr)

/-- The entry's regions are `rsAll`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = rsAll m0 := by
  show [(g0 m0 17, 72), (g0 m0 5, 32), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "memset" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 64 17, 72), (fixedG m0 64 Reg64.rdi.idx, 32), _, _] = _
  rw [fixedG_reg]
  rfl

/-- **The regions of a cut inside the function** are `rsAll`. -/
theorem mid_regions {i ret : Nat} {regs : List (Reg64 × Sym)}
    {O : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 64 O Hh (mid i ret regs) P g st rel) : (mid i ret regs).regions g = rsAll m0 := by
  have h18 := hA.m.labels (gotLabel "malloc") 2 rfl
  have h19 := hA.m.labels (gotLabel "memset") 3 rfl
  have hb2 : ((mid i ret regs).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (mid i ret regs).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((mid i ret regs).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (mid i ret regs).envAt k g st.data) (b := g 19) (n := 8) rfl
  rw [hb2] at h18
  rw [hb3] at h19
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := hA.fixed.base_eq
  show [(g 17, 72), (g 5, 32), (g 18, 8), (g 19, 8)] = _
  rw [h17, h18, h19, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- **The entry.** -/
theorem entry_at (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) :
    At2 k m0 64 (Out σ0 S 64 m0 []) NoH entry (fun _ d ↦ d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) := by
  have he : (entry.envAt k (g0 m0) m0).regions = rsAll m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := all_facts h hS
  have hwf : (entry.envAt k (g0 m0) m0).WFRo :=
    wfro_of (by rw [he]; exact fun x hx ↦ (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi ↦ ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)
  exact At2.toRel (At2.entry2 (P := fun _ d ↦ d.df = false) (rest := [(5, 32)]) (labs := gotLabs syms)
    (lw := gotWords 1 syms) (ret := 0) (ro := gotRo 1 2) hwf
    (entryGot_words (fsz := 64) (rest := [(5, 32)]) (syms := syms) (ret := 0) (k := k)
      (fun _ hl _ hi ↦ (pre_got h).1.byte hl hi))
    (fun _ _ _ hr i hi ↦ (regions_ent h hS (entry_regions m0) hr).2 i hi |>.2) h.1)

/-! ## The walks' writes -/

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {a : BitVec 64} (hin : InLim env L a) : Ent σ0 S 64 m0 [] a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [rsAll, frameRs, objAddrs] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_ent h hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte a walk wrote is on the stack with the return address, or the header's; in the frame's
first 64 bytes, on the scratch stack. -/
theorem inLim_out (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {a : BitVec 64} (hin : InLim env L a) :
    (scratchRet m0 S a ∨ InRange (reg m0 .rdi) 32 a) ∧
      (L.all (fun q ↦ q.1 != 0 || decide (q.2.2 ≤ 64)) = true →
        scratch m0 S a ∨ InRange (reg m0 .rdi) 32 a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hnwo : NoWrap (reg m0 .rdi) 32 := h.2.2.2.1
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [rsAll, frameRs, objAddrs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [h64] at h1 h2
    refine ⟨.inl ?_, fun hL' ↦ .inl ?_⟩
    · unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · have := List.all_eq_true.mp hL' _ hq
      simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
  · obtain ⟨rfl, rfl⟩ := hb
    have : InRange (reg m0 .rdi) 32 a := by rw [X64.FinishGrow.inRange_nat hnwo]; simp only at h1 h2; omega
    exact ⟨.inr this, fun _ ↦ .inr this⟩

/-- A byte a walk wrote is no byte of the runtime's GOT slots. -/
theorem inLim_not_got (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hin
  rcases (inLim_out h hS he hL hin).1 with h' | h'
  · exact h.2.1.2.2.2.2.2 l hl i hi h'
  · exact h.2.2.2.2.2.1 l hl i hi h'

/-- `RtAt` across a walk's writes. -/
theorem rtAt_walk (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 [] σ1 d)
    (hso : SameOutside d.dmem d'.dmem (InLim env L)) (hk : Kept d.dmem d'.dmem) :
    RtAt rt σ0 m0 [] σ1 d' :=
  hrt.frame hso hk (fun _ hw ↦ inLim_ent h hS he hL hw) (inLim_not_got h hS he hL)

omit [Host] in
/-- `HoleKept` composes. -/
theorem holeKept_trans {m m' m'' : MachineData} (h1 : HoleKept m m') (h2 : HoleKept m' m'') :
    HoleKept m m'' := fun p hp hu ↦ h2 p hp (h1 p hp hu)

omit [Host] in
/-- **The hole stays alone across writes to mapped bytes**: from `m0` to `d`, then to `d'` changing
only bytes `R`, each data memory in `m0` or in `d`. -/
theorem holeKept_frame {m0 d d' : MachineData} {R : BitVec 64 → Prop} (hk : HoleKept m0 d)
    (hso : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → (m0.dmem.get? p).isSome ∨ (d.dmem.get? p).isSome) : HoleKept m0 d' := by
  intro p hp hu
  have hud := hk p hp hu
  rw [hso p fun hr ↦ ?_]
  · exact hud
  · rcases hR p hr with hm | hm
    · rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
    · rw [Option.isNone_iff_eq_none.mp hud] at hm; cases hm

/-- `HoleKept` across a walk's writes (the function's bytes, data memory at the entry). -/
theorem holeKept_walk (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {d d' : MachineData} (hk : HoleKept m0 d) (hso : SameOutside d.dmem d'.dmem (InLim env L)) :
    HoleKept m0 d' :=
  holeKept_frame hk hso fun _ hw ↦ .inl (inLim_ent h hS he hL hw).1

/-- `Pov` across a walk's writes. -/
theorem pov_walk (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {d d' : MachineData} {g g' : Nat → BitVec 64} (hp : Pov rt σ0 m0 g d) (hdf : d'.df = false)
    (hso : SameOutside d.dmem d'.dmem (InLim env L)) (hkd : Kept d.dmem d'.dmem) : Pov rt σ0 m0 g' d' :=
  ⟨hdf, rt.inv_frame σ0 _ _ hp.2.1 fun a ha ↦ hso a fun hw ↦ (inLim_ent h hS he hL hw).2 (.inl ha),
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hp.2.2.1 hso (inLim_not_got h hS he hL),
    holeKept_walk h hS he hL hp.2.2.2.1 hso, hp.2.2.2.2.trans hkd⟩

/-- **A `ret` leaf**: the return, DF clear, the runtime at `σ1`, memory changed as `RtPost` says with
the gift `G` (the leaf's and the frame's writes on the scratch stack or in `G`). -/
theorem exit_gen (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 64 (Out σ0 S 64 m0 []) NoH c P g st (rtRel σ0.own)) (hreg : c.regions g = rsAll m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 64 c.toCut S' (.var 16) lim = true) (hL : (c.dirty ++ lim).all okq = true)
    {G : BitVec 64 → Prop}
    (hG : ∀ a, InLim (c.envAt k g st.data) (c.dirty ++ lim) a → scratch m0 S a ∨ G a)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 m0 [] σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 m0 [] σ1 st'.data ∧ RtPost rt S σ0 σ1 G m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent σ0 S 64 m0 []) ∧
      Kept st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all okq = true := by
    rw [List.all_eq_true] at hL ⊢
    exact fun q hq ↦ hL q (List.mem_append_right _ hq)
  have hrt' := rtAt_walk h hS hreg hlimq hrt hso (hm.kept_ro hA.wf)
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨rtPost_saved h3 fun _ h ↦ h, hrt'.1, hrt'.2.1, h4.mono fun a ha ↦ ?_,
    fun a ha ↦ ?_, hrt'.2.2.1⟩, hso.mono fun a hw ↦ inLim_ent h hS hreg hlimq hw,
    hm.kept_ro hA.wf⟩
  · rcases ha with ha | ha | ha | ha
    · rcases hG a ha with ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl ha))
    · exact ha.elim
    · rcases ha with ha | ha | ⟨_, hr, _⟩
      · exact .inl ha
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at ha ⊢
        omega
      · cases hr
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2.2.2 a ha with ha | ha | ⟨_, hr, _⟩
    · exact .inl ha
    · exact .inr (.inl ha)
    · cases hr

/-- The writes of a walk in the frame's first 64 bytes are on the scratch stack. -/
theorem scr_of (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 64)) = true) {a : BitVec 64}
    (hin : InLim env L a) : scratch m0 S a ∨ False := by
  have hL1 : L.all okq = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [okq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at this ⊢
    omega
  have hL2 : L.all (fun q ↦ q.1 != 0 || decide (q.2.2 ≤ 64)) = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    simp [this.2]
  rcases (inLim_out h hS he hL1 hin).2 hL2 with h' | h'
  · exact .inl h'
  · exfalso
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
    have := List.all_eq_true.mp hL q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨hq1, hq2⟩ := this
    rw [he, hq1] at hb
    simp only [rsAll, frameRs, objAddrs, List.map_cons, List.cons_append,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    -- the frame and the header are apart
    have hap := (List.pairwise_cons.mp (all_facts h hS).2).1 (reg m0 .rdi, 32)
      (List.mem_append_left _ (List.mem_singleton_self _))
    have hnwo : NoWrap (reg m0 .rdi) 32 := h.2.2.2.1
    rw [X64.FinishGrow.inRange_nat hnwo] at h'
    unfold Apart at hap
    simp only at hap h1 h2
    omega


/-! ## Bytes -/

omit [Host] in
theorem apart_symm {x y : BitVec 64} {n n' : Nat} (h : Apart x n y n') : Apart y n' x n := h.symm

/-- A byte of the frame's region is the function's. -/
theorem frame_ent (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {q : BitVec 64}
    (hq : InRange (rspOf m0 - BitVec.ofNat 64 64) 72 q) : Ent σ0 S 64 m0 [] q := by
  have hr := regions_ent h hS rfl (r := 0) (b := rspOf m0 - BitVec.ofNat 64 64) (n := 72) rfl
  obtain ⟨j, hj, rfl⟩ := inRange_exists' hr.1 hq
  exact hr.2 j hj

/-- A byte of the header is the function's. -/
theorem hdr_ent (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {q : BitVec 64}
    (hq : InRange (reg m0 .rdi) 32 q) : Ent σ0 S 64 m0 [] q := by
  have hr := regions_ent h hS rfl (r := 1) (b := reg m0 .rdi) (n := 32) rfl
  obtain ⟨j, hj, rfl⟩ := inRange_exists' hr.1 hq
  exact hr.2 j hj

omit [Host] in
/-- A byte of a block the runtime handed out is not the function's. -/
theorem blk_ne {σ1 : RtState} {d : MachineData} {p : BitVec 64} {n : Nat}
    (hH : Handed S σ0 σ1 (fun _ ↦ False) m0 d p n) {i : Nat} (hi : i < n) :
    ¬Ent σ0 S 64 m0 [] (p + BitVec.ofNat 64 i) := fun he ↦
  ProverX64V3Clmul.Shim.Callees.not_ent ((hH.2.2 i hi).1.imp_right (Or.imp_right False.elim)) he

/-- A callee's stack, entered 64 bytes below the entry's RSP with `n` bytes. -/
theorem stackOk_at (h : FalliblePre rt S σ0 m0) {n : Nat} (hn : n + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) :
    StackOk d n := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -⟩ := h.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hf' := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  refine ⟨by rw [hd, hf']; omega, by rw [hd, hf']; omega, fun i hi ↦ ?_⟩
  have := hk.getRt (h.2.1.2.2.2.1 _ (inRange_add _ (by omega))) (hmap (S - 64 - n + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - n + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hf']; omega), rsp_sub (by omega), hf',
      toNat_add_ofNat _ _ (by omega), hlo]
    omega
  rw [hd, he]
  exact this

/-- A byte of a callee's scratch stack is the caller's stack: data memory, not the runtime's, on
the entry's stack. -/
theorem scr_facts (h : FalliblePre rt S σ0 m0) (hS : Sc + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {q : BitVec 64} (hq : scratch d Sc q) :
    (m0.dmem.get? q).isSome ∧ ¬σ0.own q ∧ scratchRet m0 S q := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hf' := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratch at hq
  rw [hd] at hq
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sc).toNat =
      (rspOf m0).toNat - 64 - Sc := by rw [rsp_sub (by omega), hf']
  rw [inRange_iff (by omega), h3] at hq
  obtain ⟨hm, ho⟩ := ProverX64V3Clmul.Shim.Callees.stack_ok (pre_fpre h) (a := q) (by omega) (by omega)
  refine ⟨hm, ho, ?_⟩
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's stack, entered 64 bytes below the entry's RSP, is the run's. -/
theorem onStk_at {E : RunCfg} (hU : Use E σ0 S m0) (h : FalliblePre rt S σ0 m0) (hS : Sc + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) : E.OnStk Sc d := fun q hq ↦ hU.1 q (by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hf' := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratchRet at hq ⊢
  rw [hd] at hq
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 64 - Sc := by
    rw [rsp_sub (by omega), hf']
  rw [inRange_iff (by omega), h3] at hq
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega)

/-- **The cuts' regions are the run's**: the frame on its stack, the header, the GOT slots. -/
theorem cap_in {E : RunCfg} (hE : E.Ok) (hU : Use E σ0 S m0) (h : FalliblePre rt S σ0 m0) (hS : 64 ≤ S) {A : Cut2}
    {g : Nat → BitVec 64} (hreg : A.regions g = rsAll m0) (hro : A.ro = [2, 3]) (d : DataMem) :
    A.In (E.Rd d) (E.Wr d) g := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hfr : ∀ i < 72, E.Rd d (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i) ∧
      E.Wr d (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i) := fun i hi ↦ hE.stk d _ (hU.1 _ (by
    have hf' := rsp_sub (x := rspOf m0) (n := 64) (by omega)
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by rw [hf']; omega), hf']
    omega))
  have key : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      E.Rd d (b + BitVec.ofNat 64 i) ∧ (r ∉ A.ro → E.Wr d (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; exact (hfr i hi).imp_right fun h _ ↦ h
    | 1, hb => cases hb; exact (hU.2.1 d _ (inRange_add _ hi)).imp_right fun h _ ↦ h
    | 2, hb => cases hb; exact ⟨hE.got _ _ (by decide) (by decide) _ (inRange_add _ hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
    | 3, hb => cases hb; exact ⟨hE.got _ _ (by decide) (by decide) _ (inRange_add _ hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  exact key

/-- **A leaf at a cut inside the function**, the leaf's writes in the frame's first 64 bytes,
no new region, the next cut's facts from the leaf's frame. -/
theorem next_mid {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 64 (Out σ0 S 64 m0 []) NoH A P g st (rtRel σ0.own))
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 4 S' [(0, 0, 64)] = true)
    (hwl : writesWithin S' [(0, 0, 64)] = true) (hlen : B.rs.length ≤ 4) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hcv : (A.dirty ++ [(0, 0, 64)]).all (covered σ [] A B) = true)
    (hP : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(0, 0, 64)]) →
      Kept st.data.dmem st'.data.dmem → st'.data.df = st.data.df →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 64 (Out σ0 S 64 m0 []) NoH B P' (gOf σ (A.envAt k g st.data)) st' (rtRel σ0.own) :=
  hA.next hm hpc (lim := [(0, 0, 64)]) hok (fresh2_none hlen) (fun q hq ↦ by rw [hal] at hq; cases hq)
    (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a ha ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (ha.elim id False.elim)))
    (hP (hm.sameOutside_within hA.wf hwl) (hm.kept_ro hA.wf) hm.df)

end

public section

/-! ## The machine's checks and tables -/

/-- **The layout's check**: neither flag. -/
theorem layout {c d : Bool} {r : BitVec 64}
    (h : CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775792)
        (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 r (if d = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true) : c = false ∧ d = false := by
  have e : ∀ v y : BitVec 64, low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y := fun v y ↦ by
    show BitVec.setWidth 8 (v.replaceLow (y.setWidth 8)) = y.setWidth 8
    exact setWidth_replaceLow _ _
  have h' : (low .W8 (ext .W8 (low .W8 (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) |||
      low .W8 (if d = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) ==
        low .W8 (BitVec.ofNat 64 0)) = true := by
    refine Eq.trans ?_ h
    show _ = (low .W8 (ext .W8 (low .W8 _ ||| low .W8 _)) == _)
    rw [e, e]
  revert h'
  cases c <;> cases d <;> decide

/-- `layout`'s converse. -/
theorem layout_of {c d : Bool} {r : BitVec 64} (hc : c = false) (hd : d = false) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775792)
        (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 r (if d = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true := by
  subst hc hd
  have e : ∀ v y : BitVec 64, low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y := fun v y ↦ by
    show BitVec.setWidth 8 (v.replaceLow (y.setWidth 8)) = y.setWidth 8
    exact setWidth_replaceLow _ _
  show (low .W8 (ext .W8 (low .W8 _ ||| low .W8 _)) == low .W8 (BitVec.ofNat 64 0)) = true
  rw [e, e]
  decide

/-- A sum the code finds without a carry. -/
theorem addC_false {x y : BitVec 64} (h : CmpOp.apply .addC .W64 x y = false) :
    x.toNat + y.toNat < 2 ^ 64 := by
  simp only [CmpOp.apply, low_W64, bne_eq_false_iff_eq, BitVec.unsigned] at h
  have h1 : (x + y).toNat = x.toNat + y.toNat := by exact_mod_cast h
  rw [← h1]
  exact (x + y).isLt

/-- A product the code finds in 64 bits. -/
theorem mulC_false {x y : BitVec 64} (h : CmpOp.apply .mulC .W64 x y = false) :
    x.toNat * y.toNat < 2 ^ 64 := by
  simp only [CmpOp.apply, low_W64, bne_eq_false_iff_eq, BitVec.unsigned] at h
  have h1 : (x * y).toNat = x.toNat * y.toNat := by exact_mod_cast h
  rw [← h1]
  exact (x * y).isLt

/-- The code's `growth_left` and mask, checked for each power of two from `4` to `2^62`. -/
private theorem cap_table : ∀ e : Fin 61,
    (capB (BitVec.ofNat 64 (2 ^ (e.val + 2)))).toNat = capOf (2 ^ (e.val + 2) - 1) ∧
    (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ (e.val + 2))) (BitVec.ofNat 64 18446744073709551615)).toNat =
      2 ^ (e.val + 2) - 1 := by
  decide +kernel

/-- **The `growth_left` the code writes** is `capOf` of the mask, and the mask `buckets - 1`. -/
theorem cap_val {x : Nat} {b : BitVec 64} (h : BkOk x b.toNat) :
    (capB b).toNat = capOf (b.toNat - 1) ∧
      (BinOp.apply .add .W64 b (BitVec.ofNat 64 18446744073709551615)).toNat = b.toNat - 1 := by
  obtain ⟨⟨e, he, h2, h62⟩, -⟩ := h
  have ht := cap_table ⟨e - 2, by omega⟩
  simp only [Nat.sub_add_cancel h2] at ht
  rw [eq_ofNat he, toNat_lt64 (Nat.pow_lt_pow_right (by decide) (by omega))]
  exact ht

/-- The small bucket counts, checked. -/
private theorem small_table : ∀ n : Fin 15, 1 ≤ n.val →
    ((smallB (BitVec.ofNat 64 n.val)).toNat = 4 ∨ (smallB (BitVec.ofNat 64 n.val)).toNat = 8 ∨
      (smallB (BitVec.ofNat 64 n.val)).toNat = 16) ∧
    n.val ≤ capOf ((smallB (BitVec.ofNat 64 n.val)).toNat - 1) ∧
    (smallB (BitVec.ofNat 64 n.val)).toNat ≤ 4 * n.val + 8 := by
  decide +kernel

/-- A product that fits. -/
theorem mulC_of {x y : BitVec 64} (h : x.toNat * y.toNat < 2 ^ 64) : CmpOp.apply .mulC .W64 x y = false := by
  simp only [CmpOp.apply, low_W64, bne_eq_false_iff_eq, BitVec.unsigned]
  have h1 : (x * y).toNat = x.toNat * y.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
  exact_mod_cast h1

/-- A sum that fits. -/
theorem addC_of {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) : CmpOp.apply .addC .W64 x y = false := by
  simp only [CmpOp.apply, low_W64, bne_eq_false_iff_eq, BitVec.unsigned]
  have h1 : (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  exact_mod_cast h1

/-- **The bucket count for `1 ≤ x < 15`** holds `x` entries. -/
theorem small_ok {x : BitVec 64} (h1 : 1 ≤ x.toNat) (h15 : x.toNat < 15) :
    BkOk x.toNat (smallB x).toNat := by
  obtain ⟨h, hc⟩ := small_table ⟨x.toNat, h15⟩ h1
  simp only [ofNat_self] at h hc
  refine ⟨?_, hc⟩
  rcases h with h | h | h
  · exact ⟨2, h, by decide, by decide⟩
  · exact ⟨3, h, by decide, by decide⟩
  · exact ⟨4, h, by decide, by decide⟩

theorem mulhi_nat (x y : BitVec 64) :
    (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt)
  have h1 : BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
    simp [BinOp.apply, low, ext]
    simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast
  rw [h1, toNat_lt64 hlt]

section
variable [Kraken.Labels]

/-! ## The branch conditions -/

theorem gt_false {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : ((SBool.cmp .ult .W64 a (.lit n)).not.and (SBool.cmp .eq .W64 a (.lit n)).not).eval env =
      false) : (a.eval env).toNat ≤ n := by
  simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> by_cases h2 : (a.eval env).toNat = n <;> simp [h1, h2]
  omega

theorem gt_of {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64) (h : (a.eval env).toNat ≤ n) :
    ((SBool.cmp .ult .W64 a (.lit n)).not.and (SBool.cmp .eq .W64 a (.lit n)).not).eval env = false := by
  simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rcases Nat.lt_or_eq_of_le h with h | h <;> simp [h]

theorem nult_true {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : (SBool.cmp .ult .W64 a (.lit n)).not.eval env = true) : n ≤ (a.eval env).toNat := by
  simp only [SBool.eval, Sym.eval, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> simp [h1]
  omega

theorem nult_false {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : (SBool.cmp .ult .W64 a (.lit n)).not.eval env = false) : (a.eval env).toNat < n := by
  simp only [SBool.eval, Sym.eval, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> simp [h1]

/-! ## The values -/

section
variable {env : Env} {s n : Nat} (hs : (env.vars 4).toNat = s) (hn : (env.vars 20).toNat = n)

include hs hn in
theorem mul_val (h : s * n < 2 ^ 64) : ((Sym.bin .mul .W64 (.var 4) (.var 20)).eval env).toNat = s * n := by
  show (BinOp.apply .mul .W64 (env.vars 4) (env.vars 20)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_mul, hs, hn, Nat.mod_eq_of_lt h]

include hs hn in
theorem x_val (h : s * n ≤ 2 ^ 64 - 16) : (xS.eval env).toNat = ctrlOff s n := by
  have hm := mul_val hs hn (by omega)
  show (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 15)
    ((Sym.bin .mul .W64 (.var 4) (.var 20)).eval env)) (BitVec.ofNat 64 18446744073709551600)).toNat = _
  have h15 : (BitVec.ofNat 64 15).toNat = 15 := rfl
  rw [and64, add64, BitVec.toNat_and, toNat_add_of (by rw [hm, h15]; omega), hm, h15,
    show (BitVec.ofNat 64 18446744073709551600).toNat = 2 ^ 64 - 2 ^ 4 from rfl,
    and_high (by decide) (by omega), Nat.add_comm]
  rfl

include hn in
theorem n_val (h : n + 16 < 2 ^ 64) : (nS.eval env).toNat = n + 16 := by
  show (BinOp.apply .add .W64 (env.vars 20) (BitVec.ofNat 64 16)).toNat = _
  have h16 : (BitVec.ofNat 64 16).toNat = 16 := rfl
  rw [add64, toNat_add_of (by rw [hn, h16]; omega), hn, h16]

include hs hn in
theorem t_val (h : s * n ≤ 2 ^ 64 - 16) (h' : n + 16 < 2 ^ 64) (h2 : ctrlOff s n + (n + 16) < 2 ^ 64) :
    (tS.eval env).toNat = nbN s n := by
  have hx := x_val hs hn h
  have hn' := n_val hn h'
  show (BinOp.apply .add .W64 (xS.eval env) (nS.eval env)).toNat = _
  rw [add64, toNat_add_of (by rw [hx, hn']; exact h2), hx, hn']
  unfold nbN; omega

include hs hn in
theorem ctrl_val (h : s * n ≤ 2 ^ 64 - 16) :
    ctrlS.eval env = env.vars 21 + BitVec.ofNat 64 (ctrlOff s n) := by
  show BinOp.apply .add .W64 (xS.eval env) (env.vars 21) = _
  rw [add64, eq_ofNat (x_val hs hn h), BitVec.add_comm]

end

/-- **The bucket count for `x ≥ 15`** holds `x` entries. -/
theorem big_ok {env : Env} (h15 : 15 ≤ (env.vars 3).toNat) (h61 : (env.vars 3).toNat < 2 ^ 61) :
    BkOk (env.vars 3).toNat (bigS.eval env).toNat := by
  generalize hx : (env.vars 3).toNat = n at h15 h61 ⊢
  have e1 : (yS.eval env).toNat = 8 * n := by
    show (BinOp.apply .shl .W64 (env.vars 3) (BitVec.ofNat 64 3)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl, BitVec.toNat_shiftLeft, hx,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have e2 : (hS.eval env).toNat = 8 * n * M7 / 2 ^ 64 := by
    show (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 M7) (yS.eval env)).toNat = _
    rw [mulhi_nat, e1, toNat_lt64 (by decide), Nat.mul_comm]
  obtain ⟨h, hh⟩ : ∃ h, h = 8 * n * M7 / 2 ^ 64 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (h + (8 * n - h) / 2) / 4 := ⟨_, rfl⟩
  rw [← hh] at e2
  obtain ⟨hlt, hq, h17, h62, h2n⟩ := quot7 h15 h61 hh ht
  have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have e3 : ((Sym.bin .sub .W64 yS hS).eval env).toNat = 8 * n - h := by
    show (BinOp.apply .sub .W64 (yS.eval env) (hS.eval env)).toNat = _
    rw [sub64, toNat_sub_le (by omega), e1, e2]
  have e4 : ((Sym.bin .shr .W64 (.bin .sub .W64 yS hS) (.lit 1)).eval env).toNat = (8 * n - h) / 2 := by
    show (BinOp.apply .shr .W64 ((Sym.bin .sub .W64 yS hS).eval env) (BitVec.ofNat 64 1)).toNat = _
    rw [shr_nat _ (by decide), e3, Nat.pow_one]
  have e5 : ((Sym.bin .add .W64 hS (.bin .shr .W64 (.bin .sub .W64 yS hS) (.lit 1))).eval env).toNat =
      h + (8 * n - h) / 2 := by
    show (BinOp.apply .add .W64 (hS.eval env)
      ((Sym.bin .shr .W64 (.bin .sub .W64 yS hS) (.lit 1)).eval env)).toNat = _
    rw [add64, toNat_add_of (by rw [e2, e4]; omega), e2, e4]
  have e6 : (uS.eval env).toNat = t - 1 := by
    show (BinOp.apply .sub .W64 (BinOp.apply .shr .W64
      ((Sym.bin .add .W64 hS (.bin .shr .W64 (.bin .sub .W64 yS hS) (.lit 1))).eval env)
      (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1)).toNat = _
    have e : (BinOp.apply .shr .W64 ((Sym.bin .add .W64 hS (.bin .shr .W64 (.bin .sub .W64 yS hS)
        (.lit 1))).eval env) (BitVec.ofNat 64 2)).toNat = t := by
      rw [shr_nat _ (by decide), e5, ht]
      rfl
    rw [sub64, toNat_sub_ofNat (by rw [e]; omega), e]
  have hu : uS.eval env ≠ 0#64 := fun h0 ↦ by
    have := congrArg BitVec.toNat h0
    rw [e6] at this
    have : t - 1 = 0 := this
    omega
  have e7 := ones_clz hu
  rw [e6] at e7
  have hp := pow_ok hq h17 h62 h2n
  obtain ⟨⟨e, he, -, he62⟩, -⟩ := id hp
  have hlt' : 2 ^ (Nat.log2 (t - 1) + 1) < 2 ^ 64 := by
    rw [he]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h1p : 1 ≤ 2 ^ (Nat.log2 (t - 1) + 1) := Nat.one_le_two_pow
  have e8 : (bigS.eval env).toNat = 2 ^ (Nat.log2 (t - 1) + 1) := by
    show (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615)
      (UnOp.apply .clz .W64 (uS.eval env))) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, toNat_add_of (by rw [e7, h1]; omega), e7, h1]
    omega
  rw [e8]
  exact hp

end

end

end ProverX64V3Clmul.HashCap
