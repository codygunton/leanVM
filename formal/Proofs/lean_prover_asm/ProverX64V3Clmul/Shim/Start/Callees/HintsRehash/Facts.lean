module

public import ProverX64V3Clmul.Shim.Start.Callees.HintsRehash.Cuts
public import ProverX64V3Clmul.Shim.StartK.HintsRehash
public import ProverX64V3Clmul.Shim.StartK.CalleeFrame
public import ProverAsm.Model.HashTable.Rehash
public import Elf.X64.Sym.Cfg.Rt

/-!
# `reserve_rehash` on the empty table: the cuts' facts

The facts `HintsRehash.lean`'s steps share, in the frame's terms (`Shim/Callees/Frame.lean`: `FPre`,
`Out`, `Ent`, `RtAt`), the header the one object and the GOT slots of `malloc` and `memset` regions
2 and 3 (`rsAll`):

- `Pre`, `RPost`, `Done`: `StartK.HintsRehashSpec`'s pre- and postcondition; `Pov`, `Pb`, `Ppm`, `Pae`, `Ppz`:
  the cuts' facts;
- the precondition's facts (`pre_fpre`, `pre_got`, `all_facts`), the entry (`entry_at`), the cuts'
  regions (`mid_regions`);
- the walks' writes (`inLim_ent`, `inLim_out`, `exit_gen`, `next_mid`) and the values the walks
  leave (`nb_b`, `ctrl_eq`);
- the branch conditions (`gt_false`, `nult_true`, `nult_false`, `le0_true`).
-/

namespace ProverX64V3Clmul.Shim.Start.HintsRehash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent RtAt OldOk oldOk_nil frameRs objAddrs NoH
  wordAt_leaf handed_kept inRange_exists' apart_of_disj)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of cZero cZero_spec rtpost_mono)
open ProverAsm.Commit.X64 (shl5_toNat add_toNat sub_toNat ult_toNat eq_toNat)
open ProverX64V3Clmul.Shim.Start (Hasher VecWords hintE)
open ProverX64V3Clmul.Isa.IsaRHintClosure0 (code)

set_option Elab.async false

@[expose] public section

/-! ## The precondition and the cuts' facts -/

/-- The copy's own facts: the empty table, `add ≥ 1`, the keys, `Fallible`. -/
def extraR (t : RawTable UInt32 VecWords) (k0 k1 : BitVec 64) (m : MachineData) : Prop :=
  t.mask = 0 ∧ 1 ≤ (reg m .rsi).toNat ∧ reg m .rdx = k0 ∧ reg m .rcx = k1 ∧ reg m .r8 = 0#64

/-- `StartK.HintsRehashSpec`'s precondition. -/
abbrev Pre [Host] (H : Hasher) (rt : Runtime) (S : Nat) (σ0 : RtState) (k0 k1 ctrl : BitVec 64)
    (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords) (m0 : MachineData) : Prop :=
  TablePre 32 hintE (H k0 k1) rehashPools (extraR t k0 k1) rt S σ0 ctrl t mp m0

/-- The header, the one object. -/
abbrev objs : List (Reg64 × Nat) := [(.rdi, 32)]

/-- The regions of every cut: the frame, the header, the GOT slots. -/
def rsAll [Host] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  frameRs 112 objs m0 ++ [(gotAddr "malloc", 8), (gotAddr "memset", 8)]

/-- `StartK.HintsRehashSpec`'s postcondition. -/
def RPost [Host] (H : Hasher) (rt : Runtime) (S : Nat) (σ0 : RtState) (k0 k1 ctrl : BitVec 64)
    (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords) (m m' : MachineData) : Prop :=
  ((reg m' .rax = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
      TablePost 32 hintE (H k0 k1) (reg m .rsi).toNat rt S σ0 ctrl t mp m m') ∨
    (reg m' .rax ≠ BitVec.ofNat 64 (2 ^ 64 - 1) ∧ m'.df = false ∧ ∃ σ',
      RtPost rt S σ0 σ' (fun _ ↦ False) m m' ∧ NoGift σ0 σ' m ∧ σ'.live = σ0.live ∧ ((reg m .rsi).toNat < 2 ^ 32 → Host.refuses))) ∧
    HoleKept m m'

/-- The function's return. -/
def Done [Host] (H : Hasher) (rt : Runtime) (S : Nat) (σ0 : RtState) (k0 k1 ctrl : BitVec 64)
    (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ RPost H rt S σ0 k0 k1 ctrl t mp m0 st.data

/-- At `ov`: the runtime at `σ0`, the hole left alone since the entry `m0`. -/
def Pov [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (_g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ0 d.dmem ∧ GotSlots σ0 d.dmem ∧ HoleKept m0 d

/-- At `ov`, the capacity overflow: and the room asked for has at least `2 ^ 32` entries. -/
def Povf [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Pov rt σ0 m0 g d ∧ 2 ^ 32 ≤ (reg m0 .rsi).toNat

/-- At `b10`: and the buckets (ghost `20`) hold `add`. -/
def Pb [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Pov rt σ0 m0 g d ∧ BOk (reg m0 .rsi).toNat (g 20)

/-- The block's size, `33 · buckets + 16`. -/
def nbN (b : BitVec 64) : Nat := 33 * b.toNat + 16

/-- After `malloc`: its result (ghost `21`) null, or a block of `33 · buckets + 16` bytes. -/
def Ppm [Host] (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ BOk (reg m0 .rsi).toNat (g 20) ∧ ∃ σ1, RtAt rt σ0 m0 [] σ1 d ∧
    ((g 21 = 0 ∧ σ1.live = σ0.live ∧ Host.refuses) ∨
      (g 21 ≠ 0 ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) (nbN (g 20)) ∧
        MallocAligned (nbN (g 20)) (g 21) ∧ σ1.live = (g 21, nbN (g 20)) :: σ0.live))

/-- At `ae`: `malloc` failed. -/
def Pae [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (_g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 m0 [] σ1 d ∧ σ1.live = σ0.live ∧ Host.refuses

/-- The new control bytes, `block + 32 · buckets`. -/
def ctrlOf (g : Nat → BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 20) (BitVec.ofNat 64 5)) (g 21)

/-- After `memset`: the block, its control bytes `EMPTY`; the capacity (ghost `22`). -/
def Ppz [Host] (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ BOk (reg m0 .rsi).toNat (g 20) ∧ g 21 ≠ 0 ∧ ∃ σ1, RtAt rt σ0 m0 [] σ1 d ∧
    Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) (nbN (g 20)) ∧ MallocAligned (nbN (g 20)) (g 21) ∧
    σ1.live = (g 21, nbN (g 20)) :: σ0.live ∧
    BytesAt d.dmem (ctrlOf g) (List.replicate ((g 20).toNat + 16) 0xFF) ∧ g 22 = capB (g 20)

/-- The ranges a walk writes: the frame, the header. -/
def okq (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ 120)) || (q.1 == 1 && decide (q.2.2 ≤ 32))

/-- The entry's ghosts. -/
abbrev g0 [Host] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 112 (gotLabs syms)

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {H : Hasher} {k0 k1 ctrl : BitVec 64} {t : RawTable UInt32 VecWords}
  {mp : UInt32 → Option VecWords}

/-! ## The precondition's facts -/

/-- The header's 32 bytes are data memory: its four words. -/
theorem hdr_mapped (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) : Mapped m0.dmem (reg m0 .rdi) 32 := by
  obtain ⟨-, -, hat, -⟩ := h
  intro i hi
  have hw : ∀ (o : Nat) {v : Nat}, WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v → o ≤ i →
      i < o + 8 → (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := by
    intro o v hv h1 h2
    have := hv.1 (i - o) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show o + (i - o) = i by omega] at this
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i by omega) with
    hi' | hi' | hi' | hi'
  · exact hw 0 (by rw [BitVec.add_zero]; exact hat.ptr) (by omega) (by omega)
  · exact hw 8 hat.mask hi'.1 (by omega)
  · exact hw 16 hat.growth hi'.1 (by omega)
  · exact hw 24 hat.items hi' (by omega)

/-- The frame's precondition, the header the one object. -/
theorem pre_fpre (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) : FPre rt S σ0 objs m0 := by
  obtain ⟨hdf, hrt, -, -, -, -, hdisj, hno, hgot, -⟩ := id h
  refine ⟨hdf, hrt, fun o ho ↦ ?_, List.pairwise_singleton _ _⟩
  simp only [objAddrs, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  have hd1 := hdisj.1 _ (List.mem_cons_self ..)
  have hd2 := (List.pairwise_cons.mp hdisj.2).1 (stackRegion m0 S) (List.mem_cons_self ..)
  exact ⟨hdr_mapped h, hd1, hd2, fun i hi ↦ hno _ ⟨_, List.mem_cons_self .., by
    unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi⟩, hgot⟩

omit [Host] in
theorem syms_sub : syms.Sublist runtimeSyms := by decide

/-- **The GOT slots of `malloc` and `memset`**: they hold their functions, do not wrap, are apart
from each other, from the stack and from the header, and are not the runtime's. -/
theorem pre_got (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) :
    GotAt m0 S [(reg m0 .rdi, 32)] syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) :=
  h.2.1.gotAt syms_sub fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨h.2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..), Nat.succ_pos _, h.2.2.2.2.2.2.2.2.1⟩

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem all_facts (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) :
    (∀ x ∈ rsAll m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S 112 m0 [] (x.1 + BitVec.ofNat 64 i)) ∧
      (rsAll m0).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  have hF := pre_fpre h
  obtain ⟨hf1, hf2⟩ := ProverX64V3Clmul.Shim.Callees.frame_facts hF (oldOk_nil S objs m0) hS
  obtain ⟨hgot, hgown⟩ := pre_got h
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo' := rsp_sub (x := rspOf m0) (n := 112) (by omega)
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
  have hslot : ∀ l ∈ syms, ∀ i < 8, Ent σ0 S 112 m0 [] (gotAddr l + BitVec.ofNat 64 i) := by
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
theorem regions_ent (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S)
    {rs : List (BitVec 64 × Nat)} (he : rs = rsAll m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S 112 m0 [] (b + BitVec.ofNat 64 i) := by
  rw [he] at hr
  exact (all_facts h hS).1 _ (List.mem_of_getElem? hr)

/-- The entry's regions are `rsAll`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = rsAll m0 := by
  show [(g0 m0 17, 120), (g0 m0 5, 32), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "memset" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 112 17, 120), (fixedG m0 112 Reg64.rdi.idx, 32), _, _] = _
  rw [fixedG_reg]
  rfl

/-- **The regions of a cut inside the function** are `rsAll`. -/
theorem mid_regions {i ret : Nat} {regs : List (Reg64 × Sym)} {ws : List Write}
    {O : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 112 O Hh (mid i ret regs ws) P g st rel) : (mid i ret regs ws).regions g = rsAll m0 := by
  have h18 := hA.m.labels (gotLabel "malloc") 2 rfl
  have h19 := hA.m.labels (gotLabel "memset") 3 rfl
  have hb2 : ((mid i ret regs ws).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (mid i ret regs ws).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((mid i ret regs ws).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (mid i ret regs ws).envAt k g st.data) (b := g 19) (n := 8) rfl
  rw [hb2] at h18
  rw [hb3] at h19
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 112 := hA.fixed.base_eq
  show [(g 17, 120), (g 5, 32), (g 18, 8), (g 19, 8)] = _
  rw [h17, h18, h19, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- **The entry.** -/
theorem entry_at (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) :
    At2 k m0 112 (Out σ0 S 112 m0 []) NoH entry (fun _ d ↦ d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) := by
  have he : (entry.envAt k (g0 m0) m0).regions = rsAll m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := all_facts h hS
  have hwf : (entry.envAt k (g0 m0) m0).WFRo :=
    wfro_of (by rw [he]; exact fun x hx ↦ (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi ↦ ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)
  have hb1 : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) (n := 32) (by rw [he]; rfl)
  obtain ⟨-, -, hat, hrep, -⟩ := id h
  have hmask : t.mask = 0 := h.2.2.2.2.2.2.2.2.2.1
  have hz : ∀ {o : Nat} {v : Nat}, WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v → v = 0 →
      ∀ i < 8, m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 (o + i)) =
        some (byteOf ((Sym.lit 0).eval (entry.envAt k (g0 m0) m0)) i) := by
    intro o v hv hv0 i hi
    subst hv0
    rw [hb1, BitVec.ofNat_add, ← BitVec.add_assoc, hv.get? hi]
    simp [byteOf, Sym.eval]
  refine At2.toRel (At2.entry2 (P := fun _ d ↦ d.df = false) (rest := [(5, 32)]) (labs := gotLabs syms)
    (lw := gotWords 1 syms ++ [⟨1, 8, 8, .lit 0⟩, ⟨1, 24, 8, .lit 0⟩]) (ret := 0) (ro := gotRo 1 2)
    hwf (fun w hw i hi ↦ ?_) (fun _ _ _ hr i hi ↦ (regions_ent h hS (entry_regions m0) hr).2 i hi |>.2)
    h.1.df)
  rcases List.mem_append.mp hw with hw | hw
  · exact entryGot_words (fsz := 112) (rest := [(5, 32)]) (syms := syms) (ret := 0) (k := k)
      (fun _ hl _ hi ↦ (pre_got h).1.byte hl hi) w hw i hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hz hat.mask hmask i hi
    · exact hz hat.items (hrep.empty hmask).1 i hi

/-! ## The walks' writes -/

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {a : BitVec 64} (hin : InLim env L a) : Ent σ0 S 112 m0 [] a := by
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
first 112 bytes, on the scratch stack. -/
theorem inLim_out (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {a : BitVec 64} (hin : InLim env L a) :
    (scratchRet m0 S a ∨ InRange (reg m0 .rdi) 32 a) ∧
      (L.all (fun q ↦ q.1 != 0 || decide (q.2.2 ≤ 112)) = true →
        scratch m0 S a ∨ InRange (reg m0 .rdi) 32 a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hnwo : NoWrap (reg m0 .rdi) 32 := h.2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have h112 := rsp_sub (x := rspOf m0) (n := 112) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [rsAll, frameRs, objAddrs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [h112] at h1 h2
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
theorem inLim_not_got (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hin
  rcases (inLim_out h hS he hL hin).1 with h' | h'
  · exact h.2.1.2.2.2.2.2 l hl i hi h'
  · exact h.2.2.2.2.2.2.2.2.1 l hl i hi h'

/-- `RtAt` across a walk's writes. -/
theorem rtAt_walk (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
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
theorem holeKept_walk (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {d d' : MachineData} (hk : HoleKept m0 d) (hso : SameOutside d.dmem d'.dmem (InLim env L)) :
    HoleKept m0 d' :=
  holeKept_frame hk hso fun _ hw ↦ .inl (inLim_ent h hS he hL hw).1

/-- `Pov` across a walk's writes. -/
theorem pov_walk (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {d d' : MachineData} {g g' : Nat → BitVec 64} (hp : Pov rt σ0 m0 g d) (hdf : d'.df = false)
    (hso : SameOutside d.dmem d'.dmem (InLim env L)) : Pov rt σ0 m0 g' d' :=
  ⟨hdf, rt.inv_frame σ0 _ _ hp.2.1 fun a ha ↦ hso a fun hw ↦ (inLim_ent h hS he hL hw).2 (.inl ha),
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hp.2.2.1 hso (inLim_not_got h hS he hL),
    holeKept_walk h hS he hL hp.2.2.2 hso⟩

/-- **A `ret` leaf**: the return, DF clear, the runtime at `σ1`, memory changed as `RtPost` says with
the gift `G` (the leaf's and the frame's writes on the scratch stack or in `G`). -/
theorem exit_gen (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 112 (Out σ0 S 112 m0 []) NoH c P g st (rtRel σ0.own)) (hreg : c.regions g = rsAll m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 112 c.toCut S' (.var 16) lim = true) (hL : (c.dirty ++ lim).all okq = true)
    {G : BitVec 64 → Prop}
    (hG : ∀ a, InLim (c.envAt k g st.data) (c.dirty ++ lim) a → scratch m0 S a ∨ G a)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 m0 [] σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 m0 [] σ1 st'.data ∧ RtPost rt S σ0 σ1 G m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent σ0 S 112 m0 []) ∧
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

/-- The writes of a walk in the frame's first 112 bytes are on the scratch stack. -/
theorem scr_of (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 112)) = true) {a : BitVec 64}
    (hin : InLim env L a) : scratch m0 S a ∨ False := by
  have hL1 : L.all okq = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [okq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at this ⊢
    omega
  have hL2 : L.all (fun q ↦ q.1 != 0 || decide (q.2.2 ≤ 112)) = true := by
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
    have hnwo : NoWrap (reg m0 .rdi) 32 := h.2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..)
    rw [X64.FinishGrow.inRange_nat hnwo] at h'
    unfold Apart at hap
    simp only at hap h1 h2
    omega


/-! ## Values and bytes -/

omit [Host] in
theorem shl5_b {b : BitVec 64} (hb : b.toNat ≤ 2 ^ 58) :
    (BinOp.apply .shl .W64 b (BitVec.ofNat 64 5)).toNat = 32 * b.toNat :=
  shl5_toNat (by omega)

omit [Host] in
theorem add16_b {b : BitVec 64} (hb : b.toNat ≤ 2 ^ 58) :
    (BinOp.apply .add .W64 b (BitVec.ofNat 64 16)).toNat = b.toNat + 16 := by
  have h16 : (BitVec.ofNat 64 16).toNat = 16 := rfl
  rw [add_toNat (by rw [h16]; omega), h16]

omit [Host] in
/-- The block's size the code computes, `33 · buckets + 16`. -/
theorem nb_b {b : BitVec 64} (hb : b.toNat ≤ 2 ^ 58) :
    (BinOp.apply .add .W64 (BinOp.apply .shl .W64 b (BitVec.ofNat 64 5))
      (BinOp.apply .add .W64 b (BitVec.ofNat 64 16))).toNat = nbN b := by
  rw [add_toNat (by rw [shl5_b hb, add16_b hb]; omega), shl5_b hb, add16_b hb]
  unfold nbN; omega

omit [Host] in
/-- The new control bytes are `32 · buckets` into the block. -/
theorem ctrl_eq {g : Nat → BitVec 64} (hb : (g 20).toNat ≤ 2 ^ 58)
    (hnw : (g 21).toNat + nbN (g 20) ≤ 2 ^ 64) :
    (ctrlOf g).toNat = (g 21).toNat + 32 * (g 20).toNat ∧
      ctrlOf g = g 21 + BitVec.ofNat 64 (32 * (g 20).toNat) := by
  have h1 : (ctrlOf g).toNat = (g 21).toNat + 32 * (g 20).toNat := by
    unfold ctrlOf
    rw [add_toNat (by rw [shl5_b hb]; unfold nbN at hnw; omega), shl5_b hb]
    omega
  refine ⟨h1, BitVec.eq_of_toNat_eq ?_⟩
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nbN at hnw; omega),
    Nat.mod_eq_of_lt (by unfold nbN at hnw; omega)]

omit [Host] in
theorem ctrlOff32 (b : Nat) : ctrlOff 32 b = 32 * b := by unfold ctrlOff; omega

omit [Host] in
/-- The empty table holds no key. -/
theorem mp_none {hash : UInt32 → Nat} (hr : t.Rep hash mp) (hm : t.mask = 0) (key : UInt32) :
    mp key = none := by
  cases hk : mp key with
  | none => rfl
  | some v =>
    obtain ⟨n, -, j, -, hfull, -, -⟩ := hr.reach key v hk
    rw [hm, Nat.and_zero] at hfull
    have h0 := (hr.empty hm).2.2 0 (by decide)
    unfold RawTable.Full at hfull
    rw [h0] at hfull
    exact absurd hfull (by decide)

omit [Host] in
theorem apart_symm {x y : BitVec 64} {n n' : Nat} (h : Apart x n y n') : Apart y n' x n := h.symm

/-- A byte of the frame's region is the function's. -/
theorem frame_ent (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {q : BitVec 64}
    (hq : InRange (rspOf m0 - BitVec.ofNat 64 112) 120 q) : Ent σ0 S 112 m0 [] q := by
  have hr := regions_ent h hS rfl (r := 0) (b := rspOf m0 - BitVec.ofNat 64 112) (n := 120) rfl
  obtain ⟨j, hj, rfl⟩ := inRange_exists' hr.1 hq
  exact hr.2 j hj

/-- A byte of the header is the function's. -/
theorem hdr_ent (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {q : BitVec 64}
    (hq : InRange (reg m0 .rdi) 32 q) : Ent σ0 S 112 m0 [] q := by
  have hr := regions_ent h hS rfl (r := 1) (b := reg m0 .rdi) (n := 32) rfl
  obtain ⟨j, hj, rfl⟩ := inRange_exists' hr.1 hq
  exact hr.2 j hj

omit [Host] in
/-- A byte of a block the runtime handed out is not the function's. -/
theorem blk_ne {σ1 : RtState} {d : MachineData} {p : BitVec 64} {n : Nat}
    (hH : Handed S σ0 σ1 (fun _ ↦ False) m0 d p n) {i : Nat} (hi : i < n) :
    ¬Ent σ0 S 112 m0 [] (p + BitVec.ofNat 64 i) := fun he ↦
  ProverX64V3Clmul.Shim.Callees.not_ent ((hH.2.2 i hi).1.imp_right (Or.imp_right False.elim)) he

/-- A callee's stack, entered 112 bytes below the entry's RSP with `n` bytes. -/
theorem stackOk_at (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) {n : Nat} (hn : n + 112 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 112) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) :
    StackOk d n := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -⟩ := h.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hf' := rsp_sub (x := rspOf m0) (n := 112) (by omega)
  have hown : ∀ i < S + 8, ¬σ0.own (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := fun i hi ↦
    h.2.1.2.2.2.1 _ (by unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
  refine ⟨by rw [hd, hf']; omega, by rw [hd, hf']; omega, fun i hi ↦ ?_⟩
  have := hk.getRt (hown (S - 112 - n + i) (by omega)) (hmap (S - 112 - n + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 112 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 112 - n + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hf']; omega), rsp_sub (by omega), hf',
      toNat_add_ofNat _ _ (by omega), hlo]
    omega
  rw [hd, he]
  exact this

/-- A byte of a callee's scratch stack is the caller's stack: data memory, not the runtime's, on
the entry's stack. -/
theorem scr_facts (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : Sc + 112 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 112) {q : BitVec 64} (hq : scratch d Sc q) :
    (m0.dmem.get? q).isSome ∧ ¬σ0.own q ∧ scratchRet m0 S q := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := h.2.1
  have hf' := rsp_sub (x := rspOf m0) (n := 112) (by omega)
  unfold scratch at hq
  rw [hd] at hq
  have h3 : (rspOf m0 - BitVec.ofNat 64 112 - BitVec.ofNat 64 Sc).toNat =
      (rspOf m0).toNat - 112 - Sc := by rw [rsp_sub (by omega), hf']
  rw [inRange_iff (by omega), h3] at hq
  obtain ⟨hm, ho⟩ := ProverX64V3Clmul.Shim.Callees.stack_ok (pre_fpre h) (a := q) (by omega) (by omega)
  refine ⟨hm, ho, ?_⟩
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The header's items word is no byte of the frame's writes nor of the header's first 24. -/
theorem items_not_inLim (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) {env : Env}
    (he : env.regions = rsAll m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 120)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    {i : Nat} (hi : i < 8) : ¬InLim env L (reg m0 .rdi + 24#64 + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hq' := List.all_eq_true.mp hL q hq
  have hnwo : NoWrap (reg m0 .rdi) 32 := h.2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..)
  have hx : (reg m0 .rdi + 24#64 + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + 24 + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by unfold NoWrap at hnwo; omega)]
    omega
  have hap := (List.pairwise_cons.mp (all_facts h hS).2).1 (reg m0 .rdi, 32)
    (List.mem_append_left _ (List.mem_singleton_self _))
  unfold Apart at hap
  simp only at hap
  rw [hx] at h1 h2
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi'⟩ <;> simp at hq' <;> simp [rsAll, frameRs, objAddrs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    unfold NoWrap at hnwo
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    omega

/-- **A leaf at a cut inside the function**, the leaf's writes in the frame's first 112 bytes,
no new region, the next cut's facts from the leaf's frame. -/
theorem next_mid {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 112 (Out σ0 S 112 m0 []) NoH A P g st (rtRel σ0.own))
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 4 S' [(0, 0, 112)] = true)
    (hwl : writesWithin S' [(0, 0, 112)] = true) (hlen : B.rs.length ≤ 4) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hcv : (A.dirty ++ [(0, 0, 112)]).all (covered σ [] A B) = true)
    (hP : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(0, 0, 112)]) →
      Kept st.data.dmem st'.data.dmem → st'.data.df = st.data.df →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 112 (Out σ0 S 112 m0 []) NoH B P' (gOf σ (A.envAt k g st.data)) st' (rtRel σ0.own) :=
  hA.next hm hpc (lim := [(0, 0, 112)]) hok (fresh2_none hlen) (fun q hq ↦ by rw [hal] at hq; cases hq)
    (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a ha ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (ha.elim id False.elim)))
    (hP (hm.sameOutside_within hA.wf hwl) (hm.kept_ro hA.wf) hm.df)

/-! ## The branch conditions -/

theorem gt_false {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : ((SBool.cmp .ult .W64 a (.lit n)).not.and (SBool.cmp .eq .W64 a (.lit n)).not).eval env =
      false) : (a.eval env).toNat ≤ n := by
  simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> by_cases h2 : (a.eval env).toNat = n <;> simp [h1, h2]
  omega

theorem gt_true {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : ((SBool.cmp .ult .W64 a (.lit n)).not.and (SBool.cmp .eq .W64 a (.lit n)).not).eval env =
      true) : n < (a.eval env).toNat := by
  simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> by_cases h2 : (a.eval env).toNat = n <;> simp [h1, h2]
  omega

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

theorem le0_true {env : Env} {a : Sym}
    (hc : ((SBool.cmp .ult .W64 a (.lit 0)).or (SBool.cmp .eq .W64 a (.lit 0))).eval env = true) :
    (a.eval env).toNat = 0 := by
  simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat = 0 <;> simp [h1]

end

end ProverX64V3Clmul.Shim.Start.HintsRehash
