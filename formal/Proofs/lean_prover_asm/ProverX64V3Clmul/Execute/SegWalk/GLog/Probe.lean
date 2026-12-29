module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.IdxEnv
public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.Walk

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the probe of the shared index

Every copy looks its key `y` up in the shared `GPow`'s index (RAX the `GPow`) with the same code,
up to registers: the tag byte of `y`'s home slot (`sTag`), then the slots from it (`sSlot`), the
leaves' terms `HomeSlot`'s. `idx_probe` follows that code under any invariant `I` that a leaf
writing nothing and leaving RAX the `GPow` keeps, `I` holding the machine's memory as at the
copy's entry, RSP `R` and RAX the `GPow`: to the miss (`Index::find` is `None`) or to a leaf of the
loop's walk at the slot holding `y` (`Some e`), the copy's own code from there.

`GI`, `GI.quiet`: such an invariant, the machine as at the copy's entry (`genv_rsp`, `genv_gpow`).

The probe is a walk of any run `ρ` whose bytes the environments' regions are (`OIn`); `genv_in`: the environments of `walk::<Segment>` have them.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf probe_loop find_of_empty)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf find_of_tag_clear)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn walk_in)

@[expose] public section

/-- **A walk's machine as at the copy's entry**: memory, RSP `R`, RAX the `GPow`, the direction
flag clear. -/
def GI (z : HCtx) (m : MachineData) : Prop :=
  m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga ∧ m.df = false

end

public section

variable [Kraken.Labels] {z : HCtx}

/-- **`GI` after a leaf** that stores nothing, RSP `R`, RAX the `GPow`. -/
theorem GI.quiet {m m' : MachineData} {ex : List Region} {ret : BitVec 64} {S : SState}
    (h : GI z m) (hwf : (genv z m ex ret).WFRo) (hm : Match (genv z m ex ret) S m')
    (hmem : S.mem = []) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hax : S.reg .rax = some (.ptr 2 0)) : GI z m' :=
  ⟨(hm.dmem_eq_ro hwf hmem).trans h.1, (hm.regs .rsp _ hrsp).trans genv_rsp,
    (hm.regs .rax _ hax).trans genv_gpow, hm.df.trans h.2.2.2⟩

end

@[expose] public section

variable [Kraken.Labels]

/-- **A leaf keeps `I`** in the walks' environments `E`: a walk from a machine of `I` that ends at
the leaf `S` ends at a machine of `I`. -/
def KeepsE (E : MachineData → List Region → Env) (I : MachineData → Prop) (S : SState) : Prop :=
  ∀ ⦃m m' : MachineData⦄ ⦃ex : List Region⦄, I m → (E m ex).WFRo → Match (E m ex) S m' → I m'

/-- **The walks' environments are the machine's**: its memory, its registers, its vector
registers. -/
structure RegsE (E : MachineData → List Region → Env) : Prop where
  mem : ∀ (m : MachineData) (ex : List Region), (E m ex).mem0 = m.dmem
  regs : ∀ (m : MachineData) (ex : List Region) (r : Reg64), (E m ex).regs r = reg m r
  zmms : ∀ (m : MachineData) (ex : List Region) (v : RegMm), (E m ex).zmms v = m.zmms.get512 v

end

public section

variable [Kraken.Labels]

/-- A register a leaf keeps (`S.reg r` its atom): the walk's start's. -/
theorem RegsE.keep {E : MachineData → List Region → Env} (hE : RegsE E) {m m' : MachineData}
    {ex : List Region} {S : SState} (hm : Match (E m ex) S m') {r : Reg64}
    (h : S.reg r = some (.reg r)) : reg m' r = reg m r :=
  (hm.regs _ _ h).trans (hE.regs _ _ _)

end

public section

variable [Host] {k : Nat} {ρ : RunCfg}

/-- **A walk under the run `ρ`, its leaves by a property** (`walk_cases`), from an environment whose regions are the run's. -/
theorem walk_inC (hR : ρ.Ok) {prog : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env} (hp : Placed prog k) {i : Nat} {S : SState}
    {lv : List Leaf} (hw : run prog jt cuts i S = some lv) (hwf : env.WFRo) (hin : OIn ρ env) {st : MachineState} (hd : env.mem0 = st.data.dmem)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually ρ.tr R st') : Eventually ρ.tr R st :=
  walk_in hR hp hw hwf hin (LoopEnv.allOf_forall hret) hpc hm (LoopEnv.allOf_forall cont) hd

/-- **The regions of a walk's environment are the run's**: the frame, the segment, the `GPow`, and the walk's own, which it only reads. -/
theorem genv_in {z : HCtx} (hR : ρ.Ok) (hI : HIn ρ z) {m : MachineData} {ex : List Region} {ret : BitVec 64}
    (hex : ∀ e ∈ ex, ∀ i < e.2, ρ.Rd m.dmem (e.1 + BitVec.ofNat 64 i)) : OIn ρ (genv z m ex ret) := by
  intro r b n hb i hi
  change (gRegs z ++ ex)[r]? = some (b, n) at hb
  change ρ.Rd m.dmem _ ∧ (r ∉ gRo ex.length → ρ.Wr m.dmem _)
  match r with
  | 0 => obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [gRegs] using hb
         exact (hR.stk _ _ (hI.frame _ (ProverAsm.Runtime.inRange_at _ hi))).imp_right fun h _ ↦ h
  | 1 => obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [gRegs] using hb
         exact (hI.seg _ _ (ProverAsm.Runtime.inRange_at _ hi)).imp_right fun h _ ↦ h
  | 2 => obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [gRegs] using hb
         exact ⟨hI.ga _ _ (ProverAsm.Runtime.inRange_at _ hi), fun h ↦ absurd List.mem_cons_self h⟩
  | j + 3 =>
    have hj : ex[j]? = some (b, n) := hb
    refine ⟨hex _ (List.mem_of_getElem? hj) i hi, fun h ↦ absurd (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 ?_, Nat.add_comm 3 j⟩)) h⟩
    exact (List.getElem?_eq_some_iff.mp hj).1

/-- **A part of a block of the `GPow`** is the run's to read. -/
theorem gblock_rd {z : HCtx} (hI : HIn ρ z) (H : HFrame z) {b : Region} (hb : b ∈ z.gh.blocks z.s.mem.g) {o n : Nat} (ho : o + n ≤ b.2) (d : DataMem) :
    ∀ i < n, ρ.Rd d (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun _ hi ↦
  hI.gblocks d _ ⟨b, hb, inRange_of_off (H.on.held.disj.1 _ (by simp [segRegions, hb])) ho (ProverAsm.Runtime.inRange_at _ hi)⟩

/-- **The probe of a `GPow`'s index `co`, inlined, for any copy**: `prog`'s code at `k`, its walks
in the environments `E` (from a machine and the walk's own regions), under an invariant `I` of the
machine. From the tag test (`iT`, the state `STag`, the tag byte in region `rT`) of the key `y`'s
home slot: `mR` the mask, `nR` the slot count, `sR` the tag bit's shift, `tR` the tags, `iR` the
home slot, `kS` the key. The walks: the tag test's (`iT`: the bit clear to the miss `iM`, no slots
the panic `iP`, else the loop `iL`, `pR` the slots) and the loop's (`iL`, the state `SSlot`, the
slot in region `rS`: an empty slot to the miss, the leaves `fs` where the slot holds `y`, else the
next slot; a leaf of `fs` may stop anywhere but at a call). `tagE` and `slotE` are the copy's environments at the tag byte and at a slot; the
other leaves store nothing, keep `I` and `ks`.

The machine reaches the miss with `Index::find y` `None`, `I`, memory and `ks` as at the tag test;
or a leaf of `fs`, from a machine `m` of the loop (`I`, memory and `ks` as at the tag test) in the
slot's environment, the slot's exponent `e` (its `8`, a `u32`), with `Some e`. -/
theorem index_probe {prog : List Directive} (hpl : Placed prog k) (hR : ρ.Ok) {co : Co} {d : DataMem}
    (hco : co.At d) {E : MachineData → List Region → Env} (hE : RegsE E)
    {I : MachineData → Prop}
    {jt : List (Nat × Nat)} {iT iL iM iP : Nat} {cT cL : List Nat}
    {tR iR sR nR mR pR : Reg64} {rT rS : Nat} {kS : Sym} {ks : List Reg64} {fs : List Leaf}
    {STag SSlot ST0 ST1 ST2 SL0 SL3 : SState}
    (hwT : run prog jt cT iT STag = some
      [⟨[(clearAt rT sR, true)], ST0, .at iM⟩,
       ⟨[(zeroAt nR, true), (clearAt rT sR, false)], ST1, .at iP⟩,
       ⟨[(zeroAt nR, false), (clearAt rT sR, false)], ST2, .at iL⟩])
    (hwL : run prog jt cL iL SSlot = some
      (⟨[(emptyAt rS, true)], SL0, .at iM⟩ :: fs ++
        [⟨[(keyAt rS kS, false), (emptyAt rS, false)], SL3, .at iL⟩]))
    (hfs : ∀ lf ∈ fs, (keyAt rS kS, true) ∈ lf.conds ∧ (emptyAt rS, false) ∈ lf.conds ∧
      ∀ env, lf.stop.RetOk env k)
    (tagE : ∀ (m : MachineData) (q : Nat), I m → q < co.n → reg m tR = co.tags →
      reg m iR = BitVec.ofNat 64 q → ∃ ex, OIn ρ (E m ex) ∧ (E m ex).WFRo ∧ Match (E m ex) STag m ∧
        (E m ex).load rT 0 1 = BitVec.ofNat 64 (co.t.tags[q]!).toNat)
    (slotE : ∀ (m : MachineData) (q : Nat), I m → q < co.n → reg m pR = co.slots →
      reg m iR = BitVec.ofNat 64 q → ∃ ex, OIn ρ (E m ex) ∧ (E m ex).WFRo ∧ Match (E m ex) SSlot m ∧
        (E m ex).load rS 0 8 = (co.t.slots[q]!).1.lane.toBitVec ∧
        (E m ex).load rS 8 4 = BitVec.ofNat 64 (co.t.slots[q]!).2)
    (kT0 : KeepsE E I ST0) (kT2 : KeepsE E I ST2) (kL0 : KeepsE E I SL0) (kL3 : KeepsE E I SL3)
    (hT0 : ST0.mem = [] ∧ ∀ r ∈ ks, ST0.reg r = some (.reg r))
    (hT2 : ST2.mem = [] ∧ ∀ r ∈ mR :: iR :: ks, ST2.reg r = some (.reg r))
    (hT2p : ∀ ⦃m m' : MachineData⦄ ⦃ex : List Region⦄, I m → (E m ex).WFRo →
      Match (E m ex) ST2 m' → reg m' pR = co.slots)
    (hL0 : SL0.mem = [] ∧ ∀ r ∈ ks, SL0.reg r = some (.reg r))
    (hL3 : SL3.mem = [] ∧ (∀ r ∈ mR :: pR :: ks, SL3.reg r = some (.reg r)) ∧
      SL3.reg iR = some (nextAt iR mR))
    {st : MachineState} (P : I st.data) (hpc : st.pc = Host.addrOf (k + iT)) {y : BitVec 64}
    (hkS : ∀ (m : MachineData) (ex : List Region), m.dmem = st.data.dmem →
      (∀ r ∈ ks, reg m r = reg st.data r) → kS.eval (E m ex) = y)
    (hmR : reg st.data mR = BitVec.ofNat 64 (co.n - 1))
    (hnR : reg st.data nR = BitVec.ofNat 64 co.n)
    (hsR : reg st.data sR = mixB y >>> co.e)
    (htR : reg st.data tR = co.tags)
    (hiR : reg st.data iR = BitVec.ofNat 64 (homeOf co y))
    {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iM) → I st'.data →
      st'.data.dmem = st.data.dmem → (∀ r ∈ ks, reg st'.data r = reg st.data r) →
      co.t.find (kOf y) = none → Eventually ρ.tr R st')
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → m.dmem = st.data.dmem → (∀ r ∈ ks, reg m r = reg st.data r) →
      (E m ex).WFRo → lf.Holds (E m ex) k st' →
      (E m ex).load rS 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      co.t.find (kOf y) = some e → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  have hn2 := hco.n_pos
  have hhl := hco.home_lt y
  -- The tag test.
  obtain ⟨exT, hinT, hwfT, hmT, hbT⟩ := tagE st.data (homeOf co y) P hhl htR hiR
  set envT := E st.data exT with henvT
  obtain ⟨t0mem, t0keep⟩ := hT0
  obtain ⟨t2mem, t2keep⟩ := hT2
  refine walk_in hR hpl hwT hwfT hinT ⟨trivial, trivial, trivial, trivial⟩ hpc hmT
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨_, hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩ (hE.mem _ _)
  · -- The tag bit clear: a miss.
    have hc' : (clearAt rT sR).eval envT = true := hc
    rw [clearAt_eval _ _ hbT] at hc'
    have hf := find_of_tag_clear hco (y := y) (r := envT.regs sR) ((hE.regs _ _ _).trans hsR)
      (by simp only [Bool.not_eq_true'] at hc'; exact hc')
    exact miss st1 hpc1 (kT0 P hwfT hm1) ((hm1.dmem_eq_ro hwfT t0mem).trans (hE.mem _ _))
      (fun r hr ↦ (hm1.regs r _ (t0keep r hr)).trans (hE.regs _ _ _)) hf
  · -- No slots: excluded.
    have hc' : (zeroAt nR).eval envT = true := hc
    rw [zeroAt_eval (n := co.n) ((hE.regs _ _ _).trans hnR)
      (lt_of_le_of_lt hco.n_le (by decide))] at hc'
    have := of_decide_eq_true hc'
    omega
  -- The loop, from the home slot.
  have P1 := kT2 P hwfT hm1
  have hd1 : st1.data.dmem = st.data.dmem := (hm1.dmem_eq_ro hwfT t2mem).trans (hE.mem _ _)
  have k1 : ∀ r ∈ mR :: iR :: ks, reg st1.data r = reg st.data r :=
    fun r hr ↦ (hm1.regs r _ (t2keep r hr)).trans (hE.regs _ _ _)
  have h1pR : reg st1.data pR = co.slots := hT2p P hwfT hm1
  obtain ⟨l0mem, l0keep⟩ := hL0
  obtain ⟨l3mem, l3keep, l3iR⟩ := hL3
  let Inv (j : Nat) (st2 : MachineState) : Prop :=
    st2.pc = Host.addrOf (k + iL) ∧ I st2.data ∧
      st2.data.dmem = st.data.dmem ∧ reg st2.data mR = BitVec.ofNat 64 (co.n - 1) ∧
      reg st2.data pR = co.slots ∧
      reg st2.data iR = BitVec.ofNat 64 ((homeOf co y + j) % co.n) ∧
      ∀ r ∈ ks, reg st2.data r = reg st.data r
  refine probe_loop (c := co) hco.wf (y := y) Inv
    (fun j st2 ⟨hpc2, P2, hd2, h2mR, h2pR, h2iR, k2⟩ hj hfull next ↦ ?_)
    ⟨hpc1, P1, hd1, (k1 mR (by simp)).trans hmR, h1pR,
      by rw [Nat.add_zero, Nat.mod_eq_of_lt hhl, k1 iR (by simp)]; exact hiR,
      fun r hr ↦ k1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))⟩
  -- One slot, `q` (offset `j` from the home slot).
  set q := (homeOf co y + j) % co.n with hqDef
  have hq : q < co.n := Nat.mod_lt _ (by omega)
  obtain ⟨exS, hinS, hwfS, hmS, hkeyS, hexp⟩ := slotE st2.data q P2 hq h2pR h2iR
  set envS := E st2.data exS with henvS
  have he32 : (co.t.slots[q]!).2 < 2 ^ 32 :=
    lt_of_lt_of_eq (LoopEnv.lt_of_wordAt (hco.exp q hq)) (by norm_num)
  have hkS2 : kS.eval envS = y := hkS st2.data _ hd2 k2
  refine walk_inC hR hpl hwL hwfS hinS (hE.mem _ _) (fun lf hlf ↦ ?_) hpc2 hmS fun lf hlf st3 hH0 ↦ ?_
  · -- Every leaf is at a cut.
    rcases List.mem_append.mp hlf with hlf | hlf
    · rcases List.mem_cons.mp hlf with rfl | hlf
      · trivial
      · exact (hfs lf hlf).2.2 _
    · rw [List.mem_singleton.mp hlf]; trivial
  have hH := hH0
  obtain ⟨hm3, hc, hpc3⟩ := hH0
  rcases List.mem_append.mp hlf with hlf | hlf
  rotate_left
  · -- Another key: the next slot.
    obtain rfl := List.mem_singleton.mp hlf
    have hk' : (keyAt rS kS).eval envS = false := hc.1
    have hne' : (emptyAt rS).eval envS = false := hc.2.1
    rw [keyAt_eval hkeyS, hkS2] at hk'
    rw [emptyAt_eval hkeyS] at hne'
    have k3 : ∀ r ∈ mR :: pR :: ks, reg st3.data r = reg st2.data r :=
      fun r hr ↦ (hm3.regs r _ (l3keep r hr)).trans (hE.regs _ _ _)
    refine next st3 (fun h0 ↦ ?_) (fun h1 ↦ ?_) ⟨hpc3, kL3 P2 hwfS hm3,
      ((hm3.dmem_eq_ro hwfS l3mem).trans (hE.mem _ _)).trans hd2,
      (k3 mR (by simp)).trans h2mR, (k3 pR (by simp)).trans h2pR, ?_,
      fun r hr ↦ (k3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (k2 r hr)⟩
    · exact absurd (k_eq_zero.mp h0) (of_decide_eq_false hne')
    · rw [h1] at hk'
      exact of_decide_eq_false hk' (UInt64.toBitVec_ofBitVec y)
    · rw [show reg st3.data iR = _ from hm3.regs _ _ l3iR,
        nextAt_eval hco hq ((hE.regs _ _ _).trans h2iR) ((hE.regs _ _ _).trans h2mR), ← Nat.add_assoc,
        Nat.add_mod (homeOf co y + j) 1, ← hqDef]
      rw [show (1 : Nat) % co.n = 1 from Nat.mod_eq_of_lt (by omega)]
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- An empty slot: a miss.
    have hc' : (emptyAt rS).eval envS = true := hc.1
    rw [emptyAt_eval hkeyS] at hc'
    have h0 : (co.t.slots[q]!).1 = 0 := k_eq_zero.mpr (of_decide_eq_true hc')
    exact miss st3 hpc3 (kL0 P2 hwfS hm3)
      (((hm3.dmem_eq_ro hwfS l0mem).trans (hE.mem _ _)).trans hd2)
      (fun r hr ↦ ((hm3.regs r _ (l0keep r hr)).trans (hE.regs _ _ _)).trans (k2 r hr))
      (find_of_empty hco.wf hj hfull h0)
  · -- `y` in the slot: `Index::find` gives its exponent.
    obtain ⟨hk, hne, -⟩ := hfs lf hlf
    have hk' : (keyAt rS kS).eval envS = true := mem_of_allOf hc hk
    have hne' : (emptyAt rS).eval envS = false := mem_of_allOf hc hne
    rw [keyAt_eval hkeyS, hkS2] at hk'
    rw [emptyAt_eval hkeyS] at hne'
    exact found lf hlf st2.data _ st3 _ P2 hd2 k2 hwfS hH hexp he32
      (find_of_slot hco.wf hq (of_decide_eq_true hk') (of_decide_eq_false hne'))

end

public section

variable [Host] {k : Nat} {ρ : RunCfg} {z : HCtx}

/-- **The probe of the shared index**, from the tag test (`iT`, `sTag tR iR`) of the key `y`'s home
slot under the invariant `I`: `mR` the mask, `nR` the slot count, `sR` the tag bit's shift, `tR`
the tags, `iR` the home slot, the key `kS` (`y` wherever memory and `ks` are as at the start). The
walks: the tag test's (`iT`: the bit clear to the miss `iM`, no slots the panic `iP`, else the loop
`iL` with `pR` the slots) and the loop's (`iL`: an empty slot to the miss, the leaves `fs` where the
slot holds `y`, else the next slot). The tag test's and the loop's other leaves store nothing,
leave RAX the `GPow` and keep `ks`.

The machine reaches the miss with `Index::find y` `None`, `I`, memory and `ks` as at the tag test;
or a leaf of `fs`, from a machine `m` of the loop (`I`, memory and `ks` as at the tag test) in the
slot's environment, the slot's exponent `e` (its `8`, a `u32`), with `Some e`. -/
theorem idx_probe (hpl : Placed code k) (hR : ρ.Ok) (hI : HIn ρ z) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
    {I : MachineData → Prop}
    (hIon : ∀ {m : MachineData}, I m → m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga)
    (hIq : ∀ {m m' : MachineData} {ex : List Region} {ret : BitVec 64} {S : SState}, I m →
      (genv z m ex ret).WFRo → Match (genv z m ex ret) S m' → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rax = some (.ptr 2 0) → I m')
    {jt : List (Nat × Nat)} {iT iL iM iP : Nat} {cT cL : List Nat}
    {tR iR sR nR mR pR : Reg64} {kS : Sym} {ks : List Reg64} {fs : List Leaf}
    {ST0 ST1 ST2 SL0 SL3 : SState}
    (hwT : run code jt cT iT (sTag tR iR) = some
      [⟨[(clearAt 3 sR, true)], ST0, .at iM⟩,
       ⟨[(zeroAt nR, true), (clearAt 3 sR, false)], ST1, .at iP⟩,
       ⟨[(zeroAt nR, false), (clearAt 3 sR, false)], ST2, .at iL⟩])
    (hwL : run code jt cL iL (sSlot pR iR) = some
      (⟨[(emptyAt 3, true)], SL0, .at iM⟩ :: fs ++
        [⟨[(keyAt 3 kS, false), (emptyAt 3, false)], SL3, .at iL⟩]))
    (hfs : ∀ lf ∈ fs, (keyAt 3 kS, true) ∈ lf.conds ∧ (emptyAt 3, false) ∈ lf.conds ∧
      ∃ i, lf.stop = .at i)
    (hT0 : Quiet ST0 ks ∧ ST0.reg .rax = some (.ptr 2 0))
    (hT2 : Quiet ST2 (mR :: iR :: ks) ∧ ST2.reg .rax = some (.ptr 2 0) ∧
      ST2.reg pR = some (.load 2 32 8))
    (hL0 : Quiet SL0 ks ∧ SL0.reg .rax = some (.ptr 2 0))
    (hL3 : Quiet SL3 (mR :: pR :: ks) ∧ SL3.reg .rax = some (.ptr 2 0) ∧
      SL3.reg iR = some (nextAt iR mR))
    {st : MachineState} (P : I st.data) (hpc : st.pc = Host.addrOf (k + iT)) {y : BitVec 64}
    (hkS : ∀ (m : MachineData) (ex : List Region) (ret : BitVec 64), m.dmem = st.data.dmem →
      (∀ r ∈ ks, reg m r = reg st.data r) → kS.eval (genv z m ex ret) = y)
    (hmR : reg st.data mR = BitVec.ofNat 64 ((idxOf z.gh z.s.mem.g).n - 1))
    (hnR : reg st.data nR = BitVec.ofNat 64 (idxOf z.gh z.s.mem.g).n)
    (hsR : reg st.data sR = mixB y >>> (idxOf z.gh z.s.mem.g).e)
    (htR : reg st.data tR = z.gh.index.tags)
    (hiR : reg st.data iR = BitVec.ofNat 64 (homeOf (idxOf z.gh z.s.mem.g) y))
    {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iM) → I st'.data →
      st'.data.dmem = st.data.dmem → (∀ r ∈ ks, reg st'.data r = reg st.data r) →
      z.s.mem.g.index.find (kOf y) = none → Eventually ρ.tr R st')
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → m.dmem = st.data.dmem → (∀ r ∈ ks, reg m r = reg st.data r) →
      (genv z m ex 0).WFRo → lf.Holds (genv z m ex 0) k st' →
      (genv z m ex 0).load 3 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      z.s.mem.g.index.find (kOf y) = some e → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  have hco := H.on.held.co
  obtain ⟨⟨t0mem, t0rsp, t0keep⟩, t0ax⟩ := hT0
  obtain ⟨⟨t2mem, t2rsp, t2keep⟩, t2ax, t2pR⟩ := hT2
  obtain ⟨⟨l0mem, l0rsp, l0keep⟩, l0ax⟩ := hL0
  obtain ⟨⟨l3mem, l3rsp, l3keep⟩, l3ax, l3iR⟩ := hL3
  refine index_probe hpl hR hco (E := fun m ex ↦ genv z m ex 0) ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ hwT hwL
    (fun lf hlf ↦ ⟨(hfs lf hlf).1, (hfs lf hlf).2.1, fun _ ↦ by
      obtain ⟨i, hi⟩ := (hfs lf hlf).2.2
      rw [hi]; trivial⟩)
    (fun m q Pm hq ht hi ↦ ?_) (fun m q Pm hq hp hi ↦ ?_)
    (fun _ _ _ Pm hwf hm ↦ hIq Pm hwf hm t0mem t0rsp t0ax)
    (fun _ _ _ Pm hwf hm ↦ hIq Pm hwf hm t2mem t2rsp t2ax)
    (fun _ _ _ Pm hwf hm ↦ hIq Pm hwf hm l0mem l0rsp l0ax)
    (fun _ _ _ Pm hwf hm ↦ hIq Pm hwf hm l3mem l3rsp l3ax)
    ⟨t0mem, t0keep⟩ ⟨t2mem, t2keep⟩
    (fun m _ _ Pm _ hm ↦ (hm.regs _ _ t2pR).trans
      (genv_idx (by rw [(hIon Pm).1]; exact H.on.held.idx)).1)
    ⟨l0mem, l0keep⟩ ⟨l3mem, l3keep, l3iR⟩ P hpc (fun m ex hd hk ↦ hkS m ex 0 hd hk)
    hmR hnR hsR htR hiR miss found
  · -- The tag byte of slot `q`.
    obtain ⟨hd, hr, hax⟩ := hIon Pm
    exact ⟨[(z.gh.index.tags + BitVec.ofNat 64 q, 1)], genv_in hR hI (fun e he ↦ by
      rw [List.mem_singleton.1 he]
      exact gblock_rd hI H (b := (z.gh.index.tags, z.s.mem.g.index.slots.size)) (by simp [GPowHdr.blocks, IndexHdr.blocks]) hq _), genv_tag H hd hr (by rw [hd]; exact hw0) hq ht hi hax 0⟩
  · -- Slot `q`: its key, and its exponent at its `8`.
    obtain ⟨hd, hr, hax⟩ := hIon Pm
    obtain ⟨hwfS, hmS, hkeyS, hexpS⟩ := genv_slot H hd hr (by rw [hd]; exact hw0) hq hp hi hax 0
    have hb3 : (genv z m [(z.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)] 0).base 3 =
        z.gh.index.slots + BitVec.ofNat 64 (16 * q) :=
      genv_base_ex (j := 0)
        (show [(z.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)][0]? = some _ from rfl)
    exact ⟨_, genv_in hR hI (fun e he ↦ by
      rw [List.mem_singleton.1 he]
      exact gblock_rd hI H (b := (z.gh.index.slots, 16 * z.s.mem.g.index.slots.size)) (by simp [GPowHdr.blocks, IndexHdr.blocks])
        (show 16 * q + 16 ≤ 16 * z.s.mem.g.index.slots.size by
          have : q < z.s.mem.g.index.slots.size := hq
          omega) _), hwfS, hmS, hkeyS, LoopEnv.load_of_wordAt hb3 hexpS⟩

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
