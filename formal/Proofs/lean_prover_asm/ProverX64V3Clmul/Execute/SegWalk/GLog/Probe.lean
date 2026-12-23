module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.IdxEnv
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
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf probe_loop find_of_empty)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf find_of_tag_clear)

@[expose] public section

/-- **A walk's machine as at the copy's entry**: memory, RSP `R`, RAX the `GPow`, the direction
flag clear. -/
def GI (z : HCtx) (m : MachineData) : Prop :=
  m.dmem = z.m0.dmem ∧ rspOf m = z.R ∧ reg m .rax = z.ga ∧ m.df = false

end

public section

variable [Kraken.Labels] {z : HCtx}

/-- RSP `R`, in a walk's environment. -/
theorem genv_rsp {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 0 8).eval (genv z m ex ret) = z.R := by
  rw [show (Sym.ptr 0 8).eval (genv z m ex ret) = z.R - 8#64 + BitVec.ofNat 64 8 from
    LoopEnv.env_ptr (show (gRegs z)[0]? = some (z.R - 8#64, frameRegBytes) from rfl) 8]
  exact BitVec.sub_add_cancel _ _

/-- The `GPow`, in a walk's environment. -/
theorem genv_gpow {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 2 0).eval (genv z m ex ret) = z.ga := by
  rw [show (Sym.ptr 2 0).eval (genv z m ex ret) = z.ga + BitVec.ofNat 64 0 from
    LoopEnv.env_ptr (show (gRegs z)[2]? = some (z.ga, gpowBytes) from rfl) 0]
  exact BitVec.add_zero _

/-- **`GI` after a leaf** that stores nothing, RSP `R`, RAX the `GPow`. -/
theorem GI.quiet {m m' : MachineData} {ex : List Region} {ret : BitVec 64} {S : SState}
    (h : GI z m) (hwf : (genv z m ex ret).WFRo) (hm : Match (genv z m ex ret) S m')
    (hmem : S.mem = []) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hax : S.reg .rax = some (.ptr 2 0)) : GI z m' :=
  ⟨(hm.dmem_eq_ro hwf hmem).trans h.1, (hm.regs .rsp _ hrsp).trans genv_rsp,
    (hm.regs .rax _ hax).trans genv_gpow, hm.df.trans h.2.2.2⟩

end

public section

variable [Host] {k : Nat} {z : HCtx}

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
theorem idx_probe (hpl : Placed code k) (H : HFrame z) (hw0 : GWords z z.m0.dmem)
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
      z.s.mem.g.index.find (kOf y) = none → Eventually (step1 Host.exe) R st')
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → m.dmem = st.data.dmem → (∀ r ∈ ks, reg m r = reg st.data r) →
      (genv z m ex 0).WFRo → lf.Holds (genv z m ex 0) k st' →
      (genv z m ex 0).load 3 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      z.s.mem.g.index.find (kOf y) = some e → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hco := H.on.held.co
  set co := idxOf z.gh z.s.mem.g with hcoDef
  have hn2 := hco.n_pos
  have hhl := hco.home_lt y
  obtain ⟨hd0, hr0, hax0⟩ := hIon P
  -- The tag test.
  obtain ⟨hwfT, hmT, hbT⟩ := genv_tag H hd0 hr0 (by rw [hd0]; exact hw0) (t := tR) (i := iR)
    (q := homeOf co y) hhl htR hiR hax0 0
  set envT := genv z st.data [(z.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)] 0 with henvT
  obtain ⟨⟨t0mem, t0rsp, t0keep⟩, t0ax⟩ := hT0
  obtain ⟨⟨t2mem, t2rsp, t2keep⟩, t2ax, t2pR⟩ := hT2
  refine walk_then hpl hwT hwfT ⟨trivial, trivial, trivial, trivial⟩ hpc hmT
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨_, hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The tag bit clear: a miss.
    have hc' : (clearAt 3 sR).eval envT = true := hc
    rw [clearAt_eval _ _ hbT] at hc'
    have hf := find_of_tag_clear hco (y := y) (r := envT.regs sR) hsR
      (by simp only [Bool.not_eq_true'] at hc'; exact hc')
    exact miss st1 hpc1 (hIq P hwfT hm1 t0mem t0rsp t0ax) (hm1.dmem_eq_ro hwfT t0mem)
      (fun r hr ↦ hm1.regs r _ (t0keep r hr)) hf
  · -- No slots: excluded.
    have hc' : (zeroAt nR).eval envT = true := hc
    rw [zeroAt_eval (n := co.n) hnR (lt_of_le_of_lt hco.n_le (by decide))] at hc'
    have := of_decide_eq_true hc'
    omega
  -- The loop, from the home slot.
  have P1 := hIq P hwfT hm1 t2mem t2rsp t2ax
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwfT t2mem
  have k1 : ∀ r ∈ mR :: iR :: ks, reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r _ (t2keep r hr)
  have h1pR : reg st1.data pR = z.gh.index.slots :=
    (hm1.regs _ _ t2pR).trans (genv_idx (by rw [hd0]; exact H.on.held.idx)).1
  obtain ⟨⟨l0mem, l0rsp, l0keep⟩, l0ax⟩ := hL0
  obtain ⟨⟨l3mem, l3rsp, l3keep⟩, l3ax, l3iR⟩ := hL3
  let Inv (j : Nat) (st2 : MachineState) : Prop :=
    st2.pc = Host.addrOf (k + iL) ∧ I st2.data ∧
      st2.data.dmem = st.data.dmem ∧ reg st2.data mR = BitVec.ofNat 64 (co.n - 1) ∧
      reg st2.data pR = z.gh.index.slots ∧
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
  obtain ⟨hd2', hr2, hax2⟩ := hIon P2
  obtain ⟨hwfS, hmS, hkeyS, hexpS⟩ := genv_slot H hd2' hr2 (by rw [hd2']; exact hw0) (p := pR)
    (i := iR) hq
    h2pR h2iR hax2 0
  set envS := genv z st2.data [(z.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)] 0 with henvS
  have hb3 : envS.base 3 = z.gh.index.slots + BitVec.ofNat 64 (16 * q) :=
    genv_base_ex (j := 0) (show [(z.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)][0]? = some _
      from rfl)
  have hkeyS' : envS.load 3 0 8 = (co.t.slots[q]!).1.lane.toBitVec := hkeyS
  have he32 : (co.t.slots[q]!).2 < 2 ^ 32 :=
    lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hexpS) (by norm_num)
  have hexp : envS.load 3 8 4 = BitVec.ofNat 64 (co.t.slots[q]!).2 :=
    LoopEnv.load_of_wordAt hb3 hexpS
  have hkS2 : kS.eval envS = y := hkS st2.data _ 0 hd2 k2
  refine walk_cases hpl hwL hwfS (fun lf hlf ↦ ?_) hpc2 hmS fun lf hlf st3 hH0 ↦ ?_
  · -- Every leaf is at a cut.
    rcases List.mem_append.mp hlf with hlf | hlf
    · rcases List.mem_cons.mp hlf with rfl | hlf
      · trivial
      · obtain ⟨-, -, i, hi⟩ := hfs lf hlf
        rw [hi]; trivial
    · rw [List.mem_singleton.mp hlf]; trivial
  have hH := hH0
  obtain ⟨hm3, hc, hpc3⟩ := hH0
  rcases List.mem_append.mp hlf with hlf | hlf
  rotate_left
  · -- Another key: the next slot.
    obtain rfl := List.mem_singleton.mp hlf
    have hk' : (keyAt 3 kS).eval envS = false := hc.1
    have hne' : (emptyAt 3).eval envS = false := hc.2.1
    rw [keyAt_eval hkeyS', hkS2] at hk'
    rw [emptyAt_eval hkeyS'] at hne'
    have k3 : ∀ r ∈ mR :: pR :: ks, reg st3.data r = reg st2.data r :=
      fun r hr ↦ hm3.regs r _ (l3keep r hr)
    refine next st3 (fun h0 ↦ ?_) (fun h1 ↦ ?_) ⟨hpc3, hIq P2 hwfS hm3 l3mem l3rsp l3ax,
      (hm3.dmem_eq_ro hwfS l3mem).trans hd2,
      (k3 mR (by simp)).trans h2mR, (k3 pR (by simp)).trans h2pR, ?_,
      fun r hr ↦ (k3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (k2 r hr)⟩
    · exact absurd (k_eq_zero.mp h0) (of_decide_eq_false hne')
    · rw [h1] at hk'
      exact of_decide_eq_false hk' (UInt64.toBitVec_ofBitVec y)
    · rw [show reg st3.data iR = _ from hm3.regs _ _ l3iR,
        nextAt_eval hco hq h2iR h2mR, ← Nat.add_assoc, Nat.add_mod (homeOf co y + j) 1, ← hqDef]
      rw [show (1 : Nat) % co.n = 1 from Nat.mod_eq_of_lt (by omega)]
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- An empty slot: a miss.
    have hc' : (emptyAt 3).eval envS = true := hc.1
    rw [emptyAt_eval hkeyS'] at hc'
    have h0 : (co.t.slots[q]!).1 = 0 := k_eq_zero.mpr (of_decide_eq_true hc')
    exact miss st3 hpc3 (hIq P2 hwfS hm3 l0mem l0rsp l0ax)
      ((hm3.dmem_eq_ro hwfS l0mem).trans hd2)
      (fun r hr ↦ (hm3.regs r _ (l0keep r hr)).trans (k2 r hr))
      (find_of_empty hco.wf hj hfull h0)
  · -- `y` in the slot: `Index::find` gives its exponent.
    obtain ⟨hk, hne, -⟩ := hfs lf hlf
    have hk' : (keyAt 3 kS).eval envS = true := mem_of_allOf hc hk
    have hne' : (emptyAt 3).eval envS = false := mem_of_allOf hc hne
    rw [keyAt_eval hkeyS', hkS2] at hk'
    rw [emptyAt_eval hkeyS'] at hne'
    exact found lf hlf st2.data _ st3 _ P2 hd2 k2 hwfS hH hexp he32
      (find_of_slot hco.wf hq (of_decide_eq_true hk') (of_decide_eq_false hne'))

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
