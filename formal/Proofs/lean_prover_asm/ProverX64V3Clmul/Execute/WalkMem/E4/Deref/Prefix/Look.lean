module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.LookEval

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the inlined probe of the g-power index

The prefix looks up the pointer `p` (3470–3489) and the product `p · g^o2` (4809–4828) in the
`Mem`'s g-power index with the same code: the tag byte of the key's home slot, then the slots from
it (`IdxProbe`), the leaves' terms evaluated in `Prefix.LookEval`.

`probe`: from the tag test with the key `y` in register `kR`, a miss (`Index::find` is `None`) or
`y` found with its exponent `e` (`Some e`), split at `MAX_CELLS`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf idx_eq ctz_pow probe_loop FullBelow
  slotAt find_of_empty)
open LeanVM.Semantics (DerefMode)
open LeanVM.Parameters (K)

public section

/-! ## The probe -/

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o3 : Nat}
  {mode : DerefMode}

/-- **The probe of the g-power index**, from the tag test (`iT`, `sTag tR .r12`) of the key `y`'s
home slot: RAX the mask, RCX the slot count, RDX the tag bit's shift, `tR` the tags, R12 the home
slot, `kR` the key. The walks: the tag test's (`iT`: the bit clear to the miss `iM`, no slots the
panic, else the loop `iL`) and the loop's (`iL`: an empty slot to the miss, `y` found to `iF` with
its exponent (`exR`) below `MAX_CELLS` (`fC`) or else to `iW`, the next slot). Every leaf stores
nothing and keeps `ks` (`kR` among them); the found leaves also load the frame slots `xs`.

The machine reaches the miss with `Index::find y` `None`, or a found leaf with `Some e`; `PSt`,
memory and `ks` as at the tag test. -/
theorem probe (hpl : Placed ExecuteMem.code k) {iT iL iM iF iW iP : Nat} {cT cL : List Nat}
    {tR kR exR : Reg64} {fC : SBool} {ks : List Reg64} {xs : List (Reg64 × Nat)}
    {ST0 ST1 ST2 SL0 SL1 SL2 SL3 : SState}
    (hwT : NativeRustcX64.Sym.run ExecuteMem.code jt cT iT (sTag tR .r12) = some
      [⟨[(clearC, true)], ST0, .at iM⟩, ⟨[(zeroC, true), (clearC, false)], ST1, .at iP⟩,
       ⟨[(zeroC, false), (clearC, false)], ST2, .at iL⟩])
    (hwL : NativeRustcX64.Sym.run ExecuteMem.code jt cL iL (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], SL0, .at iM⟩,
       ⟨[(fC, true), (keyC kR, true), (emptyC, false)], SL1, .at iF⟩,
       ⟨[(fC, false), (keyC kR, true), (emptyC, false)], SL2, .at iW⟩,
       ⟨[(keyC kR, false), (emptyC, false)], SL3, .at iL⟩])
    (hT0 : Quiet ST0 ks) (hT2 : Quiet ST2 (.rax :: .r12 :: ks) ∧ ST2.reg .rcx = some (.load 2 80 8))
    (hL0 : Quiet SL0 ks)
    (hL1 : Quiet SL1 ks ∧ SL1.reg exR = some (.load 5 8 4) ∧
      ∀ p ∈ xs, SL1.reg p.1 = some (.load 0 (p.2 + 8) 8))
    (hL2 : Quiet SL2 ks ∧ SL2.reg exR = some (.load 5 8 4) ∧
      ∀ p ∈ xs, SL2.reg p.1 = some (.load 0 (p.2 + 8) 8))
    (hL3 : Quiet SL3 (.rax :: .rcx :: ks) ∧ SL3.reg .r12 = some nextS)
    (hfC : ∀ (env : Env) (e : Nat), env.load 5 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      fC.eval env = decide (e < 268435456))
    (hkR : kR ∈ ks) {s : LS} {st : MachineState} (P : PSt c s0 L m0 o3 mode s st.data)
    (hpc : st.pc = Host.addrOf (k + iT)) {y : BitVec 64}
    (hrax : reg st.data .rax = BitVec.ofNat 64 ((idxOf s.hm.gh s.mem.g).n - 1))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (idxOf s.hm.gh s.mem.g).n)
    (hrdx : reg st.data .rdx = mixB y >>> (idxOf s.hm.gh s.mem.g).e)
    (htR : reg st.data tR = s.hm.gh.index.tags)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (homeOf (idxOf s.hm.gh s.mem.g) y))
    (hkey : reg st.data kR = y) {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iM) → PSt c s0 L m0 o3 mode s st'.data →
      st'.data.dmem = st.data.dmem → (∀ r ∈ ks, reg st'.data r = reg st.data r) →
      s.mem.g.index.find (kOf y) = none → Eventually (step1 Host.exe) R st')
    (found : ∀ (st' : MachineState) (e : Nat),
      (st'.pc = Host.addrOf (k + iF) ∧ e < 268435456 ∨
        st'.pc = Host.addrOf (k + iW) ∧ 268435456 ≤ e) →
      PSt c s0 L m0 o3 mode s st'.data → st'.data.dmem = st.data.dmem →
      (∀ r ∈ ks, reg st'.data r = reg st.data r) → reg st'.data exR = BitVec.ofNat 64 e →
      (∀ p ∈ xs, ∀ v, WordAt st.data.dmem (c.slot p.2) 8 v → reg st'.data p.1 = BitVec.ofNat 64 v) →
      s.mem.g.index.find (kOf y) = some e → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hon := P.on
  have H := hon.held
  have hco := H.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  have hn2 := hco.n_pos
  have hhl := hco.home_lt y
  -- The tag test.
  obtain ⟨hwfT, hmT, hbT⟩ := hon.tag_env (tR := tR) (iR := .r12) (q := homeOf co y) hhl htR hr12
    (rs := []) 0 (by simp)
  set envT := c.env st.data [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)] [5] 0
    with henvT
  obtain ⟨t0mem, t0rsp, t0keep⟩ := hT0
  obtain ⟨⟨t2mem, t2rsp, t2keep⟩, t2rcx⟩ := hT2
  refine walk_then hpl hwT hwfT ⟨trivial, trivial, trivial, trivial⟩ hpc hmT
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨_, hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The tag bit clear: a miss.
    have hc' : clearC.eval envT = true := hc
    rw [clearC_eval _ hbT] at hc'
    have hf := find_of_tag_clear hco (y := y) (r := envT.regs .rdx) hrdx (by simp only [Bool.not_eq_true'] at hc'; exact hc')
    obtain ⟨P1, hd1⟩ := P.quiet hwfT hm1 t0mem t0rsp
    exact miss st1 hpc1 P1 hd1 (fun r hr ↦ hm1.regs r _ (t0keep r hr)) hf
  · -- No slots: excluded.
    have hc' : zeroC.eval envT = true := hc
    rw [zeroC_eval (n := co.n) hrcx (lt_of_le_of_lt hco.n_le (by decide))] at hc'
    have := of_decide_eq_true hc'
    omega
  -- The loop, from the home slot.
  obtain ⟨P1, hd1⟩ := P.quiet hwfT hm1 t2mem t2rsp
  have k1 : ∀ r ∈ Reg64.rax :: .r12 :: ks, reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs r _ (t2keep r hr)
  have h1cx : reg st1.data .rcx = s.hm.gh.index.slots := (hm1.regs _ _ t2rcx).trans hon.l80
  obtain ⟨l0mem, l0rsp, l0keep⟩ := hL0
  obtain ⟨⟨l1mem, l1rsp, l1keep⟩, l1ex, l1xs⟩ := hL1
  obtain ⟨⟨l2mem, l2rsp, l2keep⟩, l2ex, l2xs⟩ := hL2
  obtain ⟨⟨l3mem, l3rsp, l3keep⟩, l3r12⟩ := hL3
  let Inv (j : Nat) (st2 : MachineState) : Prop :=
    st2.pc = Host.addrOf (k + iL) ∧ PSt c s0 L m0 o3 mode s st2.data ∧
      st2.data.dmem = st.data.dmem ∧ reg st2.data .rax = BitVec.ofNat 64 (co.n - 1) ∧
      reg st2.data .rcx = s.hm.gh.index.slots ∧
      reg st2.data .r12 = BitVec.ofNat 64 ((homeOf co y + j) % co.n) ∧
      ∀ r ∈ ks, reg st2.data r = reg st.data r
  refine probe_loop (c := co) hco.wf (y := y) Inv
    (fun j st2 ⟨hpc2, P2, hd2, h2ax, h2cx, h2r12, k2⟩ hj hfull next ↦ ?_)
    ⟨hpc1, P1, hd1, (k1 .rax (by simp)).trans hrax, h1cx,
      by rw [Nat.add_zero, Nat.mod_eq_of_lt hhl, k1 .r12 (by simp)]; exact hr12,
      fun r hr ↦ k1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))⟩
  -- One slot, `q` (offset `j` from the home slot).
  set q := (homeOf co y + j) % co.n with hqDef
  have hq : q < co.n := Nat.mod_lt _ (by omega)
  obtain ⟨hwfS, hmS, hkeyS, hexpS⟩ := P2.on.slot_env (pR := .rcx) (iR := .r12) hq h2cx h2r12
    (rs := []) 0 (by simp)
  set envS := c.env st2.data [(s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)] [5] 0
    with henvS
  have hb5 : envS.base 5 = s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q) :=
    Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl)
  have hkeyS' : envS.load 5 0 8 = (co.t.slots[q]!).1.lane.toBitVec := hkeyS
  have he32 : (co.t.slots[q]!).2 < 2 ^ 32 :=
    lt_of_lt_of_eq (E1.wordAt_lt hexpS) (by norm_num)
  have hexp : envS.load 5 8 4 = BitVec.ofNat 64 (co.t.slots[q]!).2 :=
    E1.load_of_wordAt (by rw [hb5]; exact hexpS)
  have hkR2 : envS.regs kR = y := (k2 kR hkR).trans hkey
  -- `y` in the slot: `Index::find` gives its exponent.
  have hfound : (keyC kR).eval envS = true → emptyC.eval envS = false →
      co.t.find (kOf y) = some (co.t.slots[q]!).2 := fun hk hne ↦ by
    rw [keyC_eval hkeyS', hkR2] at hk
    rw [emptyC_eval hkeyS'] at hne
    exact find_of_slot hco.wf hq (of_decide_eq_true hk) (of_decide_eq_false hne)
  have hxs : ∀ {S : SState} {st3 : MachineState}, Match envS S st3.data →
      (∀ p ∈ xs, S.reg p.1 = some (.load 0 (p.2 + 8) 8)) →
      ∀ p ∈ xs, ∀ v, WordAt st.data.dmem (c.slot p.2) 8 v → reg st3.data p.1 = BitVec.ofNat 64 v :=
    fun hm3 hS p hp v hv ↦ (hm3.regs _ _ (hS p hp)).trans (E3.slot_load (by rw [hd2]; exact hv))
  refine walk_then hpl hwL hwfS ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc2 hmS
    ⟨fun st3 ⟨hm3, ⟨hc, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hf, hk, hne, _⟩, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, ⟨hf, hk, hne, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hk, hne, _⟩, hpc3⟩ ↦ ?_, trivial⟩
  · -- An empty slot: a miss.
    have hc' : emptyC.eval envS = true := hc
    rw [emptyC_eval hkeyS'] at hc'
    have h0 : (co.t.slots[q]!).1 = 0 := k_eq_zero.mpr (of_decide_eq_true hc')
    obtain ⟨P3, hd3⟩ := P2.quiet hwfS hm3 l0mem l0rsp
    exact miss st3 hpc3 P3 (hd3.trans hd2) (fun r hr ↦ (hm3.regs r _ (l0keep r hr)).trans (k2 r hr))
      (find_of_empty hco.wf hj hfull h0)
  · -- `y` found, its exponent below `MAX_CELLS`.
    have hf' : fC.eval envS = true := hf
    rw [hfC envS _ hexp he32] at hf'
    obtain ⟨P3, hd3⟩ := P2.quiet hwfS hm3 l1mem l1rsp
    exact found st3 _ (.inl ⟨hpc3, of_decide_eq_true hf'⟩) P3 (hd3.trans hd2)
      (fun r hr ↦ (hm3.regs r _ (l1keep r hr)).trans (k2 r hr)) ((hm3.regs _ _ l1ex).trans hexp)
      (hxs hm3 l1xs) (hfound hk hne)
  · -- `y` found, its exponent past `MAX_CELLS`.
    have hf' : fC.eval envS = false := hf
    rw [hfC envS _ hexp he32] at hf'
    obtain ⟨P3, hd3⟩ := P2.quiet hwfS hm3 l2mem l2rsp
    exact found st3 _ (.inr ⟨hpc3, by have := of_decide_eq_false hf'; omega⟩) P3 (hd3.trans hd2)
      (fun r hr ↦ (hm3.regs r _ (l2keep r hr)).trans (k2 r hr)) ((hm3.regs _ _ l2ex).trans hexp)
      (hxs hm3 l2xs) (hfound hk hne)
  · -- Another key: the next slot.
    have hk' : (keyC kR).eval envS = false := hk
    have hne' : emptyC.eval envS = false := hne
    rw [keyC_eval hkeyS', hkR2] at hk'
    rw [emptyC_eval hkeyS'] at hne'
    obtain ⟨P3, hd3⟩ := P2.quiet hwfS hm3 l3mem l3rsp
    have k3 : ∀ r ∈ Reg64.rax :: .rcx :: ks, reg st3.data r = reg st2.data r :=
      fun r hr ↦ hm3.regs r _ (l3keep r hr)
    refine next st3 (fun h0 ↦ ?_) (fun h1 ↦ ?_) ⟨hpc3, P3, hd3.trans hd2,
      (k3 .rax (by simp)).trans h2ax, (k3 .rcx (by simp)).trans h2cx, ?_,
      fun r hr ↦ (k3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (k2 r hr)⟩
    · exact absurd (k_eq_zero.mp h0) (of_decide_eq_false hne')
    · rw [h1] at hk'
      exact of_decide_eq_false hk' (UInt64.toBitVec_ofBitVec y)
    · rw [show reg st3.data .r12 = _ from hm3.regs _ _ l3r12,
        nextS_eval hco hq h2r12 h2ax, ← Nat.add_assoc, Nat.add_mod (homeOf co y + j) 1, ← hqDef]
      rw [show (1 : Nat) % co.n = 1 from Nat.mod_eq_of_lt (by omega)]

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
